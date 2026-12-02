// Author: 'bformless'
// Location: Munich, Germany
// (c) 2019
//
// ------------------------------------------------------------------------------------------------------------------------------------------------------------
// License: AGPLv3-only
// ------------------------------------------------------------------------------------------------------------------------------------------------------------
//
// Date: 07-31-2019
// changed on: 12-02-2026
// Changes: compact padded masks, cache tiles and bounded parallel factor streaming.

#include "sieve.hpp"

#include <algorithm>
#include <array>
#include <latch>
#include <bit>
#include <chrono>
#include <condition_variable>
#include <charconv>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <exception>
#include <limits>
#include <memory>
#include <mutex>
#include <ostream>
#include <span>
#include <stdexcept>
#include <thread>
#include <utility>
#include <vector>

namespace fast_sieve {
namespace {

// Compact unsigned types match the byte-oriented wheel representation and 32-bit base primes.
using u8 = std::uint8_t;
using u32 = std::uint32_t;

// A wheel modulo 30 stores only residues coprime to 2, 3, and 5.
constexpr std::array<u8, 8> kResidues{1U, 7U, 11U, 13U, 17U, 19U, 23U, 29U};
// Gaps advance from one represented residue to the next within a wheel cycle.
constexpr std::array<u8, 8> kWheelGaps{6U, 4U, 2U, 4U, 2U, 4U, 6U, 2U};
// Small factors forming the immutable periodic seed.
constexpr std::array<u32, 4> kPresievePrimes{7U, 11U, 13U, 17U};
// Primes removed by the wheel or presieve are inserted explicitly into range results.
constexpr std::array<u64, 8> kSmallPrimes{2U, 3U, 5U, 7U, 11U, 13U, 17U, 19U};
// The seed repeats after the product of its four factor moduli, measured in wheel blocks.
constexpr u32 kPresievePeriodBlocks = 7U * 11U * 13U * 17U;
// Default segment capacity; high-range searches may select a larger bounded capacity.
constexpr std::size_t kSegmentBlocks = 262144U;
// Known canonical values validate the one-million Dave's Garage benchmark workload.
constexpr u64 kDaveBenchmarkPrimeCount = 78498U;
constexpr u64 kDaveBenchmarkLastPrime = 999983U;
static_assert(kSegmentBlocks <= static_cast<std::size_t>((std::numeric_limits<u32>::max)()));
static_assert(kPresievePeriodBlocks == 17017U);
// UINT64_MAX has an integer square root below 2^32, so u32 can represent every required base prime.
static_assert(kMaximumSupportedNumber / (static_cast<u64>((std::numeric_limits<u32>::max)()) + 1U) <
              static_cast<u64>((std::numeric_limits<u32>::max)()) + 1U);

// Maps each residue modulo 30 to its bit position, or 0xFF when the residue is not represented.
[[nodiscard]] constexpr std::array<u8, 30> make_residue_index() noexcept {
    std::array<u8, 30> table{};
    table.fill(0xFFU);
    for (u8 i = 0U; i < static_cast<u8>(kResidues.size()); ++i) {
        table[kResidues[i]] = i;
    }
    return table;
}

constexpr auto kResidueIndex = make_residue_index();

// Precomputes the destination bit mask for every product of two represented wheel residues.
[[nodiscard]] constexpr std::array<std::array<u8, 8>, 8> make_product_masks() noexcept {
    std::array<std::array<u8, 8>, 8> table{};
    for (u8 pi = 0U; pi < 8U; ++pi) {
        for (u8 qi = 0U; qi < 8U; ++qi) {
            const u8 residue = static_cast<u8>((static_cast<unsigned>(kResidues[pi]) *
                                                static_cast<unsigned>(kResidues[qi])) % 30U);
            const u8 ri = kResidueIndex[residue];
            table[pi][qi] = static_cast<u8>(u8{1U} << ri);
        }
    }
    return table;
}

constexpr auto kProductMasks = make_product_masks();

// Maps inclusive lower and upper wheel boundaries to their candidate masks.
struct BoundaryMasks final {
    std::array<u8, 30> at_or_above{};
    std::array<u8, 30> at_or_below{};
};

// Generates boundary masks from the wheel's ordered residues.
[[nodiscard]] constexpr BoundaryMasks make_boundary_masks() noexcept {
    BoundaryMasks result{};
    for (std::size_t residue = 0U; residue < 30U; ++residue) {
        for (std::size_t i = 0U; i < kResidues.size(); ++i) {
            const u8 bit = static_cast<u8>(u8{1U} << i);
            if (kResidues[i] >= residue) {
                result.at_or_above[residue] = static_cast<u8>(result.at_or_above[residue] | bit);
            }
            if (kResidues[i] <= residue) {
                result.at_or_below[residue] = static_cast<u8>(result.at_or_below[residue] | bit);
            }
        }
    }
    return result;
}

constexpr auto kBoundaryMasks = make_boundary_masks();

// Small strike primes are combined in periodic masks to reduce full-segment memory traffic.
constexpr std::array<u32, 22> kGroupedPrimes{
    23U, 29U, 31U, 37U, 41U, 43U, 47U, 53U, 59U, 61U, 67U,
    71U, 73U, 79U, 83U, 89U, 97U, 101U, 103U, 107U, 109U, 113U};

// The next prime after the grouped factors; used by both search paths.
constexpr u32 kFirstUnmaskedPrime = 127U;


// Verifies the grouped prime interval without relying on the wheel tables.
[[nodiscard]] constexpr bool grouped_primes_are_complete() noexcept {
    std::size_t index = 0U;
    for (u32 n = 23U; n <= kFirstUnmaskedPrime; ++n) {
        bool prime = true;
        for (u32 d = 2U; d <= n / d; ++d) {
            if (n % d == 0U) {
                prime = false;
                break;
            }
        }
        if (prime) {
            if (n == kFirstUnmaskedPrime) {
                return index == kGroupedPrimes.size();
            }
            if (index >= kGroupedPrimes.size() || kGroupedPrimes[index++] != n) {
                return false;
            }
        }
    }
    return false;
}

static_assert(grouped_primes_are_complete());

// Balances pair periods and combines 19 with 23 and 29; zero is unused.
// The set of presieved factors is unchanged (all primes from 7 through 113).
constexpr std::array<std::array<u32, 3>, 11> kGroupFactors{{
    {19U, 23U, 29U},
    {31U, 113U, 0U},
    {37U, 109U, 0U},
    {41U, 107U, 0U},
    {43U, 103U, 0U},
    {47U, 101U, 0U},
    {53U, 97U, 0U},
    {59U, 89U, 0U},
    {61U, 83U, 0U},
    {67U, 79U, 0U},
    {71U, 73U, 0U}
}};

// Checks exact factor coverage, uniqueness and ascending activation thresholds.
[[nodiscard]] constexpr bool group_factors_are_complete() noexcept {
    std::array<unsigned, 114> occurrences{};
    for (const u32 prime : kPresievePrimes) { ++occurrences[prime]; }
    u32 previous = 0U;
    for (const auto& factors : kGroupFactors) {
        if (factors[0] <= previous || factors[0] < 19U) { return false; }
        previous = factors[0];
        u32 last = 0U;
        for (const u32 prime : factors) {
            if (prime == 0U) { continue; }
            if (prime >= occurrences.size() || prime <= last) { return false; }
            ++occurrences[prime];
            last = prime;
        }
    }
    for (u32 n = 0U; n < occurrences.size(); ++n) {
        const bool expected = n == 19U ||
            std::find(kPresievePrimes.begin(), kPresievePrimes.end(), n) != kPresievePrimes.end() ||
            std::find(kGroupedPrimes.begin(), kGroupedPrimes.end(), n) != kGroupedPrimes.end();
        if (occurrences[n] != static_cast<unsigned>(expected)) { return false; }
    }
    return true;
}

static_assert(group_factors_are_complete());
// Periodic prefixes permit full word/vector-sized chunks without crossing allocated storage.
constexpr std::size_t kMaskChunkBytes = 32U;
constexpr std::size_t kMaskPadding = kMaskChunkBytes - 1U;
static_assert(std::has_single_bit(kMaskChunkBytes) && kMaskChunkBytes % sizeof(u64) == 0U);

// Describes the contiguous storage and activation of one group mask.
struct GroupMask final {
    std::size_t offset;
    std::size_t period;
    u32 first_prime;
};

// Builds periods by multiplying the distinct factors in each mask.
[[nodiscard]] constexpr auto make_group_masks() noexcept {
    std::array<GroupMask, kGroupFactors.size()> groups{};
    std::size_t offset = 0U;
    for (std::size_t i = 0U; i < groups.size(); ++i) {
        std::size_t period = 1U;
        for (const u32 prime : kGroupFactors[i]) {
            if (prime != 0U) { period *= prime; }
        }
        groups[i] = {offset, period, kGroupFactors[i][0]};
        offset += period + kMaskPadding;
    }
    return groups;
}

constexpr auto kGroupMasks = make_group_masks();
// One rounded chunk crosses at most one period boundary in each source.
static_assert(kPresievePeriodBlocks >= kMaskChunkBytes);
static_assert(std::all_of(kGroupMasks.begin(), kGroupMasks.end(),
    // Checks that each mask period is at least one chunk long.
    [](const GroupMask& mask) constexpr { return mask.period >= kMaskChunkBytes; }));
constexpr std::size_t kGroupMaskBytes = kGroupMasks.back().offset + kGroupMasks.back().period + kMaskPadding;

// Generates periodic composite masks directly from their factors.
[[nodiscard]] constexpr auto make_group_patterns() noexcept {
    std::array<u8, kGroupMaskBytes> patterns{};
    for (std::size_t i = 0U; i < kGroupMasks.size(); ++i) {
        const auto group = kGroupMasks[i];
        for (const u32 prime : kGroupFactors[i]) {
            if (prime == 0U) { continue; }
            const u8 pi = kResidueIndex[prime % 30U];
            for (std::size_t q = 0U; q < kResidues.size(); ++q) {
                const std::size_t first = static_cast<std::size_t>(prime * kResidues[q] / 30U);
                for (std::size_t block = first; block < group.period; block += prime) {
                    auto& byte = patterns[group.offset + block];
                    byte = static_cast<u8>(byte | kProductMasks[pi][q]);
                }
            }
        }
        // Duplicate the prefix to permit whole-word reads across the periodic boundary.
        for (std::size_t j = 0U; j < kMaskPadding; ++j) {
            patterns[group.offset + group.period + j] = patterns[group.offset + j];
        }
    }
    return patterns;
}

constexpr auto kGroupPatterns = make_group_patterns();

// Loads one native word from a byte sequence without alignment or aliasing requirements.
[[nodiscard]] inline u64 load_mask_word(const u8* bytes) noexcept {
    u64 word;
    std::memcpy(&word, bytes, sizeof(word));
    return word;
}

// Combines a fixed number of mask words, optionally accumulating an initialized destination.
template <std::size_t N, bool Initialize>
void merge_masks(u8* destination, const std::array<const u8*, N>& patterns,
                 const std::size_t count) noexcept {
    static_assert(N >= 1U && N <= 6U);
    std::size_t i = 0U;
    for (; count - i >= sizeof(u64); i += sizeof(u64)) {
        u64 word = load_mask_word(patterns[0] + i);
        if constexpr (!Initialize) { word |= load_mask_word(destination + i); }
        if constexpr (N >= 2U) { word |= load_mask_word(patterns[1] + i); }
        if constexpr (N >= 3U) { word |= load_mask_word(patterns[2] + i); }
        if constexpr (N >= 4U) { word |= load_mask_word(patterns[3] + i); }
        if constexpr (N >= 5U) { word |= load_mask_word(patterns[4] + i); }
        if constexpr (N >= 6U) { word |= load_mask_word(patterns[5] + i); }
        std::memcpy(destination + i, &word, sizeof(word));
    }
    for (; i < count; ++i) {
        unsigned value = patterns[0][i];
        if constexpr (!Initialize) { value |= destination[i]; }
        if constexpr (N >= 2U) { value |= patterns[1][i]; }
        if constexpr (N >= 3U) { value |= patterns[2][i]; }
        if constexpr (N >= 4U) { value |= patterns[3][i]; }
        if constexpr (N >= 5U) { value |= patterns[4][i]; }
        if constexpr (N >= 6U) { value |= patterns[5][i]; }
        destination[i] = static_cast<u8>(value);
    }
}

// Projects a small fixed number of masks over the same span before advancing any phase.
// Each phase is below its period; padded reads extend by at most kMaskPadding bytes.
// The initialization pass includes the presieve and writes every destination byte.
template <std::size_t N, bool Initialize = false>
void project_masks(std::span<u8> composite, const std::size_t block_count,
                   const u64 first_block, const std::size_t first_group,
                   std::span<const u8> seed = {}) noexcept {
    constexpr std::size_t sources = N + static_cast<std::size_t>(Initialize);
    std::array<const u8*, sources> patterns{};
    std::array<std::size_t, sources> phases{}, periods{};
    if constexpr (Initialize) {
        patterns[0] = seed.data();
        periods[0] = kPresievePeriodBlocks;
        phases[0] = static_cast<std::size_t>(first_block % periods[0]);
    }
    for (std::size_t j = 0U; j < N; ++j) {
        const auto group = kGroupMasks[first_group + j];
        const auto index = j + static_cast<std::size_t>(Initialize);
        patterns[index] = kGroupPatterns.data() + group.offset;
        periods[index] = group.period;
        phases[index] = static_cast<std::size_t>(first_block % group.period);
    }
    std::size_t written = 0U;
    while (written < block_count) {
        std::size_t amount = block_count - written;
        std::array<const u8*, sources> current{};
        for (std::size_t j = 0U; j < sources; ++j) {
            amount = std::min(amount, periods[j] - phases[j]);
            current[j] = patterns[j] + phases[j];
        }
        // Padded sources allow rounding up without reading outside a mask.
        amount = std::min(block_count - written, (amount + kMaskPadding) & ~kMaskPadding);
        merge_masks<sources, Initialize>(composite.data() + written, current, amount);
        written += amount;
        for (std::size_t j = 0U; j < sources; ++j) {
            phases[j] += amount;
            if (phases[j] >= periods[j]) { phases[j] -= periods[j]; }
        }
    }
}

// Seeds the sieve and projects periodic masks in batches to reduce destination traffic.
void apply_group_masks(std::span<u8> composite, const std::size_t block_count,
                       const u64 first_block, const u64 last_number,
                       std::span<const u8> seed) noexcept {
    std::size_t active = 0U;
    while (active < kGroupMasks.size() &&
           (kGroupMasks[active].first_prime < 23U ||
            static_cast<u64>(kGroupMasks[active].first_prime) * kGroupMasks[active].first_prime <= last_number)) {
        ++active;
    }
    std::size_t i = 0U;
    if (active >= 5U) {
        project_masks<5U, true>(composite, block_count, first_block, 0U, seed);
        i = 5U;
    } else if (active >= 4U) {
        project_masks<4U, true>(composite, block_count, first_block, 0U, seed);
        i = 4U;
    } else if (active >= 3U) {
        project_masks<3U, true>(composite, block_count, first_block, 0U, seed);
        i = 3U;
    } else if (active >= 2U) {
        project_masks<2U, true>(composite, block_count, first_block, 0U, seed);
        i = 2U;
    } else if (active >= 1U) {
        project_masks<1U, true>(composite, block_count, first_block, 0U, seed);
        i = 1U;
    } else {
        const std::size_t period = kPresievePeriodBlocks;
        std::size_t phase = static_cast<std::size_t>(first_block % period);
        std::size_t written = 0U;
        while (written < block_count) {
            const std::size_t amount = std::min(period - phase, block_count - written);
            std::memcpy(composite.data() + written, seed.data() + phase, amount);
            written += amount;
            phase = 0U;
        }
    }
    for (; i + 6U <= active; i += 6U) {
        project_masks<6U>(composite, block_count, first_block, i);
    }
    if (active - i == 5U) {
        project_masks<5U>(composite, block_count, first_block, i);
    } else if (active - i == 4U) {
        project_masks<4U>(composite, block_count, first_block, i);
    } else if (active - i == 3U) {
        project_masks<3U>(composite, block_count, first_block, i);
    } else if (active - i == 2U) {
        project_masks<2U>(composite, block_count, first_block, i);
    } else if (active - i == 1U) {
        project_masks<1U>(composite, block_count, first_block, i);
    }
    // Restore primes 23..113; 19 remains excluded and is counted separately.
    if (first_block <= kGroupedPrimes.back() / 30U) {
        for (const u32 prime : kGroupedPrimes) {
            const u64 block = prime / 30U;
            if (block >= first_block && block - first_block < block_count) {
                const u8 bit = static_cast<u8>(u8{1U} << kResidueIndex[prime % 30U]);
                auto& byte = composite[static_cast<std::size_t>(block - first_block)];
                byte = static_cast<u8>(byte & static_cast<u8>(~bit));
            }
        }
    }
}

// Verifies compile-time wheel invariants before any generated table is accepted.
[[nodiscard]] constexpr bool wheel_tables_are_consistent() noexcept {
    unsigned gap_sum = 0U;
    for (const u8 gap : kWheelGaps) {
        gap_sum += static_cast<unsigned>(gap);
    }
    if (gap_sum != 30U) {
        return false;
    }

    for (const auto& masks : kProductMasks) {
        unsigned seen = 0U;
        for (const u8 mask : masks) {
            if (!std::has_single_bit(mask) || (seen & mask) != 0U) {
                return false;
            }
            seen |= mask;
        }
        if (seen != 0xFFU) {
            return false;
        }
    }
    return true;
}

static_assert(wheel_tables_are_consistent());

// Computes floor(sqrt(value)) and corrects any floating-point seed error using exact division tests.
[[nodiscard]] u64 isqrt_u64(const u64 value) noexcept {
    if (value < 2U) {
        return value;
    }

    u64 candidate = static_cast<u64>(std::sqrt(static_cast<long double>(value)));
    while (candidate > value / candidate) {
        --candidate;
    }
    while (candidate < (std::numeric_limits<u64>::max)()) {
        const u64 next = candidate + 1U;
        if (next > value / next) {
            break;
        }
        candidate = next;
    }
    return candidate;
}

// Builds remaining base primes from 127 through floor(sqrt(limit)) with an odd-only bit sieve.
// For the uint64_t maximum, floor(sqrt(limit)) is UINT32_MAX, so every base prime fits in u32.
[[nodiscard]] std::vector<u32> build_base_primes_odd(const u64 limit) {
    const u64 root = isqrt_u64(limit);
    if (root < kFirstUnmaskedPrime) {
        return {};
    }

    const u64 odd_count = ((root - 3U) >> 1U) + 1U;
    const std::size_t word_count = static_cast<std::size_t>((odd_count + 63U) >> 6U);
    std::vector<u64> composite(word_count, 0U);

    const u64 sieve_root = isqrt_u64(root);
    for (u64 index = 0U;; ++index) {
        const u64 prime = 3U + (index << 1U);
        if (prime > sieve_root) {
            break;
        }
        const std::size_t word = static_cast<std::size_t>(index >> 6U);
        const unsigned bit = static_cast<unsigned>(index & 63U);
        if (((composite[word] >> bit) & 1U) != 0U) {
            continue;
        }

        const u64 start = ((prime * prime) - 3U) >> 1U;
        for (u64 mark = start; mark < odd_count; mark += prime) {
            const std::size_t mark_word = static_cast<std::size_t>(mark >> 6U);
            const unsigned mark_bit = static_cast<unsigned>(mark & 63U);
            composite[mark_word] |= (u64{1U} << mark_bit);
        }
    }

    std::vector<u32> primes;
    if (root >= 100U) {
        const long double x = static_cast<long double>(root);
        const long double estimate = x / (std::log(x) - 1.0L);
        if (estimate > 0.0L && estimate < static_cast<long double>(primes.max_size())) {
            primes.reserve(static_cast<std::size_t>(estimate));
        }
    }

    constexpr u64 first_index = (kFirstUnmaskedPrime - 3U) >> 1U;
    const std::size_t first_word = static_cast<std::size_t>(first_index >> 6U);
    for (std::size_t word = first_word; word < word_count; ++word) {
        u64 available = ~composite[word];
        if (word == first_word) {
            available &= (~u64{0U} << (first_index & 63U));
        }
        if (word + 1U == word_count && (odd_count & 63U) != 0U) {
            available &= (u64{1U} << (odd_count & 63U)) - 1U;
        }
        while (available != 0U) {
            const unsigned bit = static_cast<unsigned>(std::countr_zero(available));
            const u64 index = static_cast<u64>(word) * 64U + bit;
            primes.push_back(static_cast<u32>(3U + 2U * index));
            available &= available - 1U;
        }
    }
    return primes;
}

// Builds the four-factor seed, with a duplicated prefix for rounded mask chunks.
[[nodiscard]] std::vector<u8> make_presieve_pattern() {
    std::vector<u8> period(1U, u8{0U});
    u32 current_period = 1U;
    for (const u32 prime : kPresievePrimes) {
        const u32 next_period = current_period * prime;
        std::vector<u8> expanded(static_cast<std::size_t>(next_period) +
            (next_period == kPresievePeriodBlocks ? kMaskPadding : 0U));
        for (u32 offset = 0U; offset < next_period; offset += current_period) {
            std::memcpy(expanded.data() + static_cast<std::size_t>(offset),
                        period.data(), period.size());
        }

        const u8 p_index = kResidueIndex[static_cast<u8>(prime % 30U)];
        u64 multiple = static_cast<u64>(prime);
        u8 q_state = 0U;
        const u64 end_value = static_cast<u64>(next_period) * 30U;
        while (multiple < end_value) {
            const std::size_t block = static_cast<std::size_t>(multiple / 30U);
            expanded[block] = static_cast<u8>(expanded[block] |
                                               kProductMasks[p_index][q_state]);
            multiple += static_cast<u64>(prime) * static_cast<u64>(kWheelGaps[q_state]);
            q_state = static_cast<u8>((q_state + 1U) & 7U);
        }
        period = std::move(expanded);
        current_period = next_period;
    }

    std::copy_n(period.data(), kMaskPadding, period.data() + kPresievePeriodBlocks);
    return period;
}

// Lazily constructs the immutable presieve once and reuses it for all later segments.
[[nodiscard]] const std::vector<u8>& presieve_pattern() {
    static const std::vector<u8> value = make_presieve_pattern();
    return value;
}


// Counts the explicitly handled small primes that lie inside an inclusive range.
[[nodiscard]] constexpr SieveResult small_prime_result_range(const u64 first_number,
                                                             const u64 last_number) noexcept {
    SieveResult result{};
    for (const u64 prime : kSmallPrimes) {
        if (prime < first_number) {
            continue;
        }
        if (prime > last_number) {
            break;
        }
        ++result.count;
        result.last_prime = prime;
    }
    return result;
}

// Returns the legacy [2, limit] small-prime contribution used by the benchmark path.
[[nodiscard]] constexpr SieveResult small_prime_result(const u64 limit) noexcept {
    return limit < 2U ? SieveResult{} : small_prime_result_range(2U, limit);
}

// Describes the wheel-30 block interval that must actually be sieved for a search range.
struct RangeGeometry final {
    u64 wheel_first_number = 0U;
    u64 first_block = 0U;
    u64 last_block = 0U;
    u64 block_count = 0U;
    u64 segment_count = 0U;
    std::size_t segment_blocks = kSegmentBlocks;
};

// Builds overflow-safe block geometry for numbers at or above the first wheel candidate, 23.
[[nodiscard]] constexpr RangeGeometry make_range_geometry(const u64 first_number,
                                                          const u64 last_number,
                                                          const std::size_t capacity = kSegmentBlocks) noexcept {
    if (first_number > last_number || last_number < 23U) {
        return {};
    }

    RangeGeometry geometry{};
    geometry.wheel_first_number = first_number < 23U ? 23U : first_number;
    geometry.first_block = geometry.wheel_first_number / 30U;
    geometry.last_block = last_number / 30U;
    geometry.block_count = geometry.last_block - geometry.first_block + 1U;

    geometry.segment_blocks = capacity;
    const u64 segment_blocks = static_cast<u64>(capacity);
    geometry.segment_count = geometry.block_count / segment_blocks;
    if ((geometry.block_count % segment_blocks) != 0U) {
        ++geometry.segment_count;
    }
    return geometry;
}

// Uses larger segments for expensive base-factor scans without reducing worker availability.
[[nodiscard]] constexpr RangeGeometry adapt_geometry(const RangeGeometry& geometry,
                                                      const u64 first_number,
                                                      const u64 last_number,
                                                      const unsigned workers) noexcept {
    constexpr std::size_t large_capacity = 1048576U;
    if (last_number < 1000000000000ULL || geometry.segment_count <= 1U) {
        return geometry;
    }
    // A bounded high range can stream factors once across all private worker buffers.
    if (last_number >= 10000000000000000ULL && workers > 1U &&
        geometry.block_count <= static_cast<u64>(workers) * large_capacity) {
        const u64 per_worker = (geometry.block_count - 1U) / workers + 1U;
        return make_range_geometry(first_number, last_number, static_cast<std::size_t>(
            std::max<u64>(kSegmentBlocks, per_worker)));
    }
    // A single worker can use the entire capacity without reducing parallel work.
    if (workers == 1U) {
        return make_range_geometry(first_number, last_number, large_capacity);
    }
    // Keep at least the requested independent tasks and cap each private buffer at one MiB.
    const u64 per_worker = geometry.block_count / workers;
    const u64 aligned = (per_worker / kSegmentBlocks) * kSegmentBlocks;
    const auto capacity = static_cast<std::size_t>(
        std::max<u64>(kSegmentBlocks, std::min<u64>(large_capacity, aligned)));
    return make_range_geometry(first_number, last_number, capacity);
}

// Initializes one segment from the reusable presieve and masks numbers outside the requested range.
void seed_segment(std::span<u8> composite,
                  const std::size_t block_count,
                  const u64 first_block,
                  const u64 first_number,
                  const u64 last_number) noexcept {
    apply_group_masks(composite, block_count, first_block, last_number, presieve_pattern());

    // Number 1 occupies residue 1 of block zero but is not prime.
    if (first_block == 0U) {
        composite[0] = static_cast<u8>(composite[0] | u8{1U});
    }

    // Exclude candidates beyond the inclusive search boundaries.
    if (first_block == first_number / 30U) {
        composite[0] = static_cast<u8>(composite[0] |
            static_cast<u8>(~kBoundaryMasks.at_or_above[first_number % 30U]));
    }
    if (first_block + static_cast<u64>(block_count) - 1U == last_number / 30U) {
        auto& last = composite[block_count - 1U];
        last = static_cast<u8>(last |
            static_cast<u8>(~kBoundaryMasks.at_or_below[last_number % 30U]));
    }
}

// Maps every wheel product to its absolute block offset within a prime-sized period.
[[nodiscard]] constexpr auto make_absolute_offsets() noexcept {
    std::array<std::array<u8, 8>, 8> offsets{};
    for (std::size_t p = 0U; p < kResidues.size(); ++p) {
        for (std::size_t q = 0U; q < kResidues.size(); ++q) {
            offsets[p][q] = static_cast<u8>(kResidues[p] * kResidues[q] / 30U);
        }
    }
    return offsets;
}

constexpr auto kAbsoluteOffsets = make_absolute_offsets();

// Marks a base prime with compile-time wheel masks and bounded partial periods.
template <std::size_t PI>
void mark_prime_phase(std::span<u8> composite,
                const std::size_t block_count,
                const u64 first_block,
                const u64 high,
                const u32 prime) noexcept {
    const u64 square = static_cast<u64>(prime) * prime;
    if (square > high) {
        return;
    }
    // Starting at the block containing p*p may mark extra composites, never p itself.
    const u64 start_block = std::max(first_block, square / 30U);
    const u32 limit = static_cast<u32>(block_count);
    u32 block = static_cast<u32>(start_block - first_block);
    if (block >= limit) {
        return;
    }

    const u32 p_blocks = prime / 30U;
    std::array<u32, 8> offsets{};
    for (std::size_t i = 0U; i < offsets.size(); ++i) {
        offsets[i] = p_blocks * kResidues[i] + kAbsoluteOffsets[PI][i];
    }
    const auto& masks = kProductMasks[PI];
    // floor(p*p/30) = (p/30)*p + floor(p*(p%30)/30).
    const u32 phase = start_block == square / 30U
        ? offsets[PI] : static_cast<u32>(start_block % prime);
    if (phase != 0U) {
        const u32 remaining = limit - block;
        for (std::size_t i = 0U; i < offsets.size(); ++i) {
            if (offsets[i] >= phase && offsets[i] - phase < remaining) {
                auto& byte = composite[block + (offsets[i] - phase)];
                byte = static_cast<u8>(byte | masks[i]);
            }
        }
        const u32 advance = prime - phase;
        if (advance >= remaining) {
            return;
        }
        block += advance;
    }

    while (prime <= limit - block) {
        u8* const base = composite.data() + block;
        base[offsets[0]] = static_cast<u8>(base[offsets[0]] | masks[0]);
        base[offsets[1]] = static_cast<u8>(base[offsets[1]] | masks[1]);
        base[offsets[2]] = static_cast<u8>(base[offsets[2]] | masks[2]);
        base[offsets[3]] = static_cast<u8>(base[offsets[3]] | masks[3]);
        base[offsets[4]] = static_cast<u8>(base[offsets[4]] | masks[4]);
        base[offsets[5]] = static_cast<u8>(base[offsets[5]] | masks[5]);
        base[offsets[6]] = static_cast<u8>(base[offsets[6]] | masks[6]);
        base[offsets[7]] = static_cast<u8>(base[offsets[7]] | masks[7]);
        block += prime;
    }
    const u32 remaining = limit - block;
    for (std::size_t i = 0U; i < offsets.size() && offsets[i] < remaining; ++i) {
        auto& byte = composite[block + offsets[i]];
        byte = static_cast<u8>(byte | masks[i]);
    }
}

// Describes the next represented multiplier for every residue modulo 30.
struct NextMultiplier final {
    u8 advance;
    u8 state;
};

// Generates the first reachable wheel residue and its distance.
[[nodiscard]] constexpr auto make_next_multipliers() noexcept {
    std::array<NextMultiplier, 30> result{};
    for (unsigned r = 0U; r < result.size(); ++r) {
        unsigned advance = 0U;
        while (kResidueIndex[(r + advance) % 30U] == 0xFFU) {
            ++advance;
        }
        result[r] = {static_cast<u8>(advance), kResidueIndex[(r + advance) % 30U]};
    }
    return result;
}

constexpr auto kNextMultipliers = make_next_multipliers();

// Marks a sparse factor directly, avoiding eight offset calculations for a short segment.
void mark_sparse_prime(std::span<u8> composite, const u64 first_block,
                       const u64 high, const u32 prime) noexcept {
    const u64 p = prime;
    const u64 square = p * p;
    if (square > high) {
        return;
    }
    const u64 lower = std::max(square, first_block * 30U);
    const u64 remainder = lower % p;
    const u64 quotient = lower / p + static_cast<u64>(remainder != 0U);
    const auto next = kNextMultipliers[quotient % 30U];
    u64 distance = (remainder == 0U ? 0U : p - remainder) + p * next.advance;
    if (distance > high - lower) {
        return;
    }
    u64 value = lower + distance;
    u8 state = next.state;
    const auto& masks = kProductMasks[kResidueIndex[prime % 30U]];
    for (;;) {
        auto& byte = composite[static_cast<std::size_t>(value / 30U - first_block)];
        byte = static_cast<u8>(byte | masks[state]);
        distance = p * kWheelGaps[state];
        if (distance > high - value) {
            break;
        }
        value += distance;
        state = static_cast<u8>((state + 1U) & 7U);
    }
}

// Selects one of eight portable, compile-time-specialized residue kernels.
void mark_prime(std::span<u8> composite, const std::size_t block_count,
                const u64 first_block, const u64 high, const u32 prime) noexcept {
    if (prime > block_count) {
        mark_sparse_prime(composite, first_block, high, prime);
        return;
    }
    switch (kResidueIndex[prime % 30U]) {
    case 0U: mark_prime_phase<0U>(composite, block_count, first_block, high, prime); break;
    case 1U: mark_prime_phase<1U>(composite, block_count, first_block, high, prime); break;
    case 2U: mark_prime_phase<2U>(composite, block_count, first_block, high, prime); break;
    case 3U: mark_prime_phase<3U>(composite, block_count, first_block, high, prime); break;
    case 4U: mark_prime_phase<4U>(composite, block_count, first_block, high, prime); break;
    case 5U: mark_prime_phase<5U>(composite, block_count, first_block, high, prime); break;
    case 6U: mark_prime_phase<6U>(composite, block_count, first_block, high, prime); break;
    case 7U: mark_prime_phase<7U>(composite, block_count, first_block, high, prime); break;
    default: break; // Non-wheel factors are excluded by construction.
    }
}

// Counts clear candidate bits; every clear bit represents one prime after sieving.
[[nodiscard]] u64 count_clear_bits(std::span<const u8> composite,
                                   const std::size_t block_count) noexcept {
    u64 set_bits = 0U;
    std::size_t index = 0U;
    for (; index + sizeof(u64) <= block_count; index += sizeof(u64)) {
        u64 word = 0U;
        std::memcpy(&word, composite.data() + index, sizeof(word));
        set_bits += static_cast<u64>(std::popcount(word));
    }
    for (; index < block_count; ++index) {
        set_bits += static_cast<u64>(std::popcount(static_cast<unsigned>(composite[index])));
    }
    return static_cast<u64>(block_count) * 8U - set_bits;
}

// Finds the numerically greatest clear wheel candidate in a processed segment.
[[nodiscard]] u64 find_last_prime(std::span<const u8> composite,
                                  const std::size_t block_count,
                                  const u64 first_block) noexcept {
    constexpr u64 maximum = (std::numeric_limits<u64>::max)();
    for (std::size_t index = block_count; index > 0U; --index) {
        const u8 available = static_cast<u8>(~composite[index - 1U]);
        if (available == 0U) {
            continue;
        }
        const u64 absolute_block = first_block + static_cast<u64>(index - 1U);
        const u64 base = absolute_block * 30U;
        for (int ri = 7; ri >= 0; --ri) {
            const u8 mask = static_cast<u8>(u8{1U} << static_cast<unsigned>(ri));
            const u64 residue = static_cast<u64>(kResidues[static_cast<std::size_t>(ri)]);
            if ((available & mask) != 0U && residue <= maximum - base) {
                return base + residue;
            }
        }
    }
    return 0U;
}

// Seeds and marks one bounded wheel span with all relevant base primes.
void sieve_block_span(std::span<u8> composite,
                      const u64 first_block,
                      const std::size_t block_count,
                      const u64 first_number,
                      const u64 last_number,
                      const std::vector<u32>& base_primes) noexcept {
    const u64 end_block = first_block + static_cast<u64>(block_count);
    const u64 max_block_plus_one = ((std::numeric_limits<u64>::max)() / 30U) + 1U;
    const u64 natural_high = end_block >= max_block_plus_one
                                 ? (std::numeric_limits<u64>::max)()
                                 : end_block * 30U - 1U;
    const u64 high = std::min(last_number, natural_high);

    // Seed and strike dense factors in bounded tiles before processing larger factors.
    // The thresholds are portable tuning constants, not assumed cache geometry.
    constexpr std::size_t tile_capacity = 32768U;
    constexpr u32 dense_limit = 4096U;
    std::size_t dense_count = 0U;
    if (block_count > tile_capacity) {
        while (dense_count < base_primes.size() && base_primes[dense_count] <= dense_limit) {
            ++dense_count;
        }
        for (std::size_t offset = 0U; offset < block_count;) {
            const auto length = std::min(tile_capacity, block_count - offset);
            const u64 tile_first = first_block + offset;
            const u64 tile_last = tile_first + length - 1U;
            const u64 tile_high = tile_last == kMaximumSupportedNumber / 30U
                ? high : std::min(high, (tile_last + 1U) * 30U - 1U);
            const auto tile = composite.subspan(offset, length);
            seed_segment(tile, length, tile_first, first_number, last_number);
            for (std::size_t j = 0U; j < dense_count; ++j) {
                const u32 prime = base_primes[j];
                if (static_cast<u64>(prime) * prime > tile_high) { break; }
                mark_prime(tile, length, tile_first, tile_high, prime);
            }
            offset += length;
        }
    } else {
        seed_segment(composite, block_count, first_block, first_number, last_number);
    }
    for (std::size_t j = dense_count; j < base_primes.size(); ++j) {
        const u32 prime = base_primes[j];
        if (static_cast<u64>(prime) * prime > high) { break; }
        mark_prime(composite, block_count, first_block, high, prime);
    }
}

// Processes a bounded contiguous wheel span and summarizes the surviving candidates.
[[nodiscard]] SieveResult process_block_span(std::span<u8> composite,
                                             const u64 first_block,
                                             const std::size_t block_count,
                                             const u64 first_number,
                                             const u64 last_number,
                                             const std::vector<u32>& base_primes) noexcept {
    sieve_block_span(composite, first_block, block_count, first_number, last_number, base_primes);
    SieveResult result{};
    result.count = count_clear_bits(composite, block_count);
    if (result.count != 0U) {
        result.last_prime = find_last_prime(composite, block_count, first_block);
    }
    return result;
}

// Enumerates base factors in ascending order with bounded temporary wheel storage.
// A visitor may consume them directly or retain them for reuse by multiple segments.
template <typename Visitor>
void visit_wheel_base_primes(const u64 root, Visitor&& visit) {
    static_cast<void>(presieve_pattern());
    const auto factors = build_base_primes_odd(root);
    constexpr u64 first_block = kFirstUnmaskedPrime / 30U;
    const u64 last_block = root / 30U;
    const std::size_t capacity = static_cast<std::size_t>(
        std::min<u64>(kSegmentBlocks, last_block - first_block + 1U));
    const auto storage = std::make_unique_for_overwrite<u8[]>(capacity);
    for (u64 block = first_block; block <= last_block;) {
        const std::size_t count = static_cast<std::size_t>(
            std::min<u64>(capacity, last_block - block + 1U));
        const std::span<u8> composite(storage.get(), count);
        sieve_block_span(composite, block, count, kFirstUnmaskedPrime, root, factors);
        u64 base = block * 30U;
        for (const u8 byte : composite) {
            unsigned available = static_cast<u8>(~byte);
            while (available != 0U) {
                const unsigned ri = static_cast<unsigned>(std::countr_zero(available));
                visit(static_cast<u32>(base + kResidues[ri]));
                available &= available - 1U;
            }
            base += 30U;
        }
        block += count;
    }
}

// Builds reusable base factors; small roots use the simpler odd-only sieve.
[[nodiscard]] std::vector<u32> build_base_primes(const u64 limit) {
    const u64 root = isqrt_u64(limit);
    if (root < 1000000U) {
        return build_base_primes_odd(limit);
    }
    std::vector<u32> primes;
    // The estimate affects allocation only; vector growth handles any underestimation.
    const long double x = static_cast<long double>(root);
    const long double estimate = x / (std::log(x) - 1.2L);
    if (estimate > 0.0L && estimate < static_cast<long double>(primes.max_size())) {
        primes.reserve(static_cast<std::size_t>(estimate));
    }
    // Retains each factor for the subsequent independent range segments.
    visit_wheel_base_primes(root, [&primes](const u32 prime) { primes.push_back(prime); });
    return primes;
}

// Implements the allocation behavior expected by the canonical Dave's Garage benchmark.
class DaveBenchmarkSieve final {
public:
    // Allocates a fresh buffer; seed_segment initializes every byte before any read.
    explicit DaveBenchmarkSieve(const u64 limit)
        : limit_(limit),
          block_count_(static_cast<std::size_t>((limit / 30U) + 1U)),
          storage_(std::make_unique_for_overwrite<u8[]>(block_count_)) {}

    // Runs the single-buffer benchmark sieve and returns its validated summary values.
    [[nodiscard]] SieveResult run() noexcept {
        const std::size_t block_count = block_count_;
        const std::span<u8> composite(storage_.get(), block_count);
        seed_segment(composite, block_count, 0U, 0U, limit_);

        const u64 root = isqrt_u64(limit_);
        for (u64 block = 0U; block < static_cast<u64>(block_count); ++block) {
            const u64 base = block * 30U;
            for (u8 ri = 0U; ri < static_cast<u8>(kResidues.size()); ++ri) {
                const u64 prime = base + static_cast<u64>(kResidues[ri]);
                if (prime < kFirstUnmaskedPrime) {
                    continue;
                }
                if (prime > root) {
                    return finish(composite);
                }
                const u8 mask = static_cast<u8>(u8{1U} << ri);
                if ((composite[static_cast<std::size_t>(block)] & mask) == 0U) {
                    mark_prime(composite, block_count, 0U, limit_,
                               static_cast<u32>(prime));
                }
            }
        }
        return finish(composite);
    }

private:
    // Adds the eight small primes excluded by the original wheel and presieve.
    [[nodiscard]] SieveResult finish(std::span<const u8> composite) const noexcept {
        SieveResult result = small_prime_result(limit_);
        result.count += count_clear_bits(composite, composite.size());
        result.last_prime = find_last_prime(composite, composite.size(), 0U);
        return result;
    }

    u64 limit_;
    std::size_t block_count_;
    std::unique_ptr<u8[]> storage_;
};

// Stores one independent benchmark worker's pass count and final sieve result.
struct DaveWorkerState final {
    u64 passes = 0U;
    SieveResult last{};
    std::exception_ptr error{};
};

// Runs benchmark passes until the common deadline after synchronizing worker start time.
void run_dave_worker(DaveWorkerState& state,
                     std::latch& ready,
                     std::latch& start_gate,
                     const bool& cancelled,
                     const std::chrono::steady_clock::time_point& deadline) noexcept {
    try {
        ready.count_down();
        start_gate.wait();
        if (cancelled) {
            return;
        }
        do {
            DaveBenchmarkSieve sieve(kDaveBenchmarkLimit);
            state.last = sieve.run();
            ++state.passes;
        } while (std::chrono::steady_clock::now() < deadline);
    } catch (...) {
        state.error = std::current_exception();
    }
}

// Owns reusable segment storage for one independent normal-search worker.
struct WorkerState final {
    // Owns a buffer that is completely initialized by each segment seed.
    explicit WorkerState(const std::size_t block_capacity)
        : storage(std::make_unique_for_overwrite<u8[]>(block_capacity)) {}

    std::unique_ptr<u8[]> storage;
    SieveResult result{};
    u64 first_block = 0U;
    std::size_t block_count = 0U;
};

// Processes one range-relative segment and records enough geometry for ordered output.
void process_relative_segment(WorkerState& state,
                              const u64 relative_segment,
                              const RangeGeometry& geometry,
                              const u64 last_number,
                              const std::vector<u32>& base_primes) noexcept {
    const u64 segment_blocks = static_cast<u64>(geometry.segment_blocks);
    state.first_block = geometry.first_block + relative_segment * segment_blocks;
    const u64 remaining_blocks = geometry.last_block - state.first_block + 1U;
    state.block_count = static_cast<std::size_t>(std::min(segment_blocks, remaining_blocks));
    state.result = process_block_span(std::span<u8>(state.storage.get(), state.block_count),
                                      state.first_block,
                                      state.block_count,
                                      geometry.wheel_first_number,
                                      last_number,
                                      base_primes);
}

// Consumes the sorted base factors directly when one high-range segment needs them only once.
// Scratch allocations occur on the calling thread, so allocation failures propagate normally.
void process_streamed_segment(WorkerState& state, const RangeGeometry& geometry,
                              const u64 last_number) {
    state.first_block = geometry.first_block;
    state.block_count = static_cast<std::size_t>(geometry.block_count);
    const std::span<u8> composite(state.storage.get(), state.block_count);
    seed_segment(composite, state.block_count, state.first_block,
                 geometry.wheel_first_number, last_number);
    // Marks each factor immediately; no complete base-prime list is retained.
    visit_wheel_base_primes(isqrt_u64(last_number), [&](const u32 prime) noexcept {
        mark_prime(composite, state.block_count, state.first_block, last_number, prime);
    });
    state.result.count = count_clear_bits(composite, state.block_count);
    state.result.last_prime = state.result.count == 0U ? 0U
        : find_last_prime(composite, state.block_count, state.first_block);
}

// Reuses fixed worker slots for ordered segment work and bounded factor batches.
template <typename Job>
class WorkerBatchPool final {
public:
    // Starts persistent workers and unwinds safely if construction fails.
    WorkerBatchPool(const unsigned worker_count, Job job)
        : job_(std::move(job)) {
        threads_.reserve(worker_count);
        try {
            for (unsigned worker = 0U; worker < worker_count; ++worker) {
                // Runs the persistent work loop for this fixed worker slot.
                threads_.emplace_back([this, worker]() noexcept { worker_loop(worker); });
            }
        } catch (...) {
            stop();
            throw;
        }
    }

    WorkerBatchPool(const WorkerBatchPool&) = delete;
    WorkerBatchPool& operator=(const WorkerBatchPool&) = delete;

    // Stops and joins all workers before releasing the pool.
    ~WorkerBatchPool() {
        stop();
    }

    // Starts one generation of at most worker_count jobs and waits for completion.
    void process_batch(const u64 batch_start, const unsigned active_workers) {
        {
            std::lock_guard<std::mutex> lock(mutex_);
            batch_start_ = batch_start;
            active_workers_ = active_workers;
            completed_workers_ = 0U;
            ++generation_;
        }
        start_cv_.notify_all();

        std::unique_lock<std::mutex> lock(mutex_);
        // Waits until all assigned segment slots have been completed.
        done_cv_.wait(lock, [this, active_workers] {
            return completed_workers_ == active_workers;
        });
    }

private:
    // Waits for new work generations and processes only the slot assigned to this worker index.
    void worker_loop(const unsigned worker) noexcept {
        u64 observed_generation = 0U;
        std::unique_lock<std::mutex> lock(mutex_);
        for (;;) {
            // Wakes for a new generation or shutdown.
            start_cv_.wait(lock, [this, observed_generation] {
                return stopping_ || generation_ != observed_generation;
            });
            if (stopping_) {
                return;
            }

            observed_generation = generation_;
            const u64 batch_start = batch_start_;
            const unsigned active_workers = active_workers_;
            if (worker >= active_workers) {
                continue;
            }

            lock.unlock();
            job_(worker, batch_start + static_cast<u64>(worker));
            lock.lock();

            ++completed_workers_;
            if (completed_workers_ == active_workers_) {
                done_cv_.notify_one();
            }
        }
    }

    // Wakes all sleeping workers and joins them exactly once, including constructor-failure cleanup.
    void stop() noexcept {
        {
            std::lock_guard<std::mutex> lock(mutex_);
            if (stopping_) {
                return;
            }
            stopping_ = true;
        }
        start_cv_.notify_all();
        for (auto& thread : threads_) {
            if (thread.joinable()) {
                thread.join();
            }
        }
    }

    Job job_;
    std::vector<std::jthread> threads_;
    std::mutex mutex_;
    std::condition_variable start_cv_;
    std::condition_variable done_cv_;
    u64 generation_ = 0U;
    u64 batch_start_ = 0U;
    unsigned active_workers_ = 0U;
    unsigned completed_workers_ = 0U;
    bool stopping_ = false;
};

// Streams one bounded batch of sorted factors to each independent destination segment.
// A completed generation makes all writes visible before the shared batch is reused.
void process_streamed_segments(std::vector<WorkerState>& states,
                               const RangeGeometry& geometry,
                               const u64 last_number) {
    // Distinguishes initialization, immutable factor consumption and final reduction.
    enum class Action { seed, mark, finish };
    // Updated only between completed pool generations under the pool mutex handoff.
    Action action = Action::seed;
    std::vector<u32> factors;
    constexpr std::size_t batch_capacity = 65536U;
    factors.reserve(batch_capacity);
    const auto workers = static_cast<unsigned>(states.size());
    // Performs one generation on the private buffer of this worker only.
    WorkerBatchPool pool(workers, [&](const unsigned worker, const u64 segment) noexcept {
        auto& state = states[worker];
        if (action == Action::seed) {
            state.first_block = geometry.first_block + segment * geometry.segment_blocks;
            state.block_count = static_cast<std::size_t>(std::min<u64>(
                geometry.segment_blocks, geometry.last_block - state.first_block + 1U));
            seed_segment(std::span<u8>(state.storage.get(), state.block_count), state.block_count,
                         state.first_block, geometry.wheel_first_number, last_number);
        } else if (action == Action::mark) {
            const u64 last_block = state.first_block + state.block_count - 1U;
            const u64 high = last_block == kMaximumSupportedNumber / 30U ? last_number
                : std::min(last_number, (last_block + 1U) * 30U - 1U);
            const std::span<u8> composite(state.storage.get(), state.block_count);
            for (const u32 prime : factors) {
                if (static_cast<u64>(prime) * prime > high) { break; }
                mark_prime(composite, state.block_count, state.first_block, high, prime);
            }
        } else {
            const std::span<const u8> composite(state.storage.get(), state.block_count);
            state.result.count = count_clear_bits(composite, state.block_count);
            state.result.last_prime = state.result.count == 0U ? 0U
                : find_last_prime(composite, state.block_count, state.first_block);
        }
    });
    pool.process_batch(0U, workers);
    action = Action::mark;
    // Supplies one bounded factor batch at a time; the workers finish before clearing it.
    visit_wheel_base_primes(isqrt_u64(last_number), [&](const u32 prime) {
        factors.push_back(prime);
        if (factors.size() == batch_capacity) {
            pool.process_batch(0U, workers);
            factors.clear();
        }
    });
    if (!factors.empty()) { pool.process_batch(0U, workers); }
    action = Action::finish;
    pool.process_batch(0U, workers);
}

// Selects streaming only when all destination segments can remain resident at once.
[[nodiscard]] bool use_factor_stream(const RangeGeometry& geometry, const u64 last_number,
                                      const unsigned workers) noexcept {
    return (geometry.segment_count == 1U && last_number >= 1000000000000ULL) ||
           (geometry.segment_count <= workers && last_number >= 10000000000000000ULL);
}

// Assigns disjoint segments to one counting worker with a fixed cyclic stride.
void worker_run(WorkerState& state,
                const u64 first_relative_segment,
                const u64 stride,
                const RangeGeometry& geometry,
                const u64 last_number,
                const std::vector<u32>& base_primes) noexcept {
    SieveResult local{};
    const u64 capacity = geometry.segment_blocks;
    u8* const storage = state.storage.get();
    for (u64 segment = first_relative_segment;
         segment < geometry.segment_count;
         segment += stride) {
        const u64 first = geometry.first_block + segment * capacity;
        const auto count = static_cast<std::size_t>(std::min(capacity, geometry.last_block - first + 1U));
        const auto result = process_block_span(std::span<u8>(storage, count), first, count,
                                               geometry.wheel_first_number, last_number, base_primes);
        local.count += result.count;
        local.last_prime = std::max(local.last_prime, result.last_prime);
    }
    state.result = local;
}

// Owns a bounded output buffer and converts directly into its unused storage.
class PrimeOutputBuffer final {
public:
    // Allocates text storage without initializing bytes that will be overwritten.
    explicit PrimeOutputBuffer(std::ostream& sink)
        : sink_(sink), storage_(std::make_unique_for_overwrite<char[]>(kCapacity)) {}

    // Appends one value, reserving room for all 20 decimal digits and the newline.
    void append(const u64 value) {
        if (used_ > kCapacity - kLineCapacity) { flush(); }
        append_unchecked(value);
    }

    // Emits one wheel block in residue order, reserving room once for all eight values.
    void append_block(unsigned available, const u64 base) {
        if (available == 0U) { return; }
        if (used_ > kCapacity - 8U * kLineCapacity) { flush(); }
        while (available != 0U) {
            const auto index = static_cast<std::size_t>(std::countr_zero(available));
            append_unchecked(base + kResidues[index]);
            available &= available - 1U;
        }
    }

    // Writes only initialized bytes and propagates stream failure.
    void flush() {
        if (used_ == 0U) { return; }
        sink_.write(storage_.get(), static_cast<std::streamsize>(used_));
        if (!sink_) { throw std::runtime_error("output stream write failed"); }
        used_ = 0U;
    }

private:
    // Converts into a reserved 21-byte span without copying through a temporary array.
    void append_unchecked(const u64 value) {
        char* const begin = storage_.get() + used_;
        const auto converted = std::to_chars(begin, begin + 20U, value);
        if (converted.ec != std::errc{}) {
            throw std::runtime_error("internal decimal conversion failed");
        }
        *converted.ptr = '\n';
        used_ += static_cast<std::size_t>(converted.ptr - begin) + 1U;
    }

    static constexpr std::size_t kCapacity = 1U << 20U;
    static constexpr std::size_t kLineCapacity = 21U;
    std::ostream& sink_;
    std::unique_ptr<char[]> storage_;
    std::size_t used_ = 0U;
};

// Appends only intersecting blocks, applying output boundaries once and bounding buffered output.
void append_segment_primes(PrimeOutputBuffer& output,
                           std::span<const u8> composite,
                           const std::size_t block_count,
                           const u64 first_block,
                           const u64 output_first_number,
                           const u64 output_last_number) {
    const u64 output_first_block = output_first_number / 30U;
    const u64 output_last_block = output_last_number / 30U;
    const u64 begin = std::max(first_block, output_first_block);
    const u64 end = std::min(first_block + block_count - 1U, output_last_block);
    if (begin > end) {
        return;
    }
    const std::size_t start = static_cast<std::size_t>(begin - first_block);
    const std::size_t stop = static_cast<std::size_t>(end - first_block);
    const unsigned lower = begin == output_first_block
        ? kBoundaryMasks.at_or_above[output_first_number % 30U] : 0xFFU;
    const unsigned upper = end == output_last_block
        ? kBoundaryMasks.at_or_below[output_last_number % 30U] : 0xFFU;
    if (start == stop) {
        output.append_block(static_cast<u8>(~composite[start]) & lower & upper,
                                begin * 30U);
        return;
    }
    output.append_block(static_cast<u8>(~composite[start]) & lower, begin * 30U);
    u64 base = begin * 30U;
    for (std::size_t block = start + 1U; block < stop; ++block) {
        base += 30U;
        output.append_block(static_cast<u8>(~composite[block]), base);
    }
    output.append_block(static_cast<u8>(~composite[stop]) & upper, end * 30U);
}

} // namespace

// Returns a conservative useful upper bound: no more workers than independent segments or hardware threads.
unsigned max_useful_threads(const u64 first_number, const u64 last_number) noexcept {
    const RangeGeometry geometry = make_range_geometry(first_number, last_number);
    if (geometry.segment_count <= 1U) {
        return 1U;
    }

    unsigned hardware = std::thread::hardware_concurrency();
    if (hardware == 0U) {
        hardware = 1U;
    }
    const u64 bounded = std::min<u64>(static_cast<u64>(hardware), geometry.segment_count);
    return static_cast<unsigned>(bounded);
}

// Searches an inclusive range without producing the prime list.
SieveResult run_range(const u64 first_number,
                      const u64 last_number,
                      unsigned thread_count) {
    if (first_number < 2U || first_number > last_number) {
        throw std::invalid_argument("invalid prime search range");
    }

    SieveResult total = small_prime_result_range(first_number, last_number);
    RangeGeometry geometry = make_range_geometry(first_number, last_number);
    if (geometry.segment_count == 0U) {
        return total;
    }

    // Materialize the presieve before entering noexcept worker code so allocation failures propagate.
    static_cast<void>(presieve_pattern());

    if (thread_count == 0U) {
        thread_count = 1U;
    }
    thread_count = std::min(thread_count, max_useful_threads(first_number, last_number));
    geometry = adapt_geometry(geometry, first_number, last_number, thread_count);

    // Base primes only need to reach sqrt(last_number), independent of first_number.
    const bool stream_factors = use_factor_stream(geometry, last_number, thread_count);
    const std::vector<u32> base_primes = stream_factors ? std::vector<u32>{} : build_base_primes(last_number);
    const unsigned workers = static_cast<unsigned>(
        std::min<u64>(static_cast<u64>(thread_count), geometry.segment_count));
    const std::size_t worker_block_capacity = static_cast<std::size_t>(
        std::min<u64>(static_cast<u64>(geometry.segment_blocks), geometry.block_count));

    std::vector<WorkerState> states;
    states.reserve(workers);
    for (unsigned worker = 0U; worker < workers; ++worker) {
        states.emplace_back(worker_block_capacity);
    }

    if (stream_factors) {
        if (workers == 1U) { process_streamed_segment(states[0], geometry, last_number); }
        else { process_streamed_segments(states, geometry, last_number); }
    } else if (workers == 1U) {
        worker_run(states[0], 0U, 1U, geometry, last_number, base_primes);
    } else {
        std::vector<std::jthread> threads;
        threads.reserve(workers);
        for (unsigned worker = 0U; worker < workers; ++worker) {
            // Processes this worker's disjoint cyclic segment sequence.
            threads.emplace_back([&, worker]() noexcept {
                worker_run(states[worker],
                           static_cast<u64>(worker),
                           static_cast<u64>(workers),
                           geometry,
                           last_number,
                           base_primes);
            });
        }
        for (auto& thread : threads) {
            thread.join();
        }
    }

    for (const WorkerState& state : states) {
        total.count += state.result.count;
        total.last_prime = std::max(total.last_prime, state.result.last_prime);
    }
    return total;
}

// Searches the range and emits only the selected output subrange in strictly ascending order.
SieveResult run_range_and_write(const u64 first_number,
                                const u64 last_number,
                                const u64 output_first_number,
                                const u64 output_last_number,
                                unsigned thread_count,
                                std::ostream& output) {
    if (first_number < 2U || first_number > last_number ||
        output_first_number < first_number || output_last_number > last_number ||
        output_first_number > output_last_number) {
        throw std::invalid_argument("invalid search or output range");
    }

    SieveResult total = small_prime_result_range(first_number, last_number);
    PrimeOutputBuffer buffer(output);

    // The eight excluded small primes are written explicitly when selected for output.
    for (const u64 prime : kSmallPrimes) {
        if (prime >= output_first_number && prime <= output_last_number) {
            buffer.append(prime);
        }
    }

    RangeGeometry geometry = make_range_geometry(first_number, last_number);
    if (geometry.segment_count != 0U) {
        // Materialize the presieve before entering noexcept worker code so allocation failures propagate.
        static_cast<void>(presieve_pattern());

        if (thread_count == 0U) {
            thread_count = 1U;
        }
        thread_count = std::min(thread_count, max_useful_threads(first_number, last_number));
        geometry = adapt_geometry(geometry, first_number, last_number, thread_count);

        const bool stream_factors = use_factor_stream(geometry, last_number, thread_count);
        const std::vector<u32> base_primes = stream_factors ? std::vector<u32>{} : build_base_primes(last_number);
        const unsigned workers = static_cast<unsigned>(
            std::min<u64>(static_cast<u64>(thread_count), geometry.segment_count));
        const std::size_t worker_block_capacity = static_cast<std::size_t>(
            std::min<u64>(static_cast<u64>(geometry.segment_blocks), geometry.block_count));

        std::vector<WorkerState> states;
        states.reserve(workers);
        for (unsigned worker = 0U; worker < workers; ++worker) {
            states.emplace_back(worker_block_capacity);
        }

        // Process at most one segment per worker at a time, then serialize completed segments in order.
        // A persistent pool bounds memory and avoids repeatedly creating threads for very large ranges.
        if (stream_factors && workers > 1U) {
            process_streamed_segments(states, geometry, last_number);
            for (const auto& state : states) {
                total.count += state.result.count;
                total.last_prime = std::max(total.last_prime, state.result.last_prime);
                append_segment_primes(buffer,
                    std::span<const u8>(state.storage.get(), state.block_count), state.block_count,
                    state.first_block, output_first_number, output_last_number);
            }
        } else if (workers == 1U) {
            for (u64 segment = 0U; segment < geometry.segment_count; ++segment) {
                if (stream_factors) {
                    process_streamed_segment(states[0], geometry, last_number);
                } else {
                    process_relative_segment(states[0], segment, geometry, last_number, base_primes);
                }
                total.count += states[0].result.count;
                total.last_prime = std::max(total.last_prime, states[0].result.last_prime);
                append_segment_primes(buffer,
                                      std::span<const u8>(states[0].storage.get(), states[0].block_count),
                                      states[0].block_count,
                                      states[0].first_block,
                                      output_first_number,
                                      output_last_number);
            }
        } else {
            // Assigns one independent segment to each persistent worker slot.
            WorkerBatchPool pool(workers, [&](const unsigned worker, const u64 segment) noexcept {
                process_relative_segment(states[worker], segment, geometry, last_number, base_primes);
            });
            for (u64 batch_start = 0U; batch_start < geometry.segment_count;
                 batch_start += static_cast<u64>(workers)) {
                const unsigned active = static_cast<unsigned>(std::min<u64>(
                    static_cast<u64>(workers), geometry.segment_count - batch_start));
                pool.process_batch(batch_start, active);

                for (unsigned worker = 0U; worker < active; ++worker) {
                    total.count += states[worker].result.count;
                    total.last_prime = std::max(total.last_prime, states[worker].result.last_prime);
                    append_segment_primes(buffer,
                                          std::span<const u8>(states[worker].storage.get(), states[worker].block_count),
                                          states[worker].block_count,
                                          states[worker].first_block,
                                          output_first_number,
                                          output_last_number);
                }
            }
        }
    }

    buffer.flush();
    return total;
}

// Preserves the previous [2, limit] counting API.
SieveResult run(const u64 limit, const unsigned thread_count) {
    if (limit < 2U) {
        return {};
    }
    return run_range(2U, limit, thread_count);
}

// Preserves the previous [2, limit] output API while using the new one-prime-per-line format.
SieveResult run_and_print(const u64 limit, std::ostream& output) {
    if (limit < 2U) {
        return {};
    }
    return run_range_and_write(2U, limit, 2U, limit, 1U, output);
}

// Returns the runtime-reported hardware-thread ceiling for the canonical benchmark.
unsigned max_benchmark_threads() noexcept {
    const unsigned hardware = std::thread::hardware_concurrency();
    return hardware == 0U ? 1U : hardware;
}

// Computes a representable deadline without overflowing the clock's duration.
[[nodiscard]] static std::chrono::steady_clock::time_point checked_deadline(
    const std::chrono::steady_clock::time_point start,
    const std::chrono::steady_clock::duration duration) {
    if (start > std::chrono::steady_clock::time_point::max() - duration) {
        throw std::invalid_argument("benchmark duration exceeds clock range");
    }
    return start + duration;
}

// Executes the canonical 5-second benchmark and validates the known one-million result.
DaveBenchmarkResult run_daves_benchmark(unsigned thread_count, double minimum_seconds) {
    if (!(minimum_seconds > 0.0)) {
        minimum_seconds = 5.0;
    }
    if (thread_count == 0U) {
        thread_count = 1U;
    }
    thread_count = std::min(thread_count, max_benchmark_threads());

    // Materialize the reusable wheel seed before timing benchmark passes.
    static_cast<void>(presieve_pattern());

    DaveBenchmarkResult result{};
    result.threads = thread_count;

    using Clock = std::chrono::steady_clock;
    const auto requested = std::chrono::duration<long double>(minimum_seconds);
    // Leave ample conversion headroom, including on platforms with a double-width long double.
    if (!std::isfinite(minimum_seconds) ||
        requested > std::chrono::duration<long double>(Clock::duration::max() / 2)) {
        throw std::invalid_argument("benchmark duration exceeds clock range");
    }
    const auto duration = std::chrono::duration_cast<Clock::duration>(requested);
    if (thread_count == 1U) {
        const auto start = std::chrono::steady_clock::now();
        const auto deadline = checked_deadline(start, duration);
        do {
            DaveBenchmarkSieve sieve(kDaveBenchmarkLimit);
            result.sieve = sieve.run();
            ++result.passes;
        } while (std::chrono::steady_clock::now() < deadline);
        const auto end = std::chrono::steady_clock::now();
        result.elapsed_seconds = std::chrono::duration<double>(end - start).count();
    } else {
        std::vector<DaveWorkerState> states(static_cast<std::size_t>(thread_count));
        std::latch ready(static_cast<std::ptrdiff_t>(thread_count));
        std::latch start_gate(1);
        bool cancelled = false;
        auto deadline = std::chrono::steady_clock::time_point{};
        std::vector<std::jthread> workers;
        workers.reserve(static_cast<std::size_t>(thread_count));
        try {
            for (unsigned worker = 0U; worker < thread_count; ++worker) {
                // Waits for the common start gate or constructor-failure cancellation.
                workers.emplace_back([&, worker]() noexcept {
                    run_dave_worker(states[static_cast<std::size_t>(worker)],
                                    ready, start_gate, cancelled, deadline);
                });
            }
        } catch (...) {
            cancelled = true;
            start_gate.count_down();
            throw;
        }

        const auto start = std::chrono::steady_clock::now();
        try {
            deadline = checked_deadline(start, duration);
        } catch (...) {
            cancelled = true;
            start_gate.count_down();
            throw;
        }
        ready.wait();
        start_gate.count_down();
        for (auto& worker : workers) {
            worker.join();
        }
        const auto end = std::chrono::steady_clock::now();
        result.elapsed_seconds = std::chrono::duration<double>(end - start).count();

        bool first = true;
        for (const DaveWorkerState& state : states) {
            if (state.error) {
                std::rethrow_exception(state.error);
            }
            result.passes += state.passes;
            if (first) {
                result.sieve = state.last;
                first = false;
            } else if (state.last.count != result.sieve.count ||
                       state.last.last_prime != result.sieve.last_prime) {
                result.valid = false;
                return result;
            }
        }
    }

    result.valid = result.passes != 0U &&
                   result.sieve.count == kDaveBenchmarkPrimeCount &&
                   result.sieve.last_prime == kDaveBenchmarkLastPrime;
    return result;
}

} // namespace fast_sieve
