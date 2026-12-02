// Author: 'bformless'
// Location: Munich, Germany
// (c) 2019
// 
// ------------------------------------------------------------------------------------------------------------------------------------------------------------ 
// AGPLv3-only
// ------------------------------------------------------------------------------------------------------------------------------------------------------------
//
// Date: 07-31-2019
// changed on: 12-02-2026

#ifndef FAST_SIEVE_SIEVE_HPP
#define FAST_SIEVE_SIEVE_HPP

#include <cstdint>
#include <iosfwd>
#include <limits>

namespace fast_sieve {

// Unsigned 64-bit values are used for the complete supported search domain.
using u64 = std::uint64_t;

// The largest number accepted by the public range API and command-line interface.
inline constexpr u64 kMaximumSupportedNumber = (std::numeric_limits<u64>::max)();

// Dave's Garage benchmark always uses the canonical one-million upper bound.
inline constexpr u64 kDaveBenchmarkLimit = 1000000U;

// Summarizes an inclusive range; last_prime is zero if no prime exists.
struct SieveResult final {
    u64 count = 0U;
    u64 last_prime = 0U;
};

// Stores the canonical Dave's Garage benchmark result and validation state.
struct DaveBenchmarkResult final {
    u64 passes = 0U;
    double elapsed_seconds = 0.0;
    unsigned threads = 1U;
    SieveResult sieve{};
    bool valid = false;
};

// Searches [first_number, last_number], requiring 2 <= first_number <= last_number.
// Invalid ranges throw invalid_argument; allocation and worker failures propagate.
// Zero threads means one; larger requests are capped. Calls own independent state.
[[nodiscard]] SieveResult run_range(u64 first_number,
                                    u64 last_number,
                                    unsigned thread_count = 1U);

// Searches the inclusive range and writes selected primes one per line in ascending order.
// The output interval must be a non-empty subrange of the searched interval.
// The caller owns the stream and must prevent concurrent access to it.
// Invalid ranges throw invalid_argument; detected write failures propagate.
// On failure, a prefix may have been written. The caller flushes/closes the stream.
[[nodiscard]] SieveResult run_range_and_write(u64 first_number,
                                              u64 last_number,
                                              u64 output_first_number,
                                              u64 output_last_number,
                                              unsigned thread_count,
                                              std::ostream& output);

// Returns the largest thread count that can perform independent range-segment work.
// The result never exceeds std::thread::hardware_concurrency() when that value is known.
[[nodiscard]] unsigned max_useful_threads(u64 first_number, u64 last_number) noexcept;

// Compatibility wrapper that searches [2, limit].
[[nodiscard]] SieveResult run(u64 limit, unsigned thread_count = 1U);

// Compatibility wrapper that searches [2, limit] and writes every prime one per line.
[[nodiscard]] SieveResult run_and_print(u64 limit, std::ostream& output);

// Returns the maximum benchmark worker count reported by the C++ runtime.
[[nodiscard]] unsigned max_benchmark_threads() noexcept;

// Executes and validates the canonical Dave's Garage benchmark workload.
// Finite nonpositive durations select five seconds; nonfinite or excessive values throw.
// Zero threads means one; larger requests are capped.
[[nodiscard]] DaveBenchmarkResult run_daves_benchmark(unsigned thread_count = 1U,
                                                       double minimum_seconds = 5.0);

} // namespace fast_sieve

#endif
