# Sieve of Eratosthenes - Segmented Wheel-30 C++20

A portable C++20 prime sieve for inclusive 64-bit search ranges. My implementation combines a segmented Wheel-30 sieve, fused periodic presieving, specialized marking kernels, carried wheel states, adaptive bucket sieving, memory-efficient base-prime streaming, multithreading, ordered prime output, and a built-in Dave's Garage benchmark mode.

The source uses the C++ standard library only. No compiler intrinsics, inline assembly, or platform-specific source paths are required.

## Requirements

- C++20 compiler and standard library
- `std::latch`, `std::jthread`, `std::span`, `std::make_unique_for_overwrite`, and `<bit>` support
- Exact-width `std::uint8_t`, `std::uint16_t`, `std::uint32_t`, and `std::uint64_t` integer types
- Hosted C++ implementation with thread support for multithreaded operation

The numeric command-line domain extends through `UINT64_MAX` (`18446744073709551615`). This is a numeric interface limit, not a practical runtime or memory guarantee. Base primes are generated up to `floor(sqrt(lastnumber))`. Very large upper bounds can still require substantial time and memory; suitable high, narrow intervals use bounded base-prime streaming.

## Build

### GCC

```sh
g++ -std=c++20 -O3 -DNDEBUG -pthread -Wall -Wextra -Wpedantic main.cpp sieve.cpp -o bformless_fast_sieve
```

### Clang

```sh
clang++ -std=c++20 -O3 -DNDEBUG -pthread -Wall -Wextra -Wpedantic main.cpp sieve.cpp -o bformless_fast_sieve
```

### MSVC

```bat
cl /std:c++20 /O2 /EHsc /W4 main.cpp sieve.cpp /Fe:bformless_fast_sieve.exe
```

The exact compiler, flags, runtime library, operating system, and hardware affect benchmark results. Architecture-specific flags can be added for local experiments, but they are not required by the source code.

## Search mode

A normal search requires both inclusive range bounds:

```sh
bformless_fast_sieve --firstnumber 2 --lastnumber 1000000
```

By default, individual primes are not printed. The program reports summary metadata on `stderr`, including elapsed time, effective thread count, prime count, and the last prime found.

To write primes to standard output:

```sh
bformless_fast_sieve --firstnumber 2 --lastnumber 1000000 --outputconsole
```

To write primes to a file:

```sh
bformless_fast_sieve --firstnumber 2 --lastnumber 1000000000 --threads 8 --outputfile primes.txt
```

Output can be restricted to a subrange while the full search range is still sieved and counted:

```sh
bformless_fast_sieve --firstnumber 2 --lastnumber 1000000 --outputconsole --output_startnumber 1000 --output_endnumber 2000
```

Prime output is one decimal prime per line and remains in ascending numeric order. `stdout` is reserved for prime output or the benchmark record; summary and diagnostic metadata are written to `stderr`.

## Dave's Garage benchmark mode

Run the built-in five-second benchmark with the canonical limit of `1,000,000`:

```sh
bformless_fast_sieve --DavesBenchmark --threads 1
```

A successful benchmark validates a prime count of `78498` and last prime `999983`. The final semicolon-separated record uses the default label `bformless_fast_sieve_cpp20_wheel30_p19_pack113` unless `--benchmark-label` is supplied. The output follows the benchmark format but does not imply official eligibility or ranking.

Example with a custom label:

```sh
bformless_fast_sieve --DavesBenchmark --threads 14 --benchmark-label my_test
```

## Exit status

- `0`: successful search, successful benchmark, or help display
- `1`: runtime failure or failed benchmark validation
- `2`: invalid command line

## Command-line options

| Option | Meaning |
|---|---|
| `--firstnumber <N>` | Inclusive first search value. Required in search mode. Minimum: `2`. |
| `--lastnumber <N>` | Inclusive last search value. Required in search mode. Maximum: `18446744073709551615`. |
| `--outputconsole` | Write selected primes to `stdout`, one per line. Mutually exclusive with `--outputfile`. |
| `--outputfile <PATH>` | Write selected primes to `PATH`, one per line. Mutually exclusive with `--outputconsole`. |
| `--output_startnumber <N>` | First prime value eligible for output. Requires an output mode. Default: `--firstnumber`. |
| `--output_endnumber <N>` | Last prime value eligible for output. Requires an output mode. Default: `--lastnumber`. |
| `--threads <N>` | Requested worker count. Must be greater than zero. In search mode the effective count is capped by available hardware threads and independent range segments; benchmark mode is capped by available hardware threads. Default: `1`. |
| `--DavesBenchmark` | Run the canonical five-second benchmark with limit `1,000,000`. This selects benchmark mode instead of normal search mode. |
| `--benchmark-label <TEXT>` | Override the first field of the benchmark record. Benchmark mode only. The label must be non-empty and contain no semicolon, carriage return, or line feed. |
| `--help`, `-h` | Print the complete help text. |

Running the program without arguments also prints the help text and performs no sieve work.

## How the sieve works

The sieve uses a wheel modulo 30, storing the eight residues coprime to `2`, `3`, and `5` in one byte per 30-number block. A reusable seed covers `7`, `11`, `13`, and `17`; compact, padded periodic masks cover the remaining small factors through `113`. Portable 64-bit operations fuse multiple masks into fewer memory passes. For suitable large ranges, a shared runtime-generated mask bank extends the presieve within a fixed storage budget.

Specialized Wheel-30 marking kernels carry compact 8-byte states across consecutive tiles and segments. Adaptive segmentation uses 32 KiB and 128 KiB cache-oriented tiles and outer segments up to 1 MiB. Sparse factors use Wheel-2310 multiplier scheduling and a bucket ring with reusable storage. The underlying bitmap remains Wheel-30.

Base primes are generated using segmented sieving for large bounds and can be streamed in bounded parallel batches for suitable high, narrow intervals. Workers process disjoint ranges using private buffers and local results, sharing read-only data. Adaptive selection retains the stateless or streaming path where carried states are unsuitable. Prime output uses buffered decimal conversion and remains strictly ascending.

## Benchmarks

My reference system:

- CPU: i9-9940X
- Clock: 3.3 GHz
- Hyper-Threading: on
- Turbo: off
- SpeedStep: off
- Compiler: MSVC
- Build flags: GS GL W4 Gy Zc:wchar_t Zi Gm- O2 sdl Zc:inline fp:precise D "NDEBUG" "_CONSOLE" "_UNICODE" GT WX- Zc:forScope Gd Oi MD std:c++20 FC EHsc nologo Ot
- Operating System: Windows 10

These are my latest single-run measurements, using the previously documented system settings. They are not repeated-run statistics or a universal performance claim.

### 14 threads

```text
bformless_fast_sieve.exe --DavesBenchmark --threads 14
Passes: 1378351, Time: 5.000344, Avg: 3.62777261e-06, Limit: 1000000, Count: 78498, Valid: true
bformless_fast_sieve_cpp20_wheel30_p19_pack113;1378351;5.000344;14;algorithm=wheel,faithful=yes,bits=1
```

### 1 thread

```text
bformless_fast_sieve.exe --DavesBenchmark --threads 1
Passes: 118123, Time: 5.0000091, Avg: 4.2328836e-05, Limit: 1000000, Count: 78498, Valid: true
bformless_fast_sieve_cpp20_wheel30_p19_pack113;118123;5.000009;1;algorithm=wheel,faithful=yes,bits=1
```

### Direct comparison

`rogiervandam_extend`  
`██████████░░░░░░░░░░░░░░`

`bformless_fast_sieve_cpp20_wheel30_p19_pack113`  
`████████████████████████`

**Speed improvement:** `+133%` in favor of `bformless_fast_sieve_cpp20_wheel30_p19_pack113`


### Direct C++ comparison

`davepl_array_optimized`  
`███████░░░░░░░░░░░░░░░░░`

`BlackMark-5760of30030-os-hs-inv_bits<u32>-gcc`  
`███░░░░░░░░░░░░░░░░░░░░░`

`bformless_fast_sieve_cpp20_wheel30_p19_pack113`  
`████████████████████████`

**Speed improvement:** `+228.17%` vs. Dave Plummer, `+630.09%` vs. BlackMark.


### Direct comparison vs. primesieve 12.18

`primesieve_12_18`  
`███████████████████████░`

`bformless_fast_sieve_cpp20_wheel30_p19_pack113`  
`████████████████████████`

**Speed improvement:** `+5.73%` in favor of `bformless_fast_sieve_cpp20_wheel30_p19_pack113`


### Memory usage comparison vs. primesieve 12.18

`primesieve_12_18`  
`████████████████████████` 46.17 MiB

`bformless_fast_sieve_cpp20_wheel30_p19_pack113`  
`███░░░░░░░░░░░░░░░░░░░░░` 5.51 MiB

**Memory reduction:** `88.07%` in favor of `bformless_fast_sieve_cpp20_wheel30_p19_pack113`

Search interval: 100 million numbers near 10^16, 4 threads, GCC Native + LTO, median peak RSS.


##
### 1 trillion number search with 14 threads

```text
bformless_fast_sieve.exe --threads 14 --firstnumber 2 --lastnumber 1000000000000
elapsed_seconds=18.0217412
search_firstnumber=2
search_lastnumber=1000000000000
output_mode=none
threads=14
prime_count=37607912018
last_prime=999999999989
```

### 1 trillion number search with 1 thread

```text
bformless_fast_sieve.exe --threads 1 --firstnumber 2 --lastnumber 1000000000000
elapsed_seconds=233.250573
search_firstnumber=2
search_lastnumber=1000000000000
output_mode=none
threads=1
prime_count=37607912018
last_prime=999999999989
```

##
## Support the Developer and Future Projects

If you find this software useful, appreciate its performance, or benefit from its commercial use, please consider supporting the developer through a voluntary financial contribution.

Your support helps sustain not only the continued development and maintenance of this project, but also the developer's ongoing research, software development, and future projects.

Every contribution, no matter how small, is appreciated — even a cup of coffee. ---> https://paypal.me/Einzoggn

Financial support is entirely voluntary and does not affect or restrict any rights granted under the AGPL-3.0-only license.

Thank you!
