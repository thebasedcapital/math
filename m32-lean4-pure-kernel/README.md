# A giant prime, proved from nothing.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25776316.svg)](https://doi.org/10.5281/zenodo.25776316)

Proving that a giant number is truly prime usually means trusting a long chain of software: external math libraries, native compilers, and specialized calculators.

This project takes that trust down to zero. It proves the primality of the 32nd Mersenne prime from first principles inside Lean's core kernel, with no external libraries, no shortcuts, and no compiler trust. The number is more than three times larger than the previous public formal-proof benchmark and verifies more than three times faster on a single Apple M4 machine.

## How It Compares

| Metric | Previous Public Benchmark (`thery/coqprime`) | This Proof (`Lean v4.37.1`) |
| :--- | :--- | :--- |
| **Prime formally proved** | $M_{31} = 2^{216091} - 1$ | **$M_{32} = 2^{756839} - 1$** |
| **Decimal digits** | `65,050` | **`227,832`** (`3.50x` larger) |
| **Lucas-Lehmer steps** | `216,089` | **`756,837`** (`740` chunks of `K = 1,024`) |
| **Wall-clock verification** | `8h 27m 25s` | **`2h 46m 11s`** (`9,971.10 s`, Apple M4 10-core) |
| **Trust model** | Coq `native_cast_no_check` (OCaml compiler) | **Pure-kernel `rfl`** (`[propext, Classical.choice, Quot.sound]`) |
| **Dependencies** | CoqPrime + Stdlib | **None** (pure Lean `v4.37.1` core only) |

## How It Works

1. **`MersenneLLSound.lean` (self-contained soundness proof):**
   - Defines standard primality `IsPrime (n : Nat) : Prop := n ≥ 2 ∧ ∀ d, d ∣ n → d = 1 ∨ d = n`.
   - Implements a CPS-forced Mersenne-folded evaluator (`forceNat`, `llStep`, `llLoop`, `llChunk`) that eliminates `m_whnf` thunk accumulation during long `rfl` reductions and proves single-fold exactness (`hi + lo < 2m` for all `p > 2`, `s < 2^p - 1`).
   - Proves `mersenne_prime_of_llChunk_eq_zero` from first principles in pure Lean 4 core using the finite ring $R_q = (\mathbb{Z}/q\mathbb{Z})[\sqrt{3}]$: if $M = 2^p - 1$ has a nontrivial factor $q$ with $q^2 \le M$, then $\omega = 2 + \sqrt{3}$ has exact multiplicative order $2^p$ in $R_q^\times$, yielding an injection $\mathrm{Fin}(2^p) \hookrightarrow \mathrm{Fin}(q^2 - 1)$ and contradicting the finite pigeonhole principle ($2^p \le q^2 - 1 \le 2^p - 2$).
   - Provides zero-unfolding chunk transitivity `llChunk_trans` with explicit step-sum witness `(hk : k₁ + k₂ = k)` so `Main.lean` stitches all `740` verified chunks in `1.0 s` without ever unfolding `llChunk`.

2. **`gen_m32_chunks.c` (C/GMP trace generator):**
   - Computes the exact `756,837`-step Lucas-Lehmer trajectory using GMP (`libgmp`) and emits `740` independent Lean modules (`Chunks/Chunk_000.lean` through `Chunk_739.lean`, `~268 MB` total) plus `Main.lean`.
   - Each chunk proves `llChunk 756839 1024 s_start_NNN = s_end_NNN := rfl` independently in parallel across all CPU cores.

## Reproduce From Scratch

### Prerequisites
- Lean `v4.37.1` via [`elan`](https://github.com/leanprover/elan)
- GMP (`libgmp`) + C compiler (`clang` or `gcc`)

### 1. Build the chunk generator
```bash
# macOS (Homebrew GMP)
clang -O3 -mcpu=native -I/opt/homebrew/include -L/opt/homebrew/lib -lgmp -o gen_m32_chunks gen_m32_chunks.c

# Linux (libgmp-dev)
# gcc -O3 -march=native -o gen_m32_chunks gen_m32_chunks.c -lgmp
```

### 2. Quick smoke test ($M_{19} = 2^{4253} - 1$, ~1.6 s)
```bash
./gen_m32_chunks emit 4253 1024 .
lake build Main
```

### 3. Full $M_{32} = 2^{756839} - 1$ world-record proof
```bash
rm -rf Chunks Main.lean
./gen_m32_chunks emit 756839 1024 .   # ~9.3 min on Apple M4
lake build Main                        # ~2h 46m on Apple M4 (10 cores), ~765 MB total disk
```

## Verified Output & Reference Telemetry

```text
Mersenne_756839.mersenne_756839_prime : MersenneLLSound.IsPrime (2 ^ 756839 - 1)
def MersenneLLSound.IsPrime : Nat → Prop :=
fun n => n ≥ 2 ∧ ∀ (d : Nat), d ∣ n → d = 1 ∨ d = n
'Mersenne_756839.mersenne_756839_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Measured on Apple M4 (16 GiB RAM, macOS arm64):

- **Toolchain:** `Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
- **Phase 1 (`gen_m32_chunks emit 756839 1024 .`):** `740` chunks (`268 MB`), `0.7365 ms/step`
- **Phase 2 (`lake build Main`):** `exit_code=0`, `1,489` jobs, `real 9971.10s` (`2h 46m 11s`), `user 52025.50s`, `sys 32040.92s`
- **`Main.lean` final assembly:** `1.0 s` (`Main.olean` = `1.3 MB`)
- **Total disk usage (source + `.lake`):** `765 MB`
- **`lean4checker` independent kernel replay (Lean `v4.37.1`):**
  - `lean4checker MersenneLLSound`: `exit=0` (`1.06 s`)
  - `lean4checker Main`: `exit=0` (`1.28 s`)
- **SHA-256:**
  - `MersenneLLSound.lean`: `7a37c7963301fe7226ef8b2f74a2dd507e6a33ba922ce995fe5e76644b95ca3c`
  - `Main.lean`: `61ef1209caad49fb258652cad13616c24e0ecc3ebae184c6c1c2978770a5b888`
  - `.lake/build/lib/lean/Main.olean`: `8ea04aa86f531f91fdd0d7058a98fb6f8566f31cfa2bb01aafc78120c6bb0615`
