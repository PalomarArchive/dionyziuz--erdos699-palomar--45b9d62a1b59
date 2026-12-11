# Erdős Problem #699 — Verified Partial Results in Lean 4

Self-contained Lean 4 + Mathlib formalization and companion manuscript (`paper/main.tex`, `paper/main.pdf`) establishing **15 partial theorems and structural reductions** toward **Erdős Problem #699** (Erdős and Szekeres 1978; Guy, *Unsolved Problems in Number Theory*, B31).

> **Scope:** This repository does **not** resolve Erdős Problem #699 in full. Bounded small-$i$ interior cases (such as $i = 3$ with $128 \mid n$, $3 \nmid n$, or $96 \mid n$ strict three-bucket splits, and general bounded $i \ge 4$ outside the sub-power, Farey, and linear-ratio regimes) remain open.

## Problem Statement

Erdős Problem #699 asks whether for every $1 \le i < j \le n/2$ there exists a prime $p \ge i$ such that
$$p \mid \gcd\!\left(\binom{n}{i},\, \binom{n}{j}\right).$$

## Verified Theorems (`Challenge.lean` / `Solution.lean`)

All 15 public declarations in `namespace Erdos699` use **only standard Mathlib primitives** (`Nat.choose`, `Nat.gcd`, `Nat.Prime`, `Nat.log`, `ArithmeticFunction.vonMangoldt`, `Real.log`) with **zero custom definitions** in `Challenge.lean`, compile with `-DwarningAsError=true` with zero warnings, and depend strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`:

| # | Lean Declaration (`Erdos699.*`) | Summary |
|---:|---|---|
| 1 | `Erdos699.erdos699_i_le_two` | Complete closure for $1 \le i \le 2$ ($i < j < n$) |
| 2 | `Erdos699.erdos699_j_sq_lt_n` | Global large-$n$ closure $j^2 < n$ (no threshold on $i$) |
| 3 | `Erdos699.erdos699_boundary_complete` | Complete central boundary $2j \le n \le 2j + 1$ for all $1 \le i < j$ |
| 4 | `Erdos699.erdos699_j_le_two_i` | Widened linear band $j \le 2i$ for all $i \ge 2^{61}$ |
| 5 | `Erdos699.erdos699_near_central_explicit` | Explicit near-central band $(n - 2j + i)^{36} < n - i + 1$ ($i \ge 24$) |
| 6 | `Erdos699.erdos699_farey_explicit` | Explicit Farey neighborhood $(\lvert mn - kj \rvert + ki)^{18(k+1)} < n - i + 1$ around every reduced $m/k$ ($i \ge 24$) |
| 7 | `Erdos699.erdos699_of_j_pow_half_log_le` | Explicit logarithmic-exponent sub-power law $j^{\lfloor \log_2 i / 2 \rfloor} \le n^{\lfloor \log_2 i / 2 \rfloor - 3}$ ($i \ge 256$) |
| 8 | `Erdos699.erdos699_of_j_pow_le_n_pow_pred` | Uniform rational-exponent sub-power law $j^b \le n^{b-1}$ ($b \ge 2$, $i \ge 2^{6b}$) |
| 9 | `Erdos699.erdos699_real_subpower` | For every real $\varepsilon > 0$, $\exists I_0$ such that $I_0 \le i < j < n$ and $j \le n^{1-\varepsilon}$ satisfy #699 |
| 10 | `Erdos699.erdos699_linear_ratio_large_n` | For every $c \ge 1$, $\exists N_1$ such that $n \ge N_1$ and $n \le c \cdot i$ satisfy #699 (via `WeakPNT`) |
| 11 | `Erdos699.erdos699_polylog_of_psi_err` | Modular polylogarithmic-ratio bridge: $\lvert \psi(m) - m \rvert \le C m / (\log m)^{B+2}$ (a classical theorem via de la Vallée Poussin 1899) $\Rightarrow$ $i \ge n / (\log n)^B$ |
| 12 | `Erdos699.erdos699_i3_not_dvd_32` | Complete $i = 3$ closure whenever $32 \nmid n$ |
| 13 | `Erdos699.erdos699_i3_v2_eq_5_not_three_dvd` | $i = 3$ closure for $32 \mid n$, $64 \nmid n$, $3 \nmid n$ |
| 14 | `Erdos699.erdos699_i3_v2_eq_6_not_three_dvd` | $i = 3$ closure for $64 \mid n$, $128 \nmid n$, $3 \nmid n$ |
| 15 | `Erdos699.erdos699_i3_ninety_six_dvd_strict_three_buckets` | $i = 3$ reduction on $96 \mid n$ to strict 3-bucket odd factorization $2xyz = n - 2$ and exact $(A, B, C)$ Diophantine identity |

## Attribution

- The `WienerPnt` section (`WienerPnt.eventually_psi_abs_sub_le`, used solely by `Erdos699.erdos699_linear_ratio_large_n`) is adapted from [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) at commit `471f10c8` (Apache-2.0 License).
- All 14 remaining theorems, the odd-AP central-boundary proof, the Hanson primorial $j \le 2i$ closure, and the short-interval linear-ratio bridge are original Lean 4 proofs developed with [`proof_harness`](https://github.com/dionyziuz/proof_harness).

## Repository Layout

- `Challenge.lean` — Pure-Mathlib theorem statements (zero custom definitions)
- `Solution.lean` — Minimal self-contained transitive closure (`-DwarningAsError=true`, `0 sorry`)
- `comparator.json` — Palomar comparator configuration (`15` theorems, `0` definitions)
- `formalization.yaml` — Palomar Registry v0.4 metadata
- `paper/` — Complete `amsart` manuscript (`main.tex`, `references.bib`, `main.bbl`, `main.pdf`, `anc/Erdos699Core.lean`, `erdos699_arxiv.tar.gz`)

## License

MIT License (see `LICENSE`), with Apache-2.0 attribution for the `WienerPnt` helper adapted from `PrimeNumberTheoremAnd`.
