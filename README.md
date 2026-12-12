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
| 1 | `Erdos699.erdos699_i_le_two` | Elementary folklore closure for $1 \le i \le 2$ ($i < j < n$) |
| 2 | `Erdos699.erdos699_j_sq_lt_n` | Global large-$n$ closure $j^2 < n$ (no threshold on $i$; classically implied by EEES 1978 and independently formalized in `PALOMAR-2026-10-27-000020`) |
| 3 | `Erdos699.erdos699_boundary_complete` | Central boundary $2j \le n \le 2j + 1$ for all $1 \le i < j$ (extends Price's $n = 2j$ subcase on Bloom #699 to $n = 2j + 1$; wider literature priority unknown) |
| 4 | `Erdos699.erdos699_j_le_two_i` | Widened linear band $j \le 2i$ for $i \ge 2^{61}$, $j \le n/2$ (extends Price's $j \le \frac{3}{2}i$ subcase on Bloom #699 to $\frac{3}{2}i < j \le 2i$; wider literature priority unknown) |
| 5 | `Erdos699.erdos699_near_central_explicit` | Explicit near-central band $(n - 2j + i)^{36} < n - i + 1$ ($i \ge 24$, $i < j$, $2j + 2 \le n$) |
| 6 | `Erdos699.erdos699_farey_explicit` | Explicit Farey neighborhood $(\lvert mn - kj \rvert + ki)^{18(k+1)} < n - i + 1$ around every reduced $m/k \in (0, 1/2]$ (Lean quantifier $2 \le k$, $m < k$, $\gcd(m,k) = 1$, where $2j + 2 \le n$ renders $m/k > 1/2$ vacuous; $i \ge 24$, $i < j$) |
| 7 | `Erdos699.erdos699_of_j_pow_half_log_le` | Explicit logarithmic-exponent sub-power law $j^{\lfloor \log_2 i / 2 \rfloor} \le n^{\lfloor \log_2 i / 2 \rfloor - 3}$ ($i \ge 256$) |
| 8 | `Erdos699.erdos699_of_j_pow_le_n_pow_pred` | Uniform rational-exponent sub-power law $j^b \le n^{b-1}$ ($b \ge 2$, $i \ge 2^{6b}$) |
| 9 | `Erdos699.erdos699_real_subpower` | For every real $\varepsilon > 0$, $\exists I_0$ such that $I_0 \le i < j < n$ and $j \le n^{1-\varepsilon}$ satisfy #699 |
| 10 | `Erdos699.erdos699_linear_ratio_large_n` | For every $c \ge 1$, $\exists N_1$ such that $n \ge N_1$, $1 \le i < j \le n/2$, and $n \le c \cdot i$ satisfy #699 (Lean 4 formalization of a classically implied PNT regime, via `WeakPNT`) |
| 11 | `Erdos699.erdos699_polylog_of_psi_err` | Modular polylogarithmic-ratio bridge (Lean 4 formalization of a classically implied regime): if $\lvert \psi(m) - m \rvert \le C m / (\log m)^{B+2}$ holds eventually (classically proved via de la Vallée Poussin 1899), then $\exists N_1$ such that all $n \ge N_1$ with $i < j \le n/2$ and $i \ge n / (\log n)^B$ satisfy #699 |
| 12 | `Erdos699.erdos699_i3_not_dvd_32` | $i = 3$ interior closure for $j > 3$, $2j + 2 \le n$ whenever $32 \nmid n$ (boundary $2j \le n \le 2j + 1$ covered by row 3) |
| 13 | `Erdos699.erdos699_i3_v2_eq_5_not_three_dvd` | $i = 3$ interior closure for $32 \mid n$, $64 \nmid n$, $3 \nmid n$ ($j > 3$, $2j + 2 \le n$) |
| 14 | `Erdos699.erdos699_i3_v2_eq_6_not_three_dvd` | $i = 3$ interior closure for $64 \mid n$, $128 \nmid n$, $3 \nmid n$ ($j > 3$, $2j + 2 \le n$) |
| 15 | `Erdos699.erdos699_i3_ninety_six_dvd_strict_three_buckets` | $i = 3$ reduction on $96 \mid n$ ($j > 3$, $2j + 2 \le n$) of any hypothetical counterexample to strict 3-bucket odd factorization $2xyz = n - 2$ and exact $(A, B, C)$ Diophantine identity |

## Attribution

- The quadratic regime $j^2 < n$ (`erdos699_j_sq_lt_n`) is classically implied by Ecklund–Eggleton–Erdős–Selfridge (1978) and independently formalized in Palomar Registry entry [`PALOMAR-2026-10-27-000020`](https://palomar-registry.org/entries/PALOMAR-2026-10-27-000020); the subcases $n = 2j$ and $j \le \frac{3}{2}i$ were previously recorded by Price on [Bloom's Erdős Problem #699 page](https://www.erdosproblems.com/699).
- The `WienerPnt` section (`WienerPnt.eventually_psi_abs_sub_le`, used solely by `Erdos699.erdos699_linear_ratio_large_n`) is adapted from [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) at commit `471f10c8` (Apache-2.0 License).
- Relative to EEES (1978), Bloom #699, and `PALOMAR-2026-10-27-000020`, the formalized extensions are $n = 2j + 1$, $\frac{3}{2}i < j \le 2i$ ($i \ge 2^{61}$), explicit near-central/Farey neighborhoods for reduced centers $m/k \in (0, 1/2]$, the full sub-power regime $j \le n^{1-\varepsilon}$, the modular polylogarithmic $\psi$-error bridge, and the $i = 3$ reductions; priority across the wider literature is unknown.

## Repository Layout

- `Challenge.lean` — Pure-Mathlib theorem statements (zero custom definitions, Lean 4 `module`)
- `WienerPnt.lean` — Weak Prime Number Theorem helper adapted from `PrimeNumberTheoremAnd` (Apache-2.0, Lean 4 `module`, 2,804 lines)
- `Solution.lean` — Self-contained `Erdos699` formalization importing `WienerPnt` (`-DwarningAsError=true`, `0 sorry`, Lean 4 `module`, 9,159 lines)
- `comparator.json` — Palomar comparator configuration (`15` theorems, `0` definitions)
- `formalization.yaml` — Palomar Registry v0.4 metadata
- `paper/` — Complete `amsart` manuscript (`main.tex`, `references.bib`, `main.bbl`, `main.pdf`, `anc/WienerPnt.lean`, `anc/Erdos699Core.lean`, `erdos699_arxiv.tar.gz`)

## License

MIT License (see `LICENSE`), with Apache-2.0 attribution for the `WienerPnt` helper adapted from `PrimeNumberTheoremAnd`.
