module

public import Mathlib

public section

/-!
# Erdős Problem #699 — Partial Results Challenge Specification

Erdős Problem #699 (Erdős and Szekeres 1978; Guy, *Unsolved Problems in Number Theory*, B31)
asks whether for every `1 ≤ i < j ≤ n / 2` there exists a prime `p ≥ i` dividing
`Nat.gcd (n.choose i) (n.choose j)`.

This file states 15 partial results and structural reductions toward Erdős Problem #699,
all expressed directly in standard Mathlib primitives (`Nat.choose`, `Nat.gcd`, `Nat.Prime`,
`Nat.log`, `ArithmeticFunction.vonMangoldt`, `Real.log`) with zero custom definitions:

1. Elementary & boundary closures (`erdos699_i_le_two`, `erdos699_j_sq_lt_n`,
   `erdos699_boundary_complete` for `2j ≤ n ≤ 2j + 1`, `erdos699_j_le_two_i`).
2. Explicit near-central and Farey neighborhood closures (`erdos699_near_central_explicit`,
   `erdos699_farey_explicit`).
3. Sub-power `j ≤ n^(1 - ε)` closures (`erdos699_of_j_pow_half_log_le`,
   `erdos699_of_j_pow_le_n_pow_pred`, `erdos699_real_subpower`).
4. Analytic PNT regimes (`erdos699_linear_ratio_large_n` for `n ≤ c * i`, and conditional
   polylogarithmic ratio bridge `erdos699_polylog_of_psi_err` for `i ≥ n / (log n)^B`).
5. Deep `i = 3` structural eliminations (`erdos699_i3_not_dvd_32`,
   `erdos699_i3_v2_eq_5_not_three_dvd`, `erdos699_i3_v2_eq_6_not_three_dvd`, and
   `erdos699_i3_ninety_six_dvd_strict_three_buckets`).

Prior-work calibration: `erdos699_i_le_two` is folklore; `erdos699_j_sq_lt_n` is classically
implied by EEES (1978) and independently formalized in `PALOMAR-2026-10-27-000020`; the `n = 2j`
and `j ≤ 3i/2` subcases were previously recorded by Price on Bloom's `erdosproblems.com/699`; and
the analytic PNT regimes are Lean 4 formalizations of classically implied short-interval regimes.
Relative to EEES (1978), Bloom's `erdosproblems.com/699` (including Price's `n = 2j` and
`j ≤ 3i/2` subcases), and `PALOMAR-2026-10-27-000020`, the remaining formalized regimes
(`n = 2j + 1`, `3i/2 < j ≤ 2i` for `i ≥ 2^61`, explicit near-central/Farey neighborhoods for
reduced centers `m/k ∈ (0, 1/2]`, `j ≤ n^(1 - ε)`, and the `i = 3` reductions) extend those
specific references; priority across the wider literature is unknown.
-/

namespace Erdos699

theorem erdos699_i_le_two (n i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hij : i < j) (hjn : j < n) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_j_sq_lt_n (n i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hsq : j ^ 2 < n) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_boundary_complete (n i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hn_lo : 2 * j ≤ n) (hn_hi : n ≤ 2 * j + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_j_le_two_i (n i j : ℕ)
    (h61 : 2 ^ 61 ≤ i) (hij : i < j) (hj2 : j ≤ 2 * i) (hjn : j ≤ n / 2) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_near_central_explicit (n i j : ℕ)
    (hi : 24 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hbd : (n - 2 * j + i) ^ 36 < n - i + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_farey_explicit (n i j m k : ℕ)
    (hi : 24 ≤ i) (hij : i < j) (hn : 2 * j + 2 ≤ n)
    (hk : 2 ≤ k) (hmk : m < k) (hcop : Nat.Coprime m k)
    (hbd : (((m : ℤ) * (n : ℤ) - (k : ℤ) * (j : ℤ)).natAbs + k * i) ^ (18 * (k + 1)) < n - i + 1) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_of_j_pow_half_log_le (n i j : ℕ) (hi : 256 ≤ i) (hij : i < j)
    (hjn : j < n) (hbd : j ^ (Nat.log 2 i / 2) ≤ n ^ (Nat.log 2 i / 2 - 3)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_of_j_pow_le_n_pow_pred (n i j b : ℕ) (hb : 2 ≤ b)
    (hi : 2 ^ (6 * b) ≤ i) (hij : i < j) (hjn : j < n) (hbd : j ^ b ≤ n ^ (b - 1)) :
    ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_real_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ I0 : ℕ, ∀ n i j : ℕ, I0 ≤ i → i < j → j < n → (j : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      ∃ p, Nat.Prime p ∧ i ≤ p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_linear_ratio_large_n (c : ℕ) (hc : 1 ≤ c) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → 1 ≤ i → i < j → 2 * j ≤ n → n ≤ c * i →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_polylog_of_psi_err (B : ℕ) (C : ℝ)
    (hpsi : ∀ᶠ m : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        C * (m : ℝ) / (Real.log (m : ℝ)) ^ (B + 2)) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → i < j → 2 * j ≤ n →
      (n : ℝ) / (Real.log (n : ℝ)) ^ B ≤ (i : ℝ) →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  sorry

theorem erdos699_i3_not_dvd_32 {n j : ℕ} (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (h32 : ¬ 32 ∣ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  sorry

theorem erdos699_i3_v2_eq_5_not_three_dvd {n j : ℕ}
    (h32 : 32 ∣ n) (h64 : ¬ 64 ∣ n) (h3 : ¬ 3 ∣ n)
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  sorry

theorem erdos699_i3_v2_eq_6_not_three_dvd {n j : ℕ}
    (h64 : 64 ∣ n) (h128 : ¬ 128 ∣ n) (h3 : ¬ 3 ∣ n)
    (hj : 3 < j) (hn : 2 * j + 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ (n.choose 3).gcd (n.choose j) := by
  sorry

theorem erdos699_i3_ninety_six_dvd_strict_three_buckets {n j : ℕ}
    (h32 : 32 ∣ n) (h3n : 3 ∣ n) (hj : 3 < j) (hn : 2 * j + 2 ≤ n)
    (hno : ∀ p, Nat.Prime p → 3 ≤ p → ¬ p ∣ (n.choose 3).gcd (n.choose j)) :
    ∃ x y z A B C,
      5 ≤ x ∧ 5 ≤ y ∧ 5 ≤ z ∧ Odd x ∧ Odd y ∧ Odd z ∧
      2 * x * y * z = n - 2 ∧
      x ∣ j ∧ y ∣ j - 1 ∧ z ∣ j - 2 ∧
      A * x ^ 2 * (n - 1) = j * (n - 2 + j) ∧
      B * y ^ 2 * (n - 1) = (j - 1) * (n - 1 - j) ∧
      C * z ^ 2 * (n - 1) = (2 * n - 2 - j) * (n - j) ∧
      (A * x ^ 2) * (C * z ^ 2) + 1 =
        (A * x ^ 2) * (B * y ^ 2) + (B * y ^ 2) * (C * z ^ 2) +
        3 * (B * y ^ 2) ^ 2 + 2 * (n - 1) := by
  sorry

end Erdos699
