-- Prove2me | solution 1 for PrimeGap186.kloosterman2_correlation_exception_count
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:09:59.54999+00:00
-- url     : https://prove2.me/submissions/4777d374-213f-4aa4-a320-9183ef0ce3e6

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_b4.hex_28.Thm_PrimeGap186_kloosterman2_correlation_mean_square
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime]
    (B : ZMod p) (hB : B ≠ 0) (bad : Finset (ZMod p))
    (hbad : ∀ A ∈ bad, 8 * (p : ℝ) * Real.sqrt (p : ℝ) <
      ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖) :
    64 * bad.card < p - 1 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  rcases bad.eq_empty_or_nonempty with h | h
  · subst bad
    simp only [Finset.card_empty]
    omega
  let C (A : ZMod p) := ∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0
  have hsum : (p : ℝ)^3 * (64 * bad.card) < (p : ℝ)^3 * (p - 1 : ℝ) := by
    calc
      _ = ∑ _A ∈ bad, (8 * (p : ℝ) * Real.sqrt p)^2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt hp0.le]
        ring
      _ < ∑ A ∈ bad, ‖C A‖^2 := by
        apply Finset.sum_lt_sum_of_nonempty h
        intro A hA
        exact pow_lt_pow_left₀ (hbad A hA) (by positivity) (by decide)
      _ ≤ ∑ A : ZMod p, ‖C A‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := kloosterman2_correlation_mean_square p B hB
  have hr := lt_of_mul_lt_mul_left hsum (by positivity : 0 ≤ (p : ℝ)^3)
  have hc : ((64 * bad.card : ℕ) : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    exact hr
  exact_mod_cast hc
