-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sqrt_sum_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:32:51.306023+00:00
-- url     : https://prove2.me/submissions/f862be89-9b78-4e1b-9280-9548a713ef66

import Mathlib
set_option autoImplicit false
theorem solution (L : ℕ) (x : Fin L → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, Real.sqrt (x i) ≤ Real.sqrt (L * ∑ i, x i) := by
  have hs : 0 ≤ ∑ i, Real.sqrt (x i) := Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => Real.sqrt (x i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have hsq : ∀ i, Real.sqrt (x i) ^ 2 = x i := fun i => Real.sq_sqrt (hx i)
  simp only [hsq] at h
  exact h
