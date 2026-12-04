-- Prove2me | solution 1 for LefebvreLemmas.ineq_sum_inv_sq_le_two_sub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:39.138399+00:00
-- url     : https://prove2.me/submissions/3714ed0e-5500-45c3-bffe-2c29ec6a1950

import Mathlib
set_option autoImplicit false
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h : 1 / ((n : ℝ) + 1)^2 ≤ 1 / n - 1 / (n + 1 : ℝ) := by
      field_simp <;> nlinarith
    linarith
