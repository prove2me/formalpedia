-- Prove2me | solution 1 for LefebvreLemmas.ineq_sum_inv_sqrt_ge
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:03.447804+00:00
-- url     : https://prove2.me/submissions/7bc4a006-0dc0-4361-ba02-86d0cc8479f1

import Mathlib
set_option autoImplicit false
theorem solution (n : ℕ) :
    2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hs := Real.sq_sqrt hp.le
    have ht := Real.sqrt_pos.2 hp
    have hu := Real.sq_sqrt (show 0 ≤ (n : ℝ)+1+1 by positivity)
    have h : 2 * (Real.sqrt ((n : ℝ)+1+1) - Real.sqrt ((n : ℝ)+1)) ≤ 1 / Real.sqrt ((n : ℝ)+1) := by
      apply (le_div_iff₀ ht).2
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ)+1+1) - Real.sqrt ((n : ℝ)+1))]
    linarith
