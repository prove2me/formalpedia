-- Prove2me | solution 1 for LefebvreLemmas.ineq_sum_inv_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:59.698604+00:00
-- url     : https://prove2.me/submissions/f7d3cb6e-dd66-4d81-8ef6-1817cbd65ea4

import Mathlib
set_option autoImplicit false
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k ≤ 2 * Real.sqrt n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hs := Real.sq_sqrt hp.le
    have ht := Real.sqrt_pos.2 hp
    have hu := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    have hv : Real.sqrt n ≤ Real.sqrt ((n : ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have h : 1 / Real.sqrt ((n : ℝ)+1) ≤ 2 * (Real.sqrt ((n : ℝ)+1) - Real.sqrt n) := by
      apply (div_le_iff₀ ht).2
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ)+1) - Real.sqrt n)]
    linarith
