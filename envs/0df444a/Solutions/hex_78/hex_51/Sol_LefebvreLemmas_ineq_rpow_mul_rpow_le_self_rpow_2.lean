-- Prove2me | solution 2 for LefebvreLemmas.ineq_rpow_mul_rpow_le_self_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:48:34.659483+00:00
-- url     : https://prove2.me/submissions/9e8cc037-3da2-4ec6-8ec4-07a7cb1f2f94

import Mathlib

set_option autoImplicit false

theorem solution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a ^ b * b ^ a ≤ a ^ a * b ^ b := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have : 0 ≤ (a - b) * (Real.log a - Real.log b) := by
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Real.log_le_log ha h])
    · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log hb h])
  nlinarith
