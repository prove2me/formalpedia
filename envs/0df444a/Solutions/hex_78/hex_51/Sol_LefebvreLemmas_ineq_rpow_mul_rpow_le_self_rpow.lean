-- Prove2me | solution 1 for LefebvreLemmas.ineq_rpow_mul_rpow_le_self_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:44:17.975916+00:00
-- url     : https://prove2.me/submissions/255abfdf-2f35-497b-9808-a84c608c132f

import Mathlib
set_option autoImplicit false
theorem solution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a ^ b * b ^ a ≤ a ^ a * b ^ b := by
  simp only [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add, Real.exp_le_exp]
  rcases le_total a b with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log ha h))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hb h))]
