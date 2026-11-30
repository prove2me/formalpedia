-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_negative_scale_ratio_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T15:24:22.731599+00:00
-- url     : https://prove2.me/submissions/fecb042f-1481-44b7-896d-1e0a9c21fa42

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (lambda t0 t1 : ℝ) (h : ℤ) (hlambda : 0 ≤ lambda)
    (ht0 : 0 < t0) (ht1 : 0 < t1)
    (h0 : lambda / t0 ≤ (2 : ℝ) ^ h)
    (h1 : lambda / t1 ≤ (2 : ℝ) ^ h) :
    lambda * (t0⁻¹ + t1⁻¹) ≤ (2 : ℝ) ^ (h + 1) := by
  rw [div_eq_mul_inv] at h0 h1
  calc
    lambda * (t0⁻¹ + t1⁻¹) = lambda * t0⁻¹ + lambda * t1⁻¹ := mul_add _ _ _
    _ ≤ (2 : ℝ) ^ h + (2 : ℝ) ^ h := add_le_add h0 h1
    _ = (2 : ℝ) ^ (h + 1) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
