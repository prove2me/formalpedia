-- Prove2me | solution 1 for StableMatchingBounds.integral_geometric_weight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:36:01.5759+00:00
-- url     : https://prove2.me/submissions/ceb756b7-8d9d-415d-9b99-022db53f06cd

import Mathlib
open MeasureTheory

theorem solution (k : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ k) =
      2 / ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun x : ℝ => x ^ 2 * (1 - x) ^ k) 1
  simp only [sub_self, sub_zero] at h
  rw [← h]
  simp only [sub_sub_cancel]
  have : ∀ u : ℝ, (1 - u) ^ 2 * u ^ k = u ^ k - 2 * u ^ (k+1) + u ^ (k+2) := by
    intro u; ring
  simp only [this]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · simp only [integral_pow]
    push_cast
    field_simp
    ring
  all_goals first
    | exact (continuous_pow _).intervalIntegrable _ _
    | exact ((continuous_const.mul (continuous_pow _))).intervalIntegrable _ _
    | exact (((continuous_pow _).sub (continuous_const.mul (continuous_pow _)))).intervalIntegrable _ _
