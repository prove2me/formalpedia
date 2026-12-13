-- Prove2me | solution 3 for BkmEntropicCurvature.thm06_T1_eq_T2_condition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:49.934915+00:00
-- url     : https://prove2.me/submissions/f765fd70-b40f-4e2e-9883-32c2af5040f4

import Mathlib
theorem solution (gd gu gp : Int) :
    (2 * (gd + gu) + 8 * gp = 4 * (gd + gu)) ↔ (4 * gp = gd + gu) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
