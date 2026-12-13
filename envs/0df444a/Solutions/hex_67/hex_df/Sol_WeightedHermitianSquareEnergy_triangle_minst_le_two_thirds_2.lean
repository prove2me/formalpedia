-- Prove2me | solution 2 for WeightedHermitianSquareEnergy.triangle_minst_le_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:52.078869+00:00
-- url     : https://prove2.me/submissions/ddbac1ee-cdaa-4a01-9f38-bce539347e08

import Mathlib
theorem solution (x1 x2 x3 : Int) (h1 : x1 <= x3) (h2 : x2 <= x3) :
    3 * (x1 + x2) <= 2 * (x1 + x2 + x3) := by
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
