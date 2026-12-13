-- Prove2me | solution 3 for Airr_801954.SignedHermitianBN.cubic_root_ub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:06.320483+00:00
-- url     : https://prove2.me/submissions/d2676a37-740d-42df-80ab-bbe8940fe928

import Mathlib
theorem solution :
    0 < 100 * (524480 : Int) ^ 3 - 36 * 524480 ^ 2 * 1000000 -
      524480 * 1000000 ^ 2 - 4 * 1000000 ^ 3 := by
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
