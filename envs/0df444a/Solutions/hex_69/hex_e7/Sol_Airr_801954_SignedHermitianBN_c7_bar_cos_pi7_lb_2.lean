-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.c7_bar_cos_pi7_lb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:51.217118+00:00
-- url     : https://prove2.me/submissions/1135abfd-8a0e-4801-891d-2c27dc7820c6

import Mathlib
theorem solution :
    8 * (9009 : Int) ^ 3 - 4 * 9009 ^ 2 * 10000 - 4 * 9009 * 10000 ^ 2 + 10000 ^ 3 < 0 := by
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
