-- Prove2me | solution 2 for MitoPolaritonChannelCapacityCert.cert_c09_1kbps_het_horizon_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.141644+00:00
-- url     : https://prove2.me/submissions/b4f68f01-2a6b-4591-bcee-5eee047bb48e

import Mathlib
theorem solution :
    3066 * 32610 < 100000 * 1000 /\
    100000 * 1000 < 3067 * 32609 /\
    2048 < 3066 /\
    3067 < 4096 /\
    762 * 10000 < 11 * 693147 /\
    12 * 693148 < 832 * 10000 := by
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
