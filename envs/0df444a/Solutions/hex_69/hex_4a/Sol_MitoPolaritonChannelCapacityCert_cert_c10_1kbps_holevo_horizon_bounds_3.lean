-- Prove2me | solution 3 for MitoPolaritonChannelCapacityCert.cert_c10_1kbps_holevo_horizon_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.40822+00:00
-- url     : https://prove2.me/submissions/8ee2c9ce-4eda-4615-9a49-3d3126117320

import Mathlib
theorem solution :
    1000 * (71 * 662607015) < 10992 * (310 * 1380649 * 10) /\
    2790 * 11686 < 32609 * 1000 /\
    35842 * 2790 < 100000 * 1000 /\
    32768 < 35842 /\
    1039 * 10000 < 15 * 693147 := by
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
