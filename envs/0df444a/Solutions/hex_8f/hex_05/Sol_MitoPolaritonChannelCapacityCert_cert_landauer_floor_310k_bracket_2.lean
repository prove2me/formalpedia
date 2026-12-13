-- Prove2me | solution 2 for MitoPolaritonChannelCapacityCert.cert_landauer_floor_310k_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:58.396497+00:00
-- url     : https://prove2.me/submissions/609821d8-dbb9-4f45-b4a2-85db43b6e9aa

import Mathlib
theorem solution :
    2966 * 10000000 * 1000 < 42800119 * 693147 /\
    42800119 * 693148 < 2967 * 10000000 * 1000 := by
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
