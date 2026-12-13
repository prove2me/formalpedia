-- Prove2me | solution 2 for YM200.thm1_d4_star_six_pattern_partition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.149888+00:00
-- url     : https://prove2.me/submissions/1919fdad-3c0b-41d7-94e4-c34c1e527374

import Mathlib
theorem solution :
    (160 + 384 + 48 + 24 + 16 + 32 = 664) /\
    (16 + 32 = 48) /\
    (48 + 24 = 72) /\
    (160 + 32 = 192) /\
    (384 + 24 + 32 = 440) /\
    (48 + 24 + 384 + 16 + 32 = 504) /\
    (32 * 3 = 12 * 8) /\
    (18 * 4 = 12 * 6) /\
    (48 * 4 = 12 * 16) /\
    (144 * 4 = 12 * 48) := by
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
