-- Prove2me | solution 2 for YM201.thm2_su4_su5_su6_casimirs_and_2block_weights
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:50.872616+00:00
-- url     : https://prove2.me/submissions/b8bfe60f-ee76-4ebf-8994-628070844328

import Mathlib
theorem solution :
    (4 * 4 - 1 = 15) /\
    (5 * 5 - 1 = 24) /\
    (6 * 6 - 1 = 35) /\
    (4 * 5 * 5 + 2 = 102) /\
    (5 * 24 = 120) /\
    (102 * 20 = 17 * 120) /\
    (4 * 6 * 6 + 2 = 146) /\
    (6 * 35 = 210) /\
    (146 * 105 = 73 * 210) /\
    (2 * 3 < 7) := by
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
