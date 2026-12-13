-- Prove2me | solution 3 for YM183.wilson_d4_su2_milestone_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.277361+00:00
-- url     : https://prove2.me/submissions/0bb41c5d-1699-47f4-b97b-a501f11d3161

import Mathlib
theorem solution :
    (9 * 31416 < 128 * 22090) ∧
    (22090 * 1177 < 26000 * 1000) ∧
    (26000 < 29501) ∧
    (29501 < 30983) ∧
    (30983 < 31470) ∧
    (31470 < 31670) ∧
    (31670 < 33490) ∧
    (31670 * 10000 > 9456 * 33490) := by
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
