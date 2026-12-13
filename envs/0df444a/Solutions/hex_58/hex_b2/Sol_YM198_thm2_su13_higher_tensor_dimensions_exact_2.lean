-- Prove2me | solution 2 for YM198.thm2_su13_higher_tensor_dimensions_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.775953+00:00
-- url     : https://prove2.me/submissions/26049276-fbbf-4e58-b708-681e3e49808d

import Mathlib
theorem solution :
    (13 * 13 * 14 * 12 / 12 = 2366) ∧
    (13 * 15 * 14 * 12 / 8 = 4095) ∧
    (91 * 91 - 169 = 8112) ∧
    (286 * 78 - 78 * 13 = 21294) ∧
    (1287 * 13 - 715 = 16016) ∧
    (1287 * 13 - 1716 = 15015) ∧
    (715 * 78 - 286 * 13 = 52052) ∧
    (286 * 286 - 78 * 78 = 75712) ∧
    (1716 * 13 - 1287 = 21021) ∧
    (1716 * 13 - 1716 = 20592) := by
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
