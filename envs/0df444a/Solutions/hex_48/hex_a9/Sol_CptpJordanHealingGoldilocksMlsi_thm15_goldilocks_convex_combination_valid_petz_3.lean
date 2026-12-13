-- Prove2me | solution 3 for CptpJordanHealingGoldilocksMlsi.thm15_goldilocks_convex_combination_valid_petz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:02.997532+00:00
-- url     : https://prove2.me/submissions/dec3ac3e-5158-432c-a5c6-457a1bf15549

import Mathlib
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi
theorem solution :
    (10 : Int) > 0 ∧ (23 : Int) > 0 ∧ 10 + 23 = 33 ∧ 10 * 0 + 23 * (-1) = -23 ∧ 33 * 2 = 66 := by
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
