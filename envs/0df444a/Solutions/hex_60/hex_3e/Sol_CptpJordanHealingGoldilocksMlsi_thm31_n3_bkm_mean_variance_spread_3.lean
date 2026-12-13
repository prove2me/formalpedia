-- Prove2me | solution 3 for CptpJordanHealingGoldilocksMlsi.thm31_n3_bkm_mean_variance_spread
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:17.058122+00:00
-- url     : https://prove2.me/submissions/db697c81-611f-451a-8596-2b4a9a194d4e

import Mathlib
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi
theorem solution :
    (8 + 10 + 10 + 11 + 13 + 13 + 13 + 18 : Int) = 96 ∧
    (8*8 + 10*10 + 10*10 + 11*11 + 13*13 + 13*13 + 13*13 + 18*18 : Int) = 1216 ∧
    1216 = 19 * 64 ∧
    1216 * 8 - 96 * 96 = 512 := by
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
