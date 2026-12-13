-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm18_n3_landau_sextic_strict_positivity_at_critical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:39.66864+00:00
-- url     : https://prove2.me/submissions/c827af9f-d8f1-4836-9037-00a661b5efe3

import Mathlib
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi
theorem solution :
    let c : Int := -4
    let num9 : Int := -(35 * c * c * c * 1 + 5 * c * c * c * 9
      + 60 * c * c * 1 - 60 * c * c * 9
      + 270 * c * 1 - 270 * c * 9
      + 288 * 1 - 288 * 9)
    num9 = 6464 ∧ 6464 * 5 = 40 * 808 := by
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
