-- Prove2me | solution 3 for CptpJordanHealingGoldilocksMlsi.thm28_n3_cubic_branch_above_goldilocks_at_opt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.231636+00:00
-- url     : https://prove2.me/submissions/85703785-6971-47ae-9e8b-810d22ed623e

import Mathlib
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi
theorem solution :
    fCub (-23) 66 12 11 < 0 ∧
    (3 * 576 * 12 * 12 * 66 * 66
      + 2 * (-576 * (-23) - 3048 * 66) * 12 * 11 * 66
      + (-1368 * (-23) * (-23) + 1128 * (-23) * 66 + 5122 * 66 * 66) * 11 * 11) > 0 ∧
    (6 * 576 * 12 * 66 + 2 * (-576 * (-23) - 3048 * 66) * 11) < 0 := by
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
