-- Prove2me | solution 3 for WignerMomentMagic.T17_blind_spot_d5_separation_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.481821+00:00
-- url     : https://prove2.me/submissions/b2fb89a4-309a-47b7-b983-e16af56c79b6

import Mathlib
import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic
theorem solution :
    sumRaw bs_d5 = 40 ∧
    sumNeg bs_d5 = 4 ∧
    sumPow 1 bs_d5 * sumPow 3 bs_d5 > sumPow 2 bs_d5 * sumPow 2 bs_d5 ∧
    sumPow 2 bs_d5 * sumPow 2 bs_d5 * sumPow 2 bs_d5 <
      sumPow 1 bs_d5 * sumPow 1 bs_d5 * sumPow 4 bs_d5 ∧
    sumXPolySq [-16, 10, -1] bs_d5 < 0 := by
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
