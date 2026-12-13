-- Prove2me | solution 3 for WignerMomentMagic.T16_blind_spot_d3_separation_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.519616+00:00
-- url     : https://prove2.me/submissions/dc56fce2-e11e-4ccd-a8ab-71b8ffd2315d

import Mathlib
import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic
theorem solution :
    sumRaw bs_d3 = 24 ∧
    sumNeg bs_d3 = 2 ∧
    sumPow 1 bs_d3 * sumPow 3 bs_d3 > sumPow 2 bs_d3 * sumPow 2 bs_d3 ∧
    sumPow 2 bs_d3 * sumPow 2 bs_d3 * sumPow 2 bs_d3 <
      sumPow 1 bs_d3 * sumPow 1 bs_d3 * sumPow 4 bs_d3 ∧
    sumXPolySq [-16, 10, -1] bs_d3 < 0 := by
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
