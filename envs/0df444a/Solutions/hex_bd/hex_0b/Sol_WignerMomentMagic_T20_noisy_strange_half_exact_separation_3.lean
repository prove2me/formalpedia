-- Prove2me | solution 3 for WignerMomentMagic.T20_noisy_strange_half_exact_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:40.743805+00:00
-- url     : https://prove2.me/submissions/a4ce76c2-6d40-45d6-a32c-b9de75ae1ef0

import Mathlib
import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic
theorem solution :
    sumRaw rho1_half = 36 ∧
    sumNeg rho1_half = 4 ∧
    sumPow 2 rho1_half * sumPow 2 rho1_half > sumPow 1 rho1_half * sumPow 3 rho1_half ∧
    sumPow 4 rho1_half * sumPow 4 rho1_half < sumPow 2 rho1_half * sumPow 6 rho1_half := by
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
