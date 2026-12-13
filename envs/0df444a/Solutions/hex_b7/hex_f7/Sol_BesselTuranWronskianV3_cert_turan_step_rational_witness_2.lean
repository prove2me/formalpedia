-- Prove2me | solution 2 for BesselTuranWronskianV3.cert_turan_step_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.40967+00:00
-- url     : https://prove2.me/submissions/df10e1b1-715e-4c9c-b576-94523daf4033

import Mathlib
import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3
theorem solution :
    -- mN=1, mD=1, uN=1, uD=3, xN=2, xD=1:
    let Sminus3c : Int := (1 * 1 + 3 * 3) * 2 - 3 * 1 * 3 * 1   -- 20 - 9 = 11
    let Pminus3c : Int := (3 * 3 - 1 * 1) * 2 * 1 - 3 * 1 * 3 * 1  -- 16 - 9 = 7
    Sminus3c = 11 ∧ Pminus3c = 7 ∧ (11 * 7 + 3 * (1 * 3 * 1) * (1 * 3 * 1) = 104) := by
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
