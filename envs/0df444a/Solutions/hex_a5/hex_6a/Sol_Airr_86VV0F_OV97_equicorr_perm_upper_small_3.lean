-- Prove2me | solution 3 for Airr_86VV0F.OV97.equicorr_perm_upper_small
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:58.183866+00:00
-- url     : https://prove2.me/submissions/a3aa256a-0bcd-40eb-9ca6-e7e300457772

import Mathlib
import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt
theorem solution :
    (8 * 2 * scaledI 3 1 < (4 * 3 - 1) * 3 ^ 1) ∧
    (8 * 3 * scaledI 4 2 = (4 * 4 - 1) * 4 ^ 2) ∧
    (8 * 4 * scaledI 5 3 < (4 * 5 - 1) * 5 ^ 3) ∧
    (8 * 5 * scaledI 6 4 < (4 * 6 - 1) * 6 ^ 4) ∧
    (8 * 6 * scaledI 7 5 < (4 * 7 - 1) * 7 ^ 5) ∧
    (8 * 7 * scaledI 8 6 < (4 * 8 - 1) * 8 ^ 6) ∧
    (8 * 8 * scaledI 9 7 < (4 * 9 - 1) * 9 ^ 7) ∧
    (8 * 9 * scaledI 10 8 < (4 * 10 - 1) * 10 ^ 8) := by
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
