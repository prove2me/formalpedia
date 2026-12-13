-- Prove2me | solution 3 for Airr_86VV0F.OV97.equicorr_perm_exact_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:37.195874+00:00
-- url     : https://prove2.me/submissions/4c720ecc-73ea-4c25-af3f-80ff66ae7539

import Mathlib
import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt
theorem solution :
    (2 * scaledI 3 1 * 3 = 4 * 3 ^ 1) ∧
    (3 * scaledI 4 2 * 8 = 15 * 4 ^ 2) ∧
    (4 * scaledI 5 3 * 125 = 296 * 5 ^ 3) ∧
    (5 * scaledI 6 4 * 54 = 155 * 6 ^ 4) ∧
    (6 * scaledI 7 5 * 16807 = 56652 * 7 ^ 5) := by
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
