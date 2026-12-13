-- Prove2me | solution 2 for MitoTwoBandCubicHopfieldCert.lp_polaron_protection_vs_mp0_washout
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:30.332486+00:00
-- url     : https://prove2.me/submissions/610c3d09-f53d-4814-a7ba-d4701ca20ba2

import Mathlib
import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert
theorem solution :
    (3 * 3) * 576 = 1 * (72 * 72) /\
    1 * 500 < 576 /\
    (12 * 12) * 49 = 16 * (21 * 21) /\
    16 * 100 > 32 * 49 /\
    16 * 576 > 188 * 49 /\
    (3 * 3) * 49 = 1 * (21 * 21) /\
    1 * 1000 < 21 * 49 := by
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
