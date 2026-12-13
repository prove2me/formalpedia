-- Prove2me | solution 2 for GoodSlopesFiniteRingsCore.cert_F2_xy_nonchain_shift_clique2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.998984+00:00
-- url     : https://prove2.me/submissions/d5b3e6e0-3811-4c31-93d6-ee94dc85875b

import Mathlib
import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore
theorem solution :
    let gs := goodSlopeList 8 f2Eps3Add f2XYMul f2Eps3Shift
    gs.length == 4 &&
    (gs.filter (fun m => m / 4 == 0)).length == 2 &&
    (gs.filter (fun m => m / 4 == 1)).length == 2 &&
    verifyUnitClique gs [0, 5] f2Bit3UnitDiff 2 &&
    verifyUnitClique gs [2, 6] f2Bit3UnitDiff 2 = true := by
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
