-- Prove2me | solution 2 for Airr_994VCY.OV100.matrix_K4_split_concrete_H4pp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:13.378213+00:00
-- url     : https://prove2.me/submissions/41d10d29-3e44-4202-86fa-9cfc35094bed

import Mathlib
import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt
theorem solution :
    let d22 := immanant4 Y4_mat chi22
    let phi2 := immanant4 Y4_mat chi211
    let dt := immanant4 Y4_mat chi1111
    let K4 := GInt.add (GInt.sub d22 phi2) dt
    let pairSum := GInt.add
      (GInt.add (GInt.mul (det2G Y4_mat 0 1) (det2G Y4_mat 2 3))
                (GInt.mul (det2G Y4_mat 0 2) (det2G Y4_mat 1 3)))
      (GInt.mul (det2G Y4_mat 0 3) (det2G Y4_mat 1 2))
    K4 = GInt.sub (GInt.scale 2 pairSum) (GInt.scale 2 phi2) ∧ K4.im = 0 ∧ dt.re > 0 := by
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
