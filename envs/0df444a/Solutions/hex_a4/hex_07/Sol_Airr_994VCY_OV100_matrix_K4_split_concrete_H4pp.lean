-- Prove2me | solution 1 for Airr_994VCY.OV100.matrix_K4_split_concrete_H4pp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:25:36.553685+00:00
-- url     : https://prove2.me/submissions/4960e4dc-6595-4260-855f-1728e31274fa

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
  decide
