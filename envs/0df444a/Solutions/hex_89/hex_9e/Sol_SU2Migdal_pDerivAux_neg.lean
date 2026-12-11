-- Prove2me | solution 1 for SU2Migdal.pDerivAux_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:12:30.403507+00:00
-- url     : https://prove2.me/submissions/c5b4a34f-c433-4a39-8041-850d06c0accb

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (k : Int) (p : Poly) :
    pDerivAux k (pNeg p) = pNeg (pDerivAux k p) := by
  induction p generalizing k with
  | nil => simp [pNeg, pDerivAux]
  | cons a ps ih => simp [pNeg, pDerivAux, Int.mul_neg, ih]
