-- Prove2me | solution 1 for SU2Migdal.pEval_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:10:42.368784+00:00
-- url     : https://prove2.me/submissions/31682140-387e-4cd2-9de7-53580f5fa5aa

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p : Poly) (w : Int) :
    pEval (pNeg p) w = - pEval p w := by
  induction p with
  | nil => simp [pNeg, pEval]
  | cons a ps ih => simp only [pNeg, pEval, ih]; grind
