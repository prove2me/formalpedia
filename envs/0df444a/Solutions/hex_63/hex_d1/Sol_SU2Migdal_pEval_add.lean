-- Prove2me | solution 1 for SU2Migdal.pEval_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:10:25.410658+00:00
-- url     : https://prove2.me/submissions/a6f169d1-ee19-46c1-a254-42889f3e3f63

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p q : Poly) (w : Int) :
    pEval (pAdd p q) w = pEval p w + pEval q w := by
  induction p generalizing q with
  | nil => simp [pAdd, pEval]
  | cons a ps ih =>
    cases q with
    | nil => simp [pAdd, pEval]
    | cons b qs => simp only [pAdd, pEval, ih]; grind
