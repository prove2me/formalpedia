-- Prove2me | solution 1 for SU2Migdal.pDerivAux_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:13:54.861616+00:00
-- url     : https://prove2.me/submissions/6665d691-9d0a-40b2-8abf-3c4af625bc25

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (k : Int) (p : Poly) :
    pDerivAux (k + 1) p = pAdd p (pDerivAux k p) := by
  induction p generalizing k with
  | nil => simp [pDerivAux, pAdd]
  | cons a ps ih =>
    simp only [pDerivAux, pAdd, ih]
    congr 1; grind
