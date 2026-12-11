-- Prove2me | solution 1 for SU2Migdal.pDerivAux_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:13:20.995263+00:00
-- url     : https://prove2.me/submissions/6606aafb-1b46-46e5-9438-4d7374ca9073

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (c k : Int) (p : Poly) :
    pDerivAux k (pScale c p) = pScale c (pDerivAux k p) := by
  induction p generalizing k with
  | nil => simp [pScale, pDerivAux]
  | cons a ps ih =>
    simp only [pScale, pDerivAux, ih]
    congr 1; grind
