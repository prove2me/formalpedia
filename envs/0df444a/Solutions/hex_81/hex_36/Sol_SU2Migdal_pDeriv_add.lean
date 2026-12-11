-- Prove2me | solution 1 for SU2Migdal.pDeriv_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:12:13.741585+00:00
-- url     : https://prove2.me/submissions/f1c4900e-6203-4a9b-9edb-d2f472b131c1

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_14.hex_ff.Thm_SU2Migdal_pAdd_nil_right
import Theorems.hex_36.hex_ab.Thm_SU2Migdal_pDerivAux_add

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p q : Poly) :
    pDeriv (pAdd p q) = pAdd (pDeriv p) (pDeriv q) := by
  cases p with
  | nil => simp [pAdd, pDeriv]
  | cons a ps =>
    cases q with
    | nil => simp [pAdd, pDeriv, pAdd_nil_right]
    | cons b qs => simp [pAdd, pDeriv, pDerivAux_add]
