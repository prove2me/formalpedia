-- Prove2me | solution 1 for SU2Migdal.pDeriv_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:13:04.21418+00:00
-- url     : https://prove2.me/submissions/71b855f6-1b0d-4c00-8220-dd6a5724765c

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_81.hex_36.Thm_SU2Migdal_pDeriv_add
import Theorems.hex_1a.hex_09.Thm_SU2Migdal_pDeriv_neg

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p q : Poly) :
    pDeriv (pSub p q) = pSub (pDeriv p) (pDeriv q) := by
  simp [pSub, pDeriv_add, pDeriv_neg]
