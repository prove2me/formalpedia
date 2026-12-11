-- Prove2me | solution 1 for SU2Migdal.chebU_deriv2_succ2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:15:18.946994+00:00
-- url     : https://prove2.me/submissions/04efa792-277e-415c-9114-edddb448b2cc

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_25.hex_e5.Thm_SU2Migdal_pDeriv_scale
import Theorems.hex_48.hex_2c.Thm_SU2Migdal_pDeriv_sub
import Theorems.hex_58.hex_11.Thm_SU2Migdal_pEval_deriv2_mulX
import Theorems.hex_1c.hex_01.Thm_SU2Migdal_pEval_scale
import Theorems.hex_e3.hex_6e.Thm_SU2Migdal_pEval_sub

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (n : Nat) (w : Int) :
    pEval (pDeriv (pDeriv (chebU (n + 2)))) w =
      4 * pEval (pDeriv (chebU (n + 1))) w
      + 2 * w * pEval (pDeriv (pDeriv (chebU (n + 1)))) w
      - pEval (pDeriv (pDeriv (chebU n))) w := by
  simp only [chebU, pDeriv_sub, pDeriv_scale, pEval_sub, pEval_scale, pEval_deriv2_mulX]
  grind
