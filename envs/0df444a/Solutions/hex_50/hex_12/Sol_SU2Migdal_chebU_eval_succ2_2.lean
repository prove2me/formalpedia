-- Prove2me | solution 2 for SU2Migdal.chebU_eval_succ2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:14:45.227189+00:00
-- url     : https://prove2.me/submissions/c63dde23-6b0a-43ea-9664-a15f84b9ddfa

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_0a.hex_02.Thm_SU2Migdal_pEval_mulX
import Theorems.hex_1c.hex_01.Thm_SU2Migdal_pEval_scale
import Theorems.hex_e3.hex_6e.Thm_SU2Migdal_pEval_sub

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (n : Nat) (w : Int) :
    pEval (chebU (n + 2)) w = 2 * w * pEval (chebU (n + 1)) w - pEval (chebU n) w := by
  simp only [chebU, pEval_sub, pEval_scale, pEval_mulX]; grind
