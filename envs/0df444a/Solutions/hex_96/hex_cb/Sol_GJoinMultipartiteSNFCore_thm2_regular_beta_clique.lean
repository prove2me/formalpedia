-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm2_regular_beta_clique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:58:20.049159+00:00
-- url     : https://prove2.me/submissions/01d58c7e-219f-476e-a639-4c19cbc9e408

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (m : Nat) (hm : 1 <= m) :
    betaReg m (m - 1) = m - 1 := by
  unfold betaReg
  omega
