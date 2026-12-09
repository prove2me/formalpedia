-- Prove2me | solution 2 for SignlessLaplacianCore.chebU_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:21:44.944302+00:00
-- url     : https://prove2.me/submissions/f3f66f98-7d50-4bb9-80b7-a4eda59e2e82

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R
import Theorems.hex_c4.hex_eb.Thm_SignlessLaplacianCore_chebU_mono_and_odd

open SignlessLaplacianCore

theorem solution (k : Nat) : chebU k % 2 = 1 :=
  (chebU_mono_and_odd k).2.1
