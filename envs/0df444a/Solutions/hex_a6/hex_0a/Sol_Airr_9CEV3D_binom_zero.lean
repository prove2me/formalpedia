-- Prove2me | solution 1 for Airr_9CEV3D.binom_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:50:29.229208+00:00
-- url     : https://prove2.me/submissions/ef172f90-69b1-4ee9-b570-fe629402dcbb

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n : Nat) : binom n 0 = 1 := by
  cases n <;> simp [binom]