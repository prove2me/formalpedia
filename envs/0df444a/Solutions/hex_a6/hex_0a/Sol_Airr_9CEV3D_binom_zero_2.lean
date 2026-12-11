-- Prove2me | solution 2 for Airr_9CEV3D.binom_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:52:07.044166+00:00
-- url     : https://prove2.me/submissions/8719f5d1-e640-4bfd-a2a7-d5f5dce43bfe

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl
