-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.one_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:23:20.348699+00:00
-- url     : https://prove2.me/submissions/7fb34f32-ac1b-491f-bc3c-bda94670b4a0

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Int.pow_succ, solution n, Int.mul_one]
