-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.int_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:22:52.17078+00:00
-- url     : https://prove2.me/submissions/cce7df18-c016-4446-acc3-3cb15de193e2

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution (x y : Int) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by simp only [Int.pow_zero, Int.mul_one]
  | n + 1 => by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, solution x y n]; ac_rfl
