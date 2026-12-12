-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:22:24.173027+00:00
-- url     : https://prove2.me/submissions/5b639bbe-3a10-49dd-a7ae-b3dc240daa68

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution (s : Int) (hs : 0 ≤ s) : ∀ e : Nat, 0 ≤ s ^ e
  | 0 => by rw [Int.pow_zero]; omega
  | e + 1 => by
      rw [Int.pow_succ]
      exact Int.mul_nonneg (solution s hs e) hs
