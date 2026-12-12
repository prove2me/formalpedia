-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.sumPow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:26:41.33921+00:00
-- url     : https://prove2.me/submissions/6981d0c9-f7b4-4601-9f5b-677e7aec4b3a

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg

open PEnergyVectorChromaticSharp

theorem solution (smin : Int) (hsmin : 0 ≤ smin) (e : Nat) :
    ∀ ss : List Int, (∀ s ∈ ss, smin ≤ s) -> 0 ≤ sumPow e ss
  | [], _ => Int.le_refl 0
  | s :: tl, hmem =>
      Int.add_nonneg (int_pow_nonneg s (Int.le_trans hsmin (hmem s (List.Mem.head tl))) e)
        (solution smin hsmin e tl (fun x hx => hmem x (List.Mem.tail s hx)))
