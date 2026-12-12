-- Prove2me | solution 1 for Sidorenko.placed_nondirect_exponent_transfer_29_17_v2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-12T16:38:10.031534+00:00
-- url     : https://prove2.me/submissions/23dd1db5-16bc-4f69-b613-62c8f7b52765

import Definitions.hex_99.hex_89.Def_SidResidualBridgeCore2
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Sidorenko in
theorem solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (basis : Pair → Option (V × V)) (D : Int) (hD : 29 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 17 := by
  exact exponent_transfer_29_17 D _ _ hD hd
    ((placed_residual_constant (K := K) basis true).2 rfl hd).2.1

