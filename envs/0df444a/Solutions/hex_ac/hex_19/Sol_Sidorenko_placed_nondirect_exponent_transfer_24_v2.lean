-- Prove2me | solution 1 for Sidorenko.placed_nondirect_exponent_transfer_24_v2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-12T16:36:21.665475+00:00
-- url     : https://prove2.me/submissions/74a013da-cfb8-4943-b9c8-9ef9b99d0c55

import Definitions.hex_99.hex_89.Def_SidResidualBridgeCore2
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Sidorenko in
theorem solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (basis : Pair → Option (V × V)) (D : Int) (hD : 28 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 24 := by
  exact exponent_transfer_24 D _ _ hD hd
    ((placed_residual_constant (K := K) basis true).2 rfl hd).1

