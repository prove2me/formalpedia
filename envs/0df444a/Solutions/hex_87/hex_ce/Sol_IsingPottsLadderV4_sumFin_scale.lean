-- Prove2me | solution 1 for IsingPottsLadderV4.sumFin_scale
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:41:16.234489+00:00
-- url     : https://prove2.me/submissions/696e2fcb-fe3f-46cc-a343-a0cb9440e6ae

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (c : Int) (f : Nat → Int) (m : Nat) :
    sumFin (fun i => c * f i) m = c * sumFin f m := by
  induction m with
  | zero => exact (Int.mul_zero c).symm
  | succ m ih => rw [sumFin, sumFin, ih, Int.mul_add]
