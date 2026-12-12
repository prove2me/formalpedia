-- Prove2me | solution 2 for IsingPottsLadderV4.sumFin_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:41:50.266636+00:00
-- url     : https://prove2.me/submissions/acebc749-c6f4-4d7e-b1da-04f1768e6fb6

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (c : Int) (f : Nat → Int) (m : Nat) :
    sumFin (fun i => c * f i) m = c * sumFin f m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; grind
