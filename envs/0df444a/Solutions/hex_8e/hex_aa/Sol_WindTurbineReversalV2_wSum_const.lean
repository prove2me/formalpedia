-- Prove2me | solution 1 for WindTurbineReversalV2.wSum_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:06:05.640315+00:00
-- url     : https://prove2.me/submissions/f96c61d0-8e92-48ea-bad5-9a14e93a44a9

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun _ => c) n = totW w n * c := by
  induction n with
  | zero => simp [wSum, totW]
  | succ n ih => simp only [wSum, totW, ih]; grind
