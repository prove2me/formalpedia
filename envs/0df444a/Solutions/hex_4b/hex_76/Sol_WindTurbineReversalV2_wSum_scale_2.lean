-- Prove2me | solution 2 for WindTurbineReversalV2.wSum_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:06:56.614364+00:00
-- url     : https://prove2.me/submissions/a28642b7-411f-4ba7-84d9-0728946e3c8f

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w f : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun i => c * f i) n = c * wSum w f n := by
  induction n with
  | zero => simp [wSum]
  | succ n ih => simp only [wSum, ih]; grind
