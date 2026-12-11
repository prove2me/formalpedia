-- Prove2me | solution 1 for WindTurbineReversalV2.wSum_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:06:53.595995+00:00
-- url     : https://prove2.me/submissions/37ac2c78-dca0-4a32-b0bb-f63b87a21b79

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w f : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun i => c * f i) n = c * wSum w f n := by
  induction n with
  | zero => simp [wSum]
  | succ n ih =>
    simp only [wSum, ih]
    rw [Int.mul_add, Int.mul_left_comm]
