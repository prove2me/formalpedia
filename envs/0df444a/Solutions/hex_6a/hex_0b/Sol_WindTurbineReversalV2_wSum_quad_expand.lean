-- Prove2me | solution 1 for WindTurbineReversalV2.wSum_quad_expand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:07:27.880338+00:00
-- url     : https://prove2.me/submissions/c0cf7e45-c6d7-48b3-a4f7-087e57fa1870

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w x : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun i => (x i - c) * (x i - c)) n =
    wSum w (fun i => x i * x i) n - 2 * c * wSum w x n + totW w n * (c * c) := by
  induction n with
  | zero => simp [wSum, totW]
  | succ n ih => simp only [wSum, totW, ih]; grind
