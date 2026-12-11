-- Prove2me | solution 2 for WindTurbineReversalV2.wSum_quad_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:07:30.232715+00:00
-- url     : https://prove2.me/submissions/5a6d8e9e-080d-436f-b778-0e1939bcbbd2

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w x : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun i => (x i - c) * (x i - c)) n =
    wSum w (fun i => x i * x i) n - 2 * c * wSum w x n + totW w n * (c * c) := by
  induction n with
  | zero => simp [wSum, totW]
  | succ m ih =>
    simp only [wSum, totW, ih]
    grind
