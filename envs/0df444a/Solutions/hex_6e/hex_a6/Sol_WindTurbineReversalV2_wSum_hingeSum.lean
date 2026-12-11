-- Prove2me | solution 1 for WindTurbineReversalV2.wSum_hingeSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:08:03.568269+00:00
-- url     : https://prove2.me/submissions/5d534310-01df-41c6-b8e7-fdbd6c3d38a5

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_d3.hex_8d.Thm_WindTurbineReversalV2_wSum_add
import Theorems.hex_8e.hex_aa.Thm_WindTurbineReversalV2_wSum_const
import Theorems.hex_4b.hex_76.Thm_WindTurbineReversalV2_wSum_scale

open WindTurbineReversalV2

theorem solution (w v knots jumps : Nat → Int) (n m : Nat) :
    wSum w (fun i => hingeSum knots jumps (v i) m) n =
    wSum jumps (fun j => wSum w (fun i => ipos (v i - knots j)) n) m := by
  induction m with
  | zero =>
    simp only [hingeSum, wSum]
    rw [wSum_const]; grind
  | succ m ih =>
    simp only [hingeSum, wSum]
    rw [wSum_add, ih, wSum_scale]
