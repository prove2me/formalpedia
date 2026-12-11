-- Prove2me | solution 1 for WindTurbineReversalV2.hinge_expectation_recovery
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:08:20.539323+00:00
-- url     : https://prove2.me/submissions/0b8fec75-0ecf-4dff-bdef-aa75830fcb45

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_d3.hex_8d.Thm_WindTurbineReversalV2_wSum_add
import Theorems.hex_8e.hex_aa.Thm_WindTurbineReversalV2_wSum_const
import Theorems.hex_6e.hex_a6.Thm_WindTurbineReversalV2_wSum_hingeSum
import Theorems.hex_4b.hex_76.Thm_WindTurbineReversalV2_wSum_scale

open WindTurbineReversalV2

theorem solution (w v knots jumps : Nat → Int) (d0 s0 : Int) (n m : Nat) :
    wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n =
    totW w n * d0 + s0 * wSum w v n +
      wSum jumps (fun j => wSum w (fun i => ipos (v i - knots j)) n) m := by
  unfold hingeEval
  rw [wSum_add, wSum_add, wSum_const, wSum_scale, wSum_hingeSum]
