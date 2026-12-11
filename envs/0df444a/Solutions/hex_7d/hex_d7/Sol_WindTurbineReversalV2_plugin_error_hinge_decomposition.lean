-- Prove2me | solution 1 for WindTurbineReversalV2.plugin_error_hinge_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:10:06.26898+00:00
-- url     : https://prove2.me/submissions/7c955c00-9833-4e2c-b999-ce878bca979a

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_4f.hex_d8.Thm_WindTurbineReversalV2_hinge_expectation_recovery
import Theorems.hex_3e.hex_3a.Thm_WindTurbineReversalV2_wSum_sub

open WindTurbineReversalV2

theorem solution (w v knots jumps : Nat → Int) (d0 s0 : Int) (n m : Nat) :
    wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n -
      (totW w n * d0 + s0 * wSum w v n +
        wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m) =
    wSum jumps (fun j => wSum w (fun i => ipos (v i - knots j)) n -
                         ipos (wSum w v n - totW w n * knots j)) m := by
  rw [hinge_expectation_recovery]
  have hsub := wSum_sub jumps
    (fun j => wSum w (fun i => ipos (v i - knots j)) n)
    (fun j => ipos (wSum w v n - totW w n * knots j)) m
  omega
