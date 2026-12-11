-- Prove2me | solution 1 for WindTurbineReversalV2.plugin_error_abs_curvature_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:21:56.515611+00:00
-- url     : https://prove2.me/submissions/af59f342-1fba-4a71-aaae-a8c45a6f720b

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_0f.hex_1d.Thm_WindTurbineReversalV2_hinge_jensen_lower
import Theorems.hex_b0.hex_f8.Thm_WindTurbineReversalV2_iabs_mul_nonneg_left
import Theorems.hex_b5.hex_d9.Thm_WindTurbineReversalV2_iabs_tri
import Theorems.hex_7d.hex_d7.Thm_WindTurbineReversalV2_plugin_error_hinge_decomposition

open WindTurbineReversalV2

theorem solution (w v knots jumps : Nat → Int) (d0 s0 : Int) (n m : Nat)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    iabs (wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n -
      (totW w n * d0 + s0 * wSum w v n +
        wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m)) ≤
    wSum (fun j => iabs (jumps j))
      (fun j => wSum w (fun i => ipos (v i - knots j)) n -
                ipos (wSum w v n - totW w n * knots j)) m := by
  rw [plugin_error_hinge_decomposition]
  clear d0 s0
  induction m with
  | zero => simp [wSum, iabs]
  | succ m ih =>
    simp only [wSum]
    have htri := iabs_tri
      (wSum jumps (fun j => wSum w (fun i => ipos (v i - knots j)) n -
                            ipos (wSum w v n - totW w n * knots j)) m)
      (jumps m * (wSum w (fun i => ipos (v i - knots m)) n -
                  ipos (wSum w v n - totW w n * knots m)))
    have hEj_nn : 0 ≤ wSum w (fun i => ipos (v i - knots m)) n -
                       ipos (wSum w v n - totW w n * knots m) := by
      have hj := hinge_jensen_lower w v n (knots m) hw; omega
    have hcomm : jumps m * (wSum w (fun i => ipos (v i - knots m)) n -
                  ipos (wSum w v n - totW w n * knots m)) =
                 (wSum w (fun i => ipos (v i - knots m)) n -
                  ipos (wSum w v n - totW w n * knots m)) * jumps m := by grind
    have habs_m : iabs (jumps m * (wSum w (fun i => ipos (v i - knots m)) n -
                        ipos (wSum w v n - totW w n * knots m))) =
                  iabs (jumps m) * (wSum w (fun i => ipos (v i - knots m)) n -
                        ipos (wSum w v n - totW w n * knots m)) := by
      rw [hcomm, iabs_mul_nonneg_left hEj_nn]; grind
    omega
