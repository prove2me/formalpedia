-- Prove2me | solution 1 for WindTurbineReversalV2.curvature_sign_one_sided_jensen
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:23:03.566881+00:00
-- url     : https://prove2.me/submissions/1aa28256-24ea-4448-a1f4-8d8ebddd6070

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_4f.hex_d8.Thm_WindTurbineReversalV2_hinge_expectation_recovery
import Theorems.hex_0f.hex_1d.Thm_WindTurbineReversalV2_hinge_jensen_lower
import Theorems.hex_2e.hex_12.Thm_WindTurbineReversalV2_mul_nonpos_antitone
import Theorems.hex_93.hex_86.Thm_WindTurbineReversalV2_wSum_mono

open WindTurbineReversalV2

theorem solution (w v knots jumps : Nat → Int) (d0 s0 : Int) (n m : Nat)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    ((∀ j, j < m → 0 ≤ jumps j) →
      totW w n * d0 + s0 * wSum w v n + wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m ≤
      wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n) ∧
    ((∀ j, j < m → jumps j ≤ 0) →
      wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n ≤
      totW w n * d0 + s0 * wSum w v n + wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m) := by
  constructor
  · intro hpos
    rw [hinge_expectation_recovery]
    have h1 := wSum_mono jumps
      (fun j => ipos (wSum w v n - totW w n * knots j))
      (fun j => wSum w (fun i => ipos (v i - knots j)) n) m hpos
      (fun j _ => hinge_jensen_lower w v n (knots j) hw)
    omega
  · intro hneg
    rw [hinge_expectation_recovery]
    have haux : wSum jumps (fun j => wSum w (fun i => ipos (v i - knots j)) n) m ≤
                wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m := by
      clear d0 s0
      induction m with
      | zero => simp [wSum]
      | succ m ih =>
        simp only [wSum]
        have h1 := ih (fun j hj => hneg j (by omega))
        have hj := hinge_jensen_lower w v n (knots m) hw
        have hmul := mul_nonpos_antitone (hneg m (by omega)) hj
        omega
    omega
