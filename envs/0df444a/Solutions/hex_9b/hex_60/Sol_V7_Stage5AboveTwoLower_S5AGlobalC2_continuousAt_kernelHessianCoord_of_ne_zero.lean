-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.continuousAt_kernelHessianCoord_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:46:00.812629+00:00
-- url     : https://prove2.me/submissions/eaf4f32f-8e3d-434a-84e1-e8418aab8978

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Theorems.hex_51.hex_33.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_lpPowerFDeriv
import Theorems.hex_a6.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_lpPower
import Theorems.hex_5a.hex_e3.Thm_O3_Experimental_continuous_scalarJ
import Theorems.hex_33.hex_c5.Thm_O3_lpPower_pos_of_ne_zero


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) {d : ℕ} (x : Point d) (hx : x ≠ 0) (i : Fin d) :
    ContinuousAt (fun y ↦ kernelHessianCoord r theta y i) x := by
  have hS : O3.lpPower r x ≠ 0 := (O3.lpPower_pos_of_ne_zero hx).ne'
  have hpower2 : ContinuousAt
      (fun y : Point d ↦ O3.lpPower r y ^ (2 * theta / r - 2)) x :=
    (continuous_lpPower hr).continuousAt.rpow_const (Or.inl hS)
  have hpower1 : ContinuousAt
      (fun y : Point d ↦ O3.lpPower r y ^ (2 * theta / r - 1)) x :=
    (continuous_lpPower hr).continuousAt.rpow_const (Or.inl hS)
  have hscalar : ContinuousAt
      (fun y : Point d ↦ O3.Experimental.scalarJ r (y i)) x :=
    ((O3.Experimental.continuous_scalarJ hr).comp (continuous_apply i)).continuousAt
  have hcoord : ContinuousAt (fun y : Point d ↦ |y i| ^ (r - 2)) x :=
    ((continuous_apply i).abs.rpow_const
      (fun _ ↦ Or.inr (by linarith : 0 ≤ r - 2))).continuousAt
  have hfd : ContinuousAt (lpPowerFDeriv (d := d) r) x :=
    (continuous_lpPowerFDeriv hr).continuousAt
  have hfirst : ContinuousAt (fun y : Point d ↦
      (4 * theta * O3.Experimental.scalarJ r (y i)) •
        ((2 * theta / r - 1) * O3.lpPower r y ^ (2 * theta / r - 2)) •
          lpPowerFDeriv r y) x := by
    exact (continuousAt_const.mul hscalar).smul
      ((continuousAt_const.mul hpower2).smul hfd)
  have hsecond : ContinuousAt (fun y : Point d ↦
      (4 * theta * O3.lpPower r y ^ (2 * theta / r - 1)) •
        ((r - 1) * |y i| ^ (r - 2)) •
          (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ)) x := by
    exact (continuousAt_const.mul hpower1).smul
      ((continuousAt_const.mul hcoord).smul continuousAt_const)
  change ContinuousAt
    ((fun y : Point d ↦
      (4 * theta * O3.Experimental.scalarJ r (y i)) •
        ((2 * theta / r - 1) * O3.lpPower r y ^ (2 * theta / r - 2)) •
          lpPowerFDeriv r y) +
    (fun y : Point d ↦
      (4 * theta * O3.lpPower r y ^ (2 * theta / r - 1)) •
        ((r - 1) * |y i| ^ (r - 2)) •
          (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ))) x
  exact hfirst.add hsecond
end V7.Stage5AboveTwoLower.S5AGlobalC2
