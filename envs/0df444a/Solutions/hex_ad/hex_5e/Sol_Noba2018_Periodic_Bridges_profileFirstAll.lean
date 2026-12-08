-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.profileFirstAll
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:33:41.662619+00:00
-- url     : https://prove2.me/submissions/88c10f4d-ff4e-44eb-92ae-fd392d187188

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_f8.hex_eb.Thm_Noba2018_Periodic_Bridges_modelConvolutionDeriv
import Theorems.hex_4c.hex_6f.Thm_Noba2018_Periodic_Bridges_derivAcrossPositiveBarrier
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
open Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (r d b : ℝ) (hb : 0 < b)
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
    let D := fun x => r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b)
    ∀ x > 0, HasDerivAt F (D x) x := by
  dsimp only
  let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
  let D := fun x => r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b)
  have cw (j : ℕ) (hj : j ≤ 3) : Continuous (convolution (iteratedDeriv j W) V b) :=
    Noba2018.Periodic.Bridges.modelConvolutionContinuous V _ b hVc
      ((hWc j hj).mono (fun x hx => hb.trans_le hx))
  have cw₀ : Continuous (convolution W V b) := by simpa using cw 0 (by decide)
  have cw₁ : Continuous (convolution (deriv W) V b) := by simpa using cw 1 (by decide)
  have hw₀ : ContinuousOn W (Ioi 0) := by simpa using hWc 0 (by decide)
  have hw₁ : ContinuousOn (deriv W) (Ioi 0) := by simpa using hWc 1 (by decide)
  have hP := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV0 hVpos hVc hVmon
  have hBB : Continuous (Wdouble V) := continuous_iff_continuousAt.2 (fun t => (hP.2.2 t).continuousAt)
  have C₁ : Continuous (fun x => Wbar V (x-b)) := hP.1.comp (continuous_id.sub continuous_const)
  have C₂ : Continuous (fun x => Wdouble V (x-b)) := hBB.comp (continuous_id.sub continuous_const)
  have cf : ContinuousOn F (Ioi 0) :=
    ((continuousOn_const.mul ((hw₀.add (continuous_const.mul cw₀).continuousOn).sub
      (continuous_const.mul C₁).continuousOn)).div_const _).sub (continuous_const.mul C₂).continuousOn
  have cd : ContinuousOn D (Ioi 0) :=
    ((continuousOn_const.mul (hw₁.add (continuous_const.mul cw₁).continuousOn)).div_const _).sub
      (continuous_const.mul C₁).continuousOn
  apply Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier b hb F D cf cd
  intro x hx hxb
  have hW' : HasDerivAt W (deriv W x) x := by simpa using hWd 0 (by decide) x hx
  have hConv := Noba2018.Periodic.Bridges.modelConvolutionDeriv V W (deriv W) b x hxb hVc hV0
    (fun y hy => by simpa using hWd 0 (by decide) y (hb.trans_le hy))
    (hw₁.mono (fun y hy => hb.trans_le hy))
  have hBW : HasDerivAt (fun y => Wbar V (y-b)) (V (x-b)) x := by
    simpa [Function.comp_def] using (hP.2.1 (x-b) (sub_ne_zero.mpr hxb)).comp x ((hasDerivAt_id x).sub_const b)
  have hBBW : HasDerivAt (fun y => Wdouble V (y-b)) (Wbar V (x-b)) x := by
    simpa [Function.comp_def] using (hP.2.2 (x-b)).comp x ((hasDerivAt_id x).sub_const b)
  have H := (((hW'.add (hConv.const_mul r)).sub (hBW.const_mul (r*W b))).const_mul r).div_const d
  have HH : HasDerivAt F
      (r*(deriv W x+r*(V (x-b)*W b+convolution (deriv W) V b x)-r*W b*V (x-b))/d -
        r*Wbar V (x-b)) x :=
    (H.sub (hBBW.const_mul r)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun _ => by rfl))
  have hCoeff : r*(deriv W x+r*(V (x-b)*W b+convolution (deriv W) V b x)-r*W b*V (x-b))/d -
      r*Wbar V (x-b) = D x := by dsimp [D]; ring
  rwa [hCoeff] at HH
