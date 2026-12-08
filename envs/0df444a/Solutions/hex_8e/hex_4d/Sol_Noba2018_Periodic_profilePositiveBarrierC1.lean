-- Prove2me | solution 1 for Noba2018.Periodic.profilePositiveBarrierC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:17.861504+00:00
-- url     : https://prove2.me/submissions/3a1282b3-bb92-48e8-b263-189a11541d2b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_08.hex_0b.Thm_Noba2018_Periodic_Bridges_profileJetAway
import Theorems.hex_86.hex_22.Thm_Noba2018_Periodic_profileAtPositiveBarrierSlope

open Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (r C b : ℝ) (hb : 0 < b)
    (hW₀ : ContinuousOn W (Ici 0)) (hWm : MonotoneOn W (Ici 0))
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F (x : ℝ) := r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/C-r*Wdouble V (x-b)
    ContinuousOn F (Ici 0) ∧ ContDiffOn ℝ 1 F (Ioi 0) := by
  dsimp only
  let F (x : ℝ) := r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/C-r*Wdouble V (x-b)
  let D (x : ℝ) := r*(deriv W x+r*convolution (deriv W) V b x)/C-r*Wbar V (x-b)
  have hcW' : ContinuousOn (deriv W) (Ioi 0) := by simpa only [iteratedDeriv_one] using hWc 1 (by decide)
  have hcC := Bridges.modelConvolutionContinuous V W b hVc (hW₀.mono (Ici_subset_Ici.mpr hb.le))
  have hcC' := Bridges.modelConvolutionContinuous V (deriv W) b hVc
    (hcW'.mono (fun x hx => hb.trans_le hx))
  have hP := Bridges.scalePrimitiveDerivatives V hV0 hVpos hVc hVmon
  have hBB : Continuous (Wdouble V) :=
    continuous_iff_continuousAt.2 (fun t => (hP.2.2 t).continuousAt)
  have C₁ : Continuous (fun x => Wbar V (x-b)) := hP.1.comp (continuous_id.sub continuous_const)
  have C₂ : Continuous (fun x => Wdouble V (x-b)) := hBB.comp (continuous_id.sub continuous_const)
  have cf : ContinuousOn F (Ici 0) :=
    ((continuousOn_const.mul ((hW₀.add (continuous_const.mul hcC).continuousOn).sub
      (continuous_const.mul C₁).continuousOn)).div_const _).sub (continuous_const.mul C₂).continuousOn
  have cd : ContinuousOn D (Ioi 0) :=
    ((continuousOn_const.mul (hcW'.add (continuous_const.mul hcC').continuousOn)).div_const _).sub
      (continuous_const.mul C₁).continuousOn
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F (D x) x := by
    by_cases h : x = b
    · subst x
      have hB : DifferentiableAt ℝ W b := by
        have h := hWd 0 (by decide) b hb
        simpa only [iteratedDeriv_zero,zero_add,iteratedDeriv_one] using h.differentiableAt
      have H := profileAtPositiveBarrierSlope W V r C b hb hW₀ hVc hWm hVmon hVpos hV0 hB
      simpa only [F,D,convolution,if_pos le_rfl,sub_self,Wbar,intervalIntegral.integral_same,mul_zero,
        add_zero,sub_zero] using H
    · exact (Bridges.profileJetAway W V r C b hb hV0 hVpos hVc hVmon hVs hWd hWc x hx h).1
  have H : ContDiffOn ℝ ((0 : WithTop ℕ∞)+1) F (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨?_,?_,?_⟩
    · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · intro hn
      simp at hn
    · exact contDiffOn_zero.2 (cd.congr (fun x hx => (hd x hx).deriv))
  exact ⟨cf,by simpa using H⟩

