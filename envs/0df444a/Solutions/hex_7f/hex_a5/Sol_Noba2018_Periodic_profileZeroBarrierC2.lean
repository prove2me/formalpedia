-- Prove2me | solution 1 for Noba2018.Periodic.profileZeroBarrierC2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:36:26.775519+00:00
-- url     : https://prove2.me/submissions/8bf60e4e-fb7b-4529-8f11-deda0e127131

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives

open Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

/-- At the zero barrier the full scale convolution reduces the profile
exactly to V plus its two primitives, avoiding a signed boundary glue. -/
theorem solution (W V : ℝ → ℝ) (r C : ℝ)
    (hV0 : ∀ t < 0, V t = 0) (hVp : ∀ t ≥ 0, 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVm : MonotoneOn V (Ici 0))
    (hV₂ : ContDiffOn ℝ 2 V (Ioi 0))
    (hConv : ∀ y, V y-W y = r*convolution W V 0 y) :
    let F (z : ℝ) := r*(W z+r*convolution W V 0 z-r*W 0*Wbar V z)/C-r*Wdouble V z
    ContinuousOn F (Ici 0) ∧ ContDiffOn ℝ 2 F (Ioi 0) := by
  dsimp only
  let F (z : ℝ) := r*(W z+r*convolution W V 0 z-r*W 0*Wbar V z)/C-r*Wdouble V z
  let E (z : ℝ) := r*(V z-r*W 0*Wbar V z)/C-r*Wdouble V z
  have hEq : F = E := by
    funext y
    have H := hConv y
    have h : W y+r*convolution W V 0 y = V y := by linarith
    simp only [F,E,h]
  change ContinuousOn F (Ici 0) ∧ ContDiffOn ℝ 2 F (Ioi 0)
  rw [hEq]
  obtain ⟨hB,hB',hBB'⟩ := Bridges.scalePrimitiveDerivatives V hV0 hVp hVc hVm
  have hBB : Continuous (Wdouble V) := continuous_iff_continuousAt.2 (fun t => (hBB' t).continuousAt)
  have up (f g : ℝ → ℝ) (hd : ∀ x > 0, HasDerivAt f (g x) x)
      (hc : ContDiffOn ℝ 1 g (Ioi 0)) : ContDiffOn ℝ (1+1) f (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨?_,?_,?_⟩
    · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · intro hn
      simp at hn
    · exact hc.congr (fun x hx => (hd x hx).deriv)
  have hB₂ : ContDiffOn ℝ 2 (Wbar V) (Ioi 0) := by
    simpa only [one_add_one_eq_two] using up (Wbar V) V (fun t ht => hB' t ht.ne') (hV₂.of_le (by norm_num))
  have hBB₂ : ContDiffOn ℝ 2 (Wdouble V) (Ioi 0) := by
    simpa only [one_add_one_eq_two] using up (Wdouble V) (Wbar V) (fun t _ => hBB' t) (hB₂.of_le (by norm_num))
  refine ⟨?_,?_⟩
  · exact ((continuousOn_const.mul (hVc.sub (continuous_const.mul hB).continuousOn)).div_const _).sub
      (continuous_const.mul hBB).continuousOn
  · exact ((contDiffOn_const.mul (hV₂.sub (contDiffOn_const.mul hB₂))).div_const _).sub
      (contDiffOn_const.mul hBB₂)

#print axioms solution
