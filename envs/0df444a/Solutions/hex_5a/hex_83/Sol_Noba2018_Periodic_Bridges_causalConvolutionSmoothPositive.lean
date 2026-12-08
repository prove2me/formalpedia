-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalConvolutionSmoothPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:29.198902+00:00
-- url     : https://prove2.me/submissions/d4d8fa8f-5b97-4bc2-8770-429c2eaa53e9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Theorems.hex_eb.hex_0a.Thm_Noba2018_Periodic_Bridges_causalConvolutionSecondDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (C V ρ ρ' : ℝ → ℝ)
    (hV : ContinuousOn V (Ici 0))
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t)
    (hρ' : ContinuousOn ρ' (Ici 0))
    (hC : ∀ t > 0, HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t) :
    ContDiffOn ℝ 2 C (Ioi 0) := by
  have hd : DifferentiableOn ℝ C (Ioi 0) :=
    fun t ht => (hC t ht).differentiableAt.differentiableWithinAt
  have hd2 (t : ℝ) (ht : 0 < t) :=
    Noba2018.Periodic.Bridges.causalConvolutionSecondDerivative C V ρ ρ' hV hρ hρ' hC t ht
  have hC2 : ContinuousOn (deriv (deriv C)) (Ioi 0) := by
    have H := Noba2018.Periodic.Bridges.modelConvolutionContinuous V ρ' 0 hV hρ'
    have H0 : ContinuousOn (fun _ : ℝ => ρ 0) (Ioi (0 : ℝ)) := continuousOn_const
    have H1 : ContinuousOn (fun s => V s*ρ 0 + Noba2018.Periodic.convolution ρ' V 0 s) (Ioi 0) :=
      ((hV.mono Ioi_subset_Ici_self).mul H0).add H.continuousOn
    refine H1.congr ?_
    intro t ht
    have hp : 0 < t := ht
    rw [(hd2 t hp).deriv]
    simp only [Noba2018.Periodic.convolution,if_neg (not_le_of_gt hp),sub_zero]
  have hC1 : ContDiffOn ℝ 1 (deriv C) (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).2 ⟨?_,by simp,contDiffOn_zero.2 hC2⟩
    exact fun t ht => (hd2 t ht).differentiableAt.differentiableWithinAt
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨hd,by simp,hC1⟩
