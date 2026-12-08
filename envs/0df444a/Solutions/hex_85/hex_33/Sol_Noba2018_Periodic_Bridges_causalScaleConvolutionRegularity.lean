-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalScaleConvolutionRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:22.754136+00:00
-- url     : https://prove2.me/submissions/86589ccc-c709-44b2-819e-5877a72faa29

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d7.hex_b2.Thm_Noba2018_Periodic_Bridges_causalConvolutionFirstDerivative
import Theorems.hex_5a.hex_83.Thm_Noba2018_Periodic_Bridges_causalConvolutionSmoothPositive
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_ae.hex_18.Thm_Noba2018_Periodic_Bridges_scalePrimitiveLipschitzOnIic
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (V ρ ρ' : ℝ → ℝ)
    (hV0 : ∀ t < 0, V t = 0) (hVn : ∀ t ≥ 0, 0 ≤ V t)
    (hVm : MonotoneOn V (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t) (hρ' : ContinuousOn ρ' (Ici 0)) :
    let U := Wbar V
    let C (s : ℝ) := ∫ u in Ioo (0:ℝ) s, ρ u*U (s-u)
    Continuous C ∧ (∀ t ≤ 0, C t = 0) ∧
    (∀ t > 0, HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t) ∧
    ContDiffOn ℝ 2 C (Ioi 0) := by
  dsimp only
  let U := Wbar V
  let C (s : ℝ) := ∫ u in Ioo (0:ℝ) s, ρ u*U (s-u)
  obtain ⟨hM,hN,hU0,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal V hV0 hVn hVm
  obtain ⟨hU,hUD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV0 hVn hV hVm
  have hUzero : ∀ t ≤ 0, U t = 0 := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · exact hU0 t ht
    · simp [ht,U,Wbar]
  have hρc : ContinuousOn ρ (Ici 0) := fun t ht => (hρ t ht).continuousAt.continuousWithinAt
  have hC0 (t : ℝ) (ht : t ≤ 0) : C t = 0 := by
    simp [C,Ioo_eq_empty_of_le ht]
  have hD (t : ℝ) (ht : 0 < t) :
      HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t := by
    let s := t+1
    have hts : t < s := by dsimp [s]; linarith
    have hR : IntegrableOn ρ (Ioo (0:ℝ) s) :=
      (hρc.mono (show Icc 0 s ⊆ Ici 0 from fun _ hu => hu.1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact Noba2018.Periodic.Bridges.causalConvolutionFirstDerivative U V ρ hU hM.measurable hUzero
      hV0 hUD s t ht hts (Real.toNNReal (V s))
      (Noba2018.Periodic.Bridges.scalePrimitiveLipschitzOnIic V hM hN s) hR
  have hCe : C = Noba2018.Periodic.convolution ρ U 0 := by
    funext t
    by_cases h : t ≤ 0
    · rw [hC0 t h,Noba2018.Periodic.convolution,if_pos h]
    · have hp : 0 < t := lt_of_not_ge h
      rw [Noba2018.Periodic.convolution,if_neg h,sub_zero]
      have F := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun z : ℝ => U z*ρ (t-z)) t
      rw [sub_self,sub_zero] at F
      have e (z : ℝ) : U (t-z)*ρ (t-(t-z)) = ρ z*U (t-z) := by
        rw [show t-(t-z)=z by ring,mul_comm]
      simp_rw [e] at F
      rw [intervalIntegral.integral_of_le hp.le,integral_Ioc_eq_integral_Ioo] at F
      exact F
  have hC : Continuous C := by
    rw [hCe]
    exact Noba2018.Periodic.Bridges.modelConvolutionContinuous U ρ 0 hU.continuousOn hρc
  exact ⟨hC,hC0,hD,Noba2018.Periodic.Bridges.causalConvolutionSmoothPositive C V ρ ρ' hV hρ hρ' hD⟩
