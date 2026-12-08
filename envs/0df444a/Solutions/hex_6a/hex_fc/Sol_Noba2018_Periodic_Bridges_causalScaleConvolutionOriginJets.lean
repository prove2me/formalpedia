-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalScaleConvolutionOriginJets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:57:21.555099+00:00
-- url     : https://prove2.me/submissions/a44216eb-b47d-442f-ad6c-67adc7431582

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_14.hex_35.Thm_Noba2018_Periodic_Bridges_causalConvolutionPositiveBound
import Theorems.hex_c7.hex_21.Thm_Noba2018_Periodic_Bridges_causalConvolutionZeroJets
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_d6.hex_de.Thm_Noba2018_Periodic_Bridges_scalePrimitiveJumpSign
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (V ρ : ℝ → ℝ)
    (hV0 : ∀ t < 0, V t = 0) (hVn : ∀ t ≥ 0, 0 ≤ V t)
    (hVm : MonotoneOn V (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (hρ : ContinuousOn ρ (Ici 0)) (hρn : ∀ t ≥ 0, 0 ≤ ρ t)
    (C : ℝ → ℝ) (hC : ∀ t, C t = ∫ u in Ioo (0:ℝ) t, ρ u*Wbar V (t-u))
    (hCD : ∀ t > 0, HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t) :
    HasDerivAt C 0 0 ∧ (V 0 = 0 → HasDerivAt (deriv C) 0 0) := by
  let U := Wbar V
  obtain ⟨hM,hN,_,hUn⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal V hV0 hVn hVm
  obtain ⟨hU,hUD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV0 hVn hV hVm
  have hUm := (Noba2018.Periodic.Bridges.scalePrimitiveJumpSign V hM hN
    (fun t ht => (hUD t ht.ne').deriv)).1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ.mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ hu => hu.1))
  let M := max 0 B
  have hbound (A : ℝ → ℝ) (hA : ContinuousOn A (Ici 0))
      (hAm : MonotoneOn A (Ici 0)) (hAn : ∀ t ≥ 0, 0 ≤ A t)
      (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      |∫ u in Ioo (0:ℝ) t, ρ u*A (t-u)| ≤ t*(M*A t) := by
    have H : ContinuousOn (fun u => ρ u*A (t-u)) (Icc 0 t) :=
      (hρ.mono fun _ hu => hu.1).mul (hA.comp (continuous_const.sub continuous_id).continuousOn
        (fun u hu => sub_nonneg.mpr hu.2))
    exact Noba2018.Periodic.Bridges.causalConvolutionPositiveBound A ρ t M ht (le_max_left _ _)
      hAm hAn (fun u hu => ⟨hρn u hu.1.le, by
        have h := hB u ⟨hu.1.le,hu.2.le.trans ht1⟩
        have habs : |ρ u| ≤ B := by simpa only [Real.norm_eq_abs] using h
        exact (le_abs_self _).trans (habs.trans (le_max_right _ _))⟩)
      (H.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hcZ (t : ℝ) (ht : t ≤ 0) : C t = 0 := by
    rw [hC t]
    simp [Ioo_eq_empty_of_le ht]
  have hUb : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |C t| ≤ t*(M*U t) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [hC t]
    exact hbound U hU.continuousOn (hUm.monotoneOn (Ici 0)) (fun t _ => hUn t) t ht.1 ht.2
  have hVb : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |deriv C t| ≤ t*(M*V t) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [(hCD t ht.1).deriv]
    exact hbound V hV hVm hVn t ht.1 ht.2
  have hUlim : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := hU.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa [U,Wbar] using h
  obtain ⟨h0,h2⟩ := Noba2018.Periodic.Bridges.causalConvolutionZeroJets C U V M hcZ hUlim hUb hVb
  refine ⟨h0,?_⟩
  intro hv0
  have hv : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (V 0)) :=
    (hV 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self))
  rw [hv0] at hv
  exact h2 hv
