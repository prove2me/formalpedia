-- Prove2me | solution 1 for Noba2021.Bridges.actualLevySmoothUniformStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:24:11.762047+00:00
-- url     : https://prove2.me/submissions/5176f894-2dca-4030-827a-45e4374199d1

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_89.hex_4d.Thm_Noba2021_Bridges_actualLevyCutoffExpansion
import Theorems.hex_fa.hex_8b.Thm_Noba2021_Bridges_smoothJumpPayoffIntegrable
import Theorems.hex_9a.hex_51.Thm_Noba2021_Bridges_taylorBoundsSmoothPayoff
import Theorems.hex_ec.hex_40.Thm_Noba2021_Bridges_uniformStepFromSmallCutoff
import Theorems.hex_b8.hex_05.Thm_Noba2021_Bridges_uniformUnitErrorEnvelope
import Theorems.hex_f4.hex_f2.Thm_Noba2021_Bridges_quadraticEnergyAtZeroCutoff
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hD : ContDiff ℝ 3 w)
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x|≤B₂)
    (hb₃ : ∀ x, |iteratedDeriv 3 w x|≤B₃) :
    ∃ e : ℝ → ℝ, (∀ t, 0 ≤ e t) ∧ Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ x,
        |(∫ ω, w (x+M.X t ω) ∂P)-w x-
          (t:ℝ)*generator M w (deriv w) (iteratedDeriv 2 w) x| ≤ (t:ℝ)*e t := by
  let T (t x : ℝ) := ∫ ω, w (x+M.X t.toNNReal ω) ∂P
  let Γ := generator M w (deriv w) (iteratedDeriv 2 w)
  let R (t x : ℝ) := T t x-w x-t*Γ x
  let I (η : ℝ) := ∫ z in {z : ℝ | |z|<η}, z^2 ∂M.ν
  have hν : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
  have hEnergy := Noba2021.Bridges.quadraticEnergyAtZeroCutoff M.ν
    (Noba2021.Bridges.restrictedLevyMeasureCutoff M.ν hν 1 le_rfl).2.2
  obtain ⟨hTaylor,hTaylor'⟩ := Noba2021.Bridges.taylorBoundsSmoothPayoff w hD
    (B₂/2) (B₃/6) (by positivity) (by positivity)
    (fun x => (hb₂ x).trans_eq (by ring)) (fun x => (hb₃ x).trans_eq (by ring))
  have hJ := Noba2021.Bridges.smoothJumpPayoffIntegrable M.ν hν hBig w (deriv w) L hw (B₂/2) hTaylor
  have hCut (η : ℝ) (hη : 0<η) (hη₁ : η≤1) :
      ∃ K : ℝ, 0≤K ∧ ∀ t, 0<t → t≤1 → ∀ x,
        |R t x|≤t*(5*(B₂/2)*I η+K*Real.sqrt t) := by
    obtain ⟨K,hK,h⟩ := Noba2021.Bridges.actualLevyCutoffExpansion M hBig w (deriv w)
      (iteratedDeriv 2 w) L hw (B₂/2) (B₃/6) B₂ (by positivity) (by positivity) h₂ hb₂
      hTaylor hTaylor' hJ η hη hη₁
    refine ⟨K,hK,fun t ht ht₁ x => ?_⟩
    have hm : t.toNNReal≤1 := by exact_mod_cast (show (t.toNNReal:ℝ)≤1 by rwa [Real.coe_toNNReal _ ht.le])
    simpa only [R,T,Γ,I,Real.coe_toNNReal _ ht.le] using h t.toNNReal hm x
  have hB (t : ℝ) (ht : 0<t) (ht₁ : t≤1) : BddAbove (range (fun x => |R t x|/t)) := by
    obtain ⟨K,_,h⟩ := hCut 1 (by norm_num) le_rfl
    refine ⟨5*(B₂/2)*I 1+K*Real.sqrt t, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using h t ht ht₁ x)
  obtain ⟨e,he,hE,hEst⟩ := Noba2021.Bridges.uniformUnitErrorEnvelope R hB
    (Noba2021.Bridges.uniformStepFromSmallCutoff R I (5*(B₂/2)) (by positivity) hEnergy hCut)
  refine ⟨e,he,hE,fun t ht ht₁ x => ?_⟩
  have htp : 0<(t:ℝ) := by exact_mod_cast ht
  have htr : (t:ℝ)≤1 := by exact_mod_cast ht₁
  simpa only [R,T,Γ,Real.toNNReal_coe] using hEst t htp htr x
