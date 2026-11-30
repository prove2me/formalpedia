-- Prove2me | solution 1 for GlobalTheory.const_mul_setLIntegral_eq_of_slice_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:48:15.951797+00:00
-- url     : https://prove2.me/submissions/61822926-facf-4622-a620-e05f75fbb93d

import Mathlib
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegral
import Theorems.hex_c6.hex_53.Thm_GlobalTheory_lintegral_mul_lintegral_subgroup_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
namespace GlobalTheory
theorem _root_.solution :
    ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (H : Subgroup G) (ν : Measure H) [SFinite ν], MeasurePreserving (fun p : H => p⁻¹) ν ν → ∀ 𝓓₁ 𝓓₂ : Set G, NullMeasurableSet 𝓓₁ μ → NullMeasurableSet 𝓓₂ μ → ∀ c₁ c₂ : ENNReal, (∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓₁} = c₁) → (∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓₂} = c₂) → ∀ φ : G → ENNReal, AEMeasurable φ μ → (∀ p ∈ H, ∀ g, φ (p * g) = φ g) → c₂ * ∫⁻ g in 𝓓₁, φ g ∂μ = c₁ * ∫⁻ g in 𝓓₂, φ g ∂μ := by
  intro G _ _ _ _ μ _ _ H ν _ hinv D₁ D₂ hD₁ hD₂ c₁ c₂ h₁ h₂ φ hφ hinvφ
  rw [← lintegral_indicator₀ hD₁, ← lintegral_indicator₀ hD₂,
    lintegral_mul_lintegral_subgroup_swap μ H ν D₂ hD₂ c₂ h₂ _ (hφ.indicator₀ hD₁),
    lintegral_mul_lintegral_subgroup_swap μ H ν D₁ hD₁ c₁ h₁ _ (hφ.indicator₀ hD₂)]
  let e : H ≃ᵐ H :=
    { toEquiv := Equiv.inv H
      measurable_toFun := hinv.measurable
      measurable_invFun := hinv.measurable }
  have he : MeasurePreserving e ν ν := hinv
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun p => ?_
  have hp : ((e p : H) : G) = (p : G)⁻¹ := rfl
  rw [hp, ← lintegral_mul_left_eq_self _ (p : G)]
  refine lintegral_congr fun g => ?_
  rw [inv_mul_cancel_left]
  by_cases a : (p : G) * g ∈ D₁ <;> by_cases b : g ∈ D₂ <;>
    simp [Set.indicator, a, b, hinvφ p p.2 g]
end GlobalTheory
