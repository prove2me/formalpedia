-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBox.box_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:02:12.433345+00:00
-- url     : https://prove2.me/submissions/3c858d80-e092-4970-a015-3c5c6f4d5634

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct ContDiff Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBox
namespace GlobalTheory.CompanionTheory.ThetaBox
theorem _root_.solution {R : Type} [TopologicalSpace R] [T2Space R] {κ κ' : Type} {φ₁ : (κ → R) → ℂ}
    {φ₂ : (κ' → R) → ℂ} (h₁ : φ₁ ∈ SB (κ → R)) (h₂ : φ₂ ∈ SB (κ' → R)) : boxFun φ₁ φ₂ ∈ SB (κ ⊕ κ' → R) := by
  have h₁' : IsLocallyConstant φ₁ ∧ HasCompactSupport φ₁ := h₁
  have h₂' : IsLocallyConstant φ₂ ∧ HasCompactSupport φ₂ := h₂
  obtain ⟨hl1, hc1⟩ := h₁'
  obtain ⟨hl2, hc2⟩ := h₂'
  show IsLocallyConstant (boxFun φ₁ φ₂) ∧ HasCompactSupport (boxFun φ₁ φ₂)
  refine ⟨?_, ?_⟩
  · exact (hl1.comp_continuous (continuous_pi fun j => continuous_apply (Sum.inl j))).mul
      (hl2.comp_continuous (continuous_pi fun j => continuous_apply (Sum.inr j)))
  · let e : (κ ⊕ κ' → R) ≃ₜ (κ → R) × (κ' → R) := Homeomorph.sumArrowHomeomorphProdArrow
    refine HasCompactSupport.intro ((hc1.isCompact.prod hc2.isCompact).image e.symm.continuous) ?_
    intro x hx
    have hx' : ¬ (x ∘ Sum.inl ∈ tsupport φ₁ ∧ x ∘ Sum.inr ∈ tsupport φ₂) := by
      rintro ⟨k1, k2⟩
      exact hx ⟨e x, ⟨k1, k2⟩, e.symm_apply_apply x⟩
    show φ₁ (x ∘ Sum.inl) * φ₂ (x ∘ Sum.inr) = 0
    rcases not_and_or.1 hx' with k | k
    · rw [image_eq_zero_of_notMem_tsupport k, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport k, mul_zero]
end GlobalTheory.CompanionTheory.ThetaBox
