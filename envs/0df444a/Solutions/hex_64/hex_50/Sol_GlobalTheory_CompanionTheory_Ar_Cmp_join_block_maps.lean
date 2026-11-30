-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.join_block_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:13.000932+00:00
-- url     : https://prove2.me/submissions/11b25990-3e58-4aff-b8f9-241ba0bcb7d4

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_da.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompat
import Theorems.hex_52.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_JoinBlock_imageZ_coord
import Theorems.hex_33.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_JoinBlock_pullDeg_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open GlobalTheory.CompanionTheory.Ar.Cmp.JoinBlock
namespace GlobalTheory.CompanionTheory.Ar.Cmp
theorem _root_.solution : (∀ (K₁ : Type) [Fintype K₁] (ι₁ : K₁ → Type) [∀ k, Fintype (ι₁ k)] (K₂ : Type) [Fintype K₂] (ι₂ : K₂ → Type) [∀ k, Fintype (ι₂ k)] (Ω : Type) (y₁ : (Σ k, ι₁ k) → Ω) (y₂ : (Σ k, ι₂ k) → Ω), IsBlockMap Sum.inl (joinInl ι₁ ι₂) ∧ IsBlockMap Sum.inr (joinInr ι₁ ι₂) ∧ joinVec y₁ y₂ ∘ joinInl ι₁ ι₂ = y₁ ∧ joinVec y₁ y₂ ∘ joinInr ι₁ ι₂ = y₂) ∧ (∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (κ : K → K') (v : (Σ k, ι k) → Σ k, ι' k) (Ω : Type) [Field Ω] (y : (Σ k, ι' k) → Ω), IsBlockMap κ v → imageZ v (mCoordIdeal y) = mCoordIdeal (y ∘ v)) ∧ (∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (K'' : Type) [Fintype K''] (ι'' : K'' → Type) [∀ k, Fintype (ι'' k)] (κ : K → K') (v : (Σ k, ι k) → Σ k, ι' k) (κ' : K' → K'') (v' : (Σ k, ι' k) → Σ k, ι'' k), IsBlockMap κ v → IsBlockMap κ' v' → IsBlockMap (κ' ∘ κ) (v' ∘ v) ∧ ∀ a, pullDeg (κ' ∘ κ) a = pullDeg κ' (pullDeg κ a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K₁ _ ι₁ _ K₂ _ ι₂ _ Ω y₁ y₂
    refine ⟨⟨Sum.inl_injective, ?_, fun _ => rfl, ?_⟩, ⟨Sum.inr_injective, ?_, fun _ => rfl, ?_⟩, ?_, ?_⟩
    · rintro ⟨k, i⟩ ⟨k', i'⟩ h
      cases h
      rfl
    · rintro ⟨k', i⟩ ⟨k, rfl⟩
      exact ⟨⟨k, i⟩, rfl⟩
    · rintro ⟨k, i⟩ ⟨k', i'⟩ h
      cases h
      rfl
    · rintro ⟨k', i⟩ ⟨k, rfl⟩
      exact ⟨⟨k, i⟩, rfl⟩
    · funext ⟨k, i⟩
      rfl
    · funext ⟨k, i⟩
      rfl
  · intro K _ ι _ K' _ ι' _ κ v Ω _ y h
    exact imageZ_coord κ v y h.1 h.2.2.1
  · intro K _ ι _ K' _ ι' _ K'' _ ι'' _ κ v κ' v' h h'
    obtain ⟨hκ, hv, hc, hs⟩ := h
    obtain ⟨hκ', hv', hc', hs'⟩ := h'
    refine ⟨⟨hκ'.comp hκ, hv'.comp hv, fun p => ?_, ?_⟩, pullDeg_comp κ κ' hκ hκ'⟩
    · simp [hc', hc]
    · rintro q ⟨k, hk⟩
      obtain ⟨q', rfl⟩ := hs' q ⟨κ k, hk⟩
      have h1 : q'.1 = κ k := hκ' ((hc' q').symm.trans hk.symm)
      obtain ⟨p, rfl⟩ := hs q' ⟨k, h1.symm⟩
      exact ⟨p, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Cmp
