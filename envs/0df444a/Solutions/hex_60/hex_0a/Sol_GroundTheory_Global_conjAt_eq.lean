-- Prove2me | solution 1 for GroundTheory.Global.conjAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:46:54.471423+00:00
-- url     : https://prove2.me/submissions/df6600dd-738f-4c14-b7a4-e42d53144b51

import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GroundTheory.Global NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding in
theorem aux_conjAt_smul {K L : Type*} [Field K] [Field L] [Algebra K L] [IsMulCommutative (L ≃ₐ[K] L)] (τ : L ≃ₐ[K] L) (w : InfinitePlace L) :
    conjAt K (τ • w) = conjAt K w := by
  have hiff : ∀ (a b : L →+* ℂ) (σ : L ≃ₐ[K] L), InfinitePlace.mk a = InfinitePlace.mk b →
      (ComplexEmbedding.IsConj a σ ↔ ComplexEmbedding.IsConj b σ) := by
    intro φ ψ σ h
    rcases (InfinitePlace.mk_eq_iff.mp h) with rfl | rfl
    · exact Iff.rfl
    · constructor
      · intro h1
        have key : ∀ x, starRingEnd ℂ (φ x) = φ (σ x) := fun x => RingHom.congr_fun h1 x
        ext x
        show starRingEnd ℂ (starRingEnd ℂ (φ x)) = starRingEnd ℂ (φ (σ x))
        rw [← key x]
      · intro h1
        have hh := ComplexEmbedding.isConj_apply_apply h1
        have key : ∀ x, starRingEnd ℂ (starRingEnd ℂ (φ x)) = starRingEnd ℂ (φ (σ x)) := fun x => RingHom.congr_fun h1 x
        ext x
        have h2 := key (σ x)
        rw [hh x] at h2
        show starRingEnd ℂ (φ x) = φ (σ x)
        simp at h2
        rw [h2]
  have hcongr : ∀ (a b : L →+* ℂ), InfinitePlace.mk a = InfinitePlace.mk b →
      conjOfEmbedding (K := K) a = conjOfEmbedding b := by
    intro a b hab
    by_cases h : ∃ σ : L ≃ₐ[K] L, ComplexEmbedding.IsConj a σ
    · obtain ⟨σ, hσ⟩ := h
      have hσ' : ComplexEmbedding.IsConj b σ := (hiff a b σ hab).mp hσ
      rw [conjOfEmbedding_eq hσ, conjOfEmbedding_eq hσ']
    · have h' : ¬ ∃ σ : L ≃ₐ[K] L, ComplexEmbedding.IsConj b σ := fun ⟨σ, hσ⟩ => h ⟨σ, (hiff a b σ hab).mpr hσ⟩
      rw [conjOfEmbedding_of_not h, conjOfEmbedding_of_not h']
  unfold conjAt
  have hτ : τ • w = InfinitePlace.mk (w.embedding.comp τ.symm) := by
    conv_lhs => rw [← InfinitePlace.mk_embedding w]
    rfl
  rw [hcongr (τ • w).embedding (w.embedding.comp τ.symm) (by rw [InfinitePlace.mk_embedding, hτ])]
  by_cases h : ∃ σ : L ≃ₐ[K] L, ComplexEmbedding.IsConj w.embedding σ
  · obtain ⟨σ, hσ⟩ := h
    have h1 := hσ.comp τ.symm
    have h2 : (τ.symm)⁻¹ * σ * τ.symm = σ := by
      have hc : ∀ a b : L ≃ₐ[K] L, a * b = b * a := fun a b => (IsMulCommutative.is_comm (M := L ≃ₐ[K] L)).comm a b
      rw [hc (τ.symm)⁻¹ σ, mul_assoc, inv_mul_cancel, mul_one]
    rw [h2] at h1
    rw [conjOfEmbedding_eq hσ, conjOfEmbedding_eq h1]
  · have h' : ¬ ∃ σ : L ≃ₐ[K] L, ComplexEmbedding.IsConj (w.embedding.comp τ.symm) σ := by
      rintro ⟨σ, hσ⟩
      have h1 := hσ.comp τ
      have h3 : (w.embedding.comp (τ.symm : L →+* L)).comp (τ : L →+* L) = w.embedding := by
        ext x; simp
      rw [h3] at h1
      exact h ⟨_, h1⟩
    rw [conjOfEmbedding_of_not h, conjOfEmbedding_of_not h']
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem _root_.solution [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] {v : InfinitePlace K}
    (w w' : v.placesOver L) : conjAt K (w : InfinitePlace L) = conjAt K (w' : InfinitePlace L)  := by
  have h1 : (w : InfinitePlace L).comap (algebraMap K L) = (w' : InfinitePlace L).comap (algebraMap K L) := by
    rw [(w.2).comap_eq, (w'.2).comap_eq]
  obtain ⟨τ, hτ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq h1
  rw [← hτ, aux_conjAt_smul]

