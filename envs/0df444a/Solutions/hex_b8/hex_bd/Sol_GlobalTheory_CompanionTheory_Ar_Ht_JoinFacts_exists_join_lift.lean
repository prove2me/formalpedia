-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts.exists_join_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:10:00.308997+00:00
-- url     : https://prove2.me/submissions/a21d30aa-aa4c-4856-90de-e54728bc135b

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_88.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsValuationSubringExtension
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Theorems.hex_bd.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_coord_ne_zero
import Theorems.hex_d1.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_isVal_ratio
import Theorems.hex_a2.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_exists_pivot
import Theorems.hex_a9.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_aeval_eq_zero_of_mem
import Theorems.hex_65.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_X
import Theorems.hex_61.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_isVal_ratio
import Theorems.hex_9c.hex_bc.Thm_GlobalTheory_CompanionTheory_Chevalley_chevalley_extension
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3b.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_ChartLatSection_aeval_eq_zero_of_mem_a3afea90a62b
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_09.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_coord_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_one homog_zero homog_mul homog_add homog_neg homog_X aeval_scale
  mem_mCoordIdeal_of_aeval_eq_zero)
variable {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type} [∀ k, Fintype (ι₁ k)]
  [∀ k, Fintype (ι₂ k)] {Ω L : Type} [Field Ω] [Field L]
namespace GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
theorem _root_.solution [IsAlgClosed L] (y : (Σ k, ι₁ k) → Ω) (b : (Σ k, ι₂ k) → Ω) (hb : ∀ k, ∃ i, b ⟨k, i⟩ ≠ 0)
    (w : (Σ k, ι₁ k) → L) (hw : w ∈ ptsOver L (mCoordIdeal y)) :
    ∃ z ∈ ptsOver L (mCoordIdeal (joinVec y b)), (fun p => z (joinInl ι₁ ι₂ p)) = w := by
  classical
  choose c hc using hw.1
  obtain ⟨V, hAV, ψ, hψ⟩ := GlobalTheory.CompanionTheory.Chevalley.chevalley_extension Ω L (locRing y w) (locHom hw)
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => coord_ne_zero hw (hc k)
  have hval : ∀ k i, IsVal y w (y ⟨k, i⟩ / y ⟨k, c k⟩) (w ⟨k, i⟩ / w ⟨k, c k⟩) := fun k i =>
    isVal_ratio hw k (c k) i (hc k)
  have hr : ∀ k i, y ⟨k, i⟩ / y ⟨k, c k⟩ ∈ V := fun k i => hAV _ ⟨_, hval k i⟩
  have hrv : ∀ k i, ψ ⟨_, hr k i⟩ = w ⟨k, i⟩ / w ⟨k, c k⟩ := fun k i =>
    (hψ ⟨_, ⟨_, hval k i⟩⟩).trans (locVal_eq hw (hval k i))
  choose e he hq using fun k => exists_pivot V (fun q : ι₂ k => b ⟨k, q⟩) (hb k)

  let Y : (Σ k, joinIdx ι₁ ι₂ k) → V := joinVec (fun p => ⟨_, hr p.1 p.2⟩) (fun p => ⟨_, hq p.1 p.2⟩)
  let t : K₁ ⊕ K₂ → Ω := Sum.elim (fun k => y ⟨k, c k⟩) (fun k => b ⟨k, e k⟩)
  let s : K₁ ⊕ K₂ → L := Sum.elim (fun k => w ⟨k, c k⟩) (fun _ => 1)
  let z : (Σ k, joinIdx ι₁ ι₂ k) → L := joinVec w (fun p => ψ ⟨_, hq p.1 p.2⟩)
  have hJ : joinVec y b = fun p => t p.1 * (Y p : Ω) := by
    funext ⟨k, i⟩
    cases k with
    | inl k => exact (mul_div_cancel₀ _ (hyc k)).symm
    | inr k => exact (mul_div_cancel₀ _ (he k)).symm
  have hZ : z = fun p => s p.1 * ψ (Y p) := by
    funext ⟨k, i⟩
    cases k with
    | inl k =>
      show w ⟨k, i⟩ = w ⟨k, c k⟩ * ψ ⟨_, hr k i⟩
      exact (mul_div_cancel₀ _ (hc k)).symm.trans (congrArg _ (hrv k i).symm)
    | inr k =>
      show ψ _ = 1 * ψ _
      rw [one_mul]
      rfl
  refine ⟨z, ⟨?_, ?_⟩, by funext ⟨k, i⟩; rfl⟩
  · intro k
    cases k with
    | inl k => exact ⟨c k, hc k⟩
    | inr k =>
      refine ⟨e k, ?_⟩
      have h1 : (⟨_, hq k (e k)⟩ : V) = 1 := Subtype.ext (div_self (he k))
      show ψ ⟨_, hq k (e k)⟩ ≠ 0
      rw [h1, map_one]
      exact one_ne_zero
  · obtain ⟨S, hS, hspan⟩ := GroundTheory.Heights₂.Heights.CoordinateConeArithVar.isMultiHomogIdeal (joinVec y b)
    have hle : mCoordIdeal (joinVec y b) ≤ RingHom.ker (aeval z : MRing (joinIdx ι₁ ι₂) →ₐ[ℤ] L).toRingHom := by
      rw [hspan, Ideal.span_le]
      intro g hg
      obtain ⟨d, hd⟩ := hS g hg
      have hgP : g ∈ mCoordIdeal (joinVec y b) := hspan ▸ Ideal.subset_span hg
      have h0 : aeval (joinVec y b) g = 0 := aeval_eq_zero_of_mem hgP
      rw [hJ, aeval_scale hd] at h0
      have ht : ∏ k, t k ^ d k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (by
        cases k with
        | inl k => exact hyc k
        | inr k => exact he k)
      have h1 : aeval (fun p => (Y p : Ω)) g = 0 := (mul_eq_zero.mp h0).resolve_left ht
      have h2 : aeval Y g = 0 := by
        apply Subtype.val_injective
        have := comp_aeval_apply (R := ℤ) Y (V.subtype.toIntAlgHom) g
        exact this.trans h1
      have h3 : aeval (fun p => ψ (Y p)) g = 0 := by
        have h' : ψ (aeval Y g) = aeval (fun p => ψ (Y p)) g := comp_aeval_apply (R := ℤ) Y (ψ.toIntAlgHom) g
        rw [← h', h2, map_zero]
      show aeval z g = 0
      rw [hZ, aeval_scale hd, h3, mul_zero]
    exact fun f hf => hle hf
end GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
