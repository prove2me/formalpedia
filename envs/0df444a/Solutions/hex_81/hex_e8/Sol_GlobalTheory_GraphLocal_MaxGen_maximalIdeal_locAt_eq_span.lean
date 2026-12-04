-- Prove2me | solution 1 for GlobalTheory.GraphLocal.MaxGen.maximalIdeal_locAt_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:52:35.872923+00:00
-- url     : https://prove2.me/submissions/863700dc-b10b-40b5-97da-729e6be9223a

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan
import Theorems.hex_8d.hex_bb.Thm_GlobalTheory_GraphLocal_MaxGen_map_eq_zero_of_gens
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_FieldPair_Dominates_trans
import Theorems.hex_88.hex_6f.Thm_GlobalTheory_FieldPair_Place_ord_irreducible
import Theorems.hex_35.hex_cc.Thm_GlobalTheory_GraphLocal_exists_mul_toQ
import Theorems.hex_96.hex_66.Thm_GlobalTheory_GraphLocal_isLocalRing_locAt
import Theorems.hex_cd.hex_4e.Thm_GlobalTheory_GraphLocal_isUnit_toQ
import Theorems.hex_97.hex_14.Thm_GlobalTheory_GraphLocal_isUnit_toQ_iff
import Theorems.hex_89.hex_23.Thm_GlobalTheory_GraphLocal_toQ_mem_maximalIdeal_iff
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GraphLocal GlobalTheory.GraphLocal.MaxGen
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']
variable {κ : Type} [Field κ] [Algebra ℂ κ]
namespace GlobalTheory.GraphLocal.MaxGen
theorem _root_.solution : ∀ {K κ κ' L : Type} [Field K] [Field κ] [Field κ'] [Field L] [Algebra ℂ K] [Algebra ℂ κ] [Algebra ℂ κ']
    [Algebra (K ⊗[ℂ] κ') L] [IsFractionRing (K ⊗[ℂ] κ') L]
    (k : ℕ) (R : Subring K) (π : R →+* κ) (ρ : κ →ₐ[ℂ] κ') (E : Place (algebraMap ℂ K))
    (hER : E.Contains R) (t : E.ring) (zR : Fin k → R)
    (𝔭 : Ideal (tens (κ' := κ') (placeAlg E))) [𝔭.IsPrime],
  (∃ O' : Subring κ', IsLocModel (algebraMap ℂ κ') O') →
  (∀ a (h : algebraMap ℂ K a ∈ R), π ⟨algebraMap ℂ K a, h⟩ = algebraMap ℂ κ a) →
  (∀ a, algebraMap ℂ K a ∈ R) → (∀ f : κ, ∃ a b : R, π b ≠ 0 ∧ f * π b = π a) →
  (∀ r : R, (r : K) ≠ 0 → (π r = 0 ↔ 0 < E.ord r)) →
  Irreducible t → TrBasis (algebraMap ℂ κ) (fun i => π (zR i)) →
  𝔭 ∈ (graphIdeal E R π ρ).minimalPrimes →
  letI := isLocalRing_locAt (L := L) 𝔭 (IsFractionRing.injective (K ⊗[ℂ] κ') L)
  IsLocalRing.maximalIdeal (locAt (L := L) 𝔭) =
    Ideal.span (Set.range fun i => toQ 𝔭 (gens E R π ρ hER t zR i)) := by
  intro K κ κ' L _ _ _ _ _ iκ _ _ _ k R π ρ E hER t zR 𝔭 _ _ hπc hRc hfr hker ht hz h𝔭
  have hinj := IsFractionRing.injective (K ⊗[ℂ] κ') L
  letI := isLocalRing_locAt (L := L) 𝔭 hinj
  have hz' : IsTranscendenceBasis ℂ fun i => π (zR i) := by
    have e : (algebraMap ℂ κ).toAlgebra = iκ := Algebra.algebra_ext _ _ fun _ => rfl
    unfold TrBasis at hz
    rw [e] at hz
    exact hz
  set J : Ideal (locAt (L := L) 𝔭) :=
    Ideal.span (Set.range fun i => toQ 𝔭 (gens E R π ρ hER t zR i)) with hJ
  have hle : J ≤ IsLocalRing.maximalIdeal (locAt (L := L) 𝔭) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine (toQ_mem_maximalIdeal_iff 𝔭 hinj).2 (h𝔭.1.2 (Ideal.subset_span ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Or.inl ⟨t, by rw [E.ord_irreducible ht]; exact one_pos, rfl⟩
    · exact Or.inr ⟨zR i, rfl⟩
  have hne : J ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (h ▸ hle))
  haveI : Nontrivial (locAt (L := L) 𝔭 ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hne
  haveI : IsLocalRing (locAt (L := L) 𝔭 ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have key := map_eq_zero_of_gens R π ρ E hER t zR 𝔭 hπc hRc hfr hker ht hz' h𝔭
    ((Ideal.Quotient.mk J).comp (toQ 𝔭))
    (fun b => (isUnit_map_iff (Ideal.Quotient.mk J) _).trans (isUnit_toQ_iff 𝔭 hinj))
    (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
  refine le_antisymm (fun x hx => ?_) hle
  obtain ⟨a, s, hs, e⟩ := exists_mul_toQ 𝔭 x
  have ha : a ∈ 𝔭 := (toQ_mem_maximalIdeal_iff 𝔭 hinj).1 (e ▸ Ideal.mul_mem_right _ _ hx)
  have haJ : toQ (L := L) 𝔭 a ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 (key a ha)
  rw [← e] at haJ
  exact (Ideal.mul_unit_mem_iff_mem J (isUnit_toQ 𝔭 hinj hs)).1 haJ
end GlobalTheory.GraphLocal.MaxGen
