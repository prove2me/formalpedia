-- Prove2me | solution 1 for GlobalTheory.Cyc.FontW.exists_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:16.496204+00:00
-- url     : https://prove2.me/submissions/5f29fe99-06e3-4559-aa14-b97faaf7cbd5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_Cyc_TraceTilt_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.FontW
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (K : FinExt l) {G : Type} [Group G]
    [TopologicalSpace G] (ι : G →* GQ l) (hι : Topology.IsEmbedding ι) (hr : ι.range = Hinf K)
    (U : Set G) (hU : U ∈ 𝓝 1) :
    ∃ N : Subgroup G, N.Normal ∧ (N : Set G) ∈ 𝓝 1 ∧ (N : Set G) ⊆ U ∧
      ∃ S : Finset G, (∀ h, ∃! s, s ∈ S ∧ s⁻¹ * h ∈ N) ∧
        ∃ β, (∀ n ∈ N, AI.actWCb (ι n) β = β) ∧ ∑ s ∈ S, AI.actWCb (ι s) β = 1 := by
  classical
  rw [hι.isInducing.nhds_eq_comap, map_one] at hU ⊢
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨E, hfd, hN, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ_[l] (Om l) W).1 hW
  haveI : E.fixingSubgroup.FiniteIndex := by
    haveI := Subgroup.quotient_finite_of_isOpen E.fixingSubgroup E.fixingSubgroup_isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  have hEn : E.fixingSubgroup.Normal := by
    rw [← IntermediateField.restrictNormalHom_ker]; infer_instance
  let N : Subgroup G := E.fixingSubgroup.comap ι
  haveI : N.FiniteIndex := ⟨by
    rw [Subgroup.index_comap]
    exact (inferInstance : (E.fixingSubgroup.subgroupOf ι.range).FiniteIndex).index_ne_zero⟩
  letI : Fintype (G ⧸ N) := Fintype.ofFinite _
  let S : Finset G := Finset.univ.image (fun q : G ⧸ N => q.out)
  have hS : ∀ h, ∃! s, s ∈ S ∧ s⁻¹ * h ∈ N := by
    intro h
    have key : ∀ q : G ⧸ N, q.out⁻¹ * h ∈ N ↔ q = (h : G ⧸ N) := by
      intro q
      conv_rhs => rw [← q.out_eq']
      rw [QuotientGroup.eq]
    refine ⟨(h : G ⧸ N).out, ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, (key _).2 rfl⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
    rw [(key q).1 hs']
  have hsup : (Kinf K ⊔ E).fixingSubgroup = Hinf K ⊓ E.fixingSubgroup :=
    IntermediateField.fixingSubgroup_sup
  have hH : ∀ g, ι g ∈ Hinf K := fun g => hr ▸ ⟨g, rfl⟩
  obtain ⟨β, hβ, hsum⟩ := GlobalTheory.Cyc.TraceTilt.main l P AI K (Kinf K ⊔ E) (S.image ι) le_sup_left
    (fun h hh => by
      have : Kinf K ⊔ E ≤ (Kinf K ⊔ E).comap (h : Om l →ₐ[ℚ_[l]] Om l) := by
        refine sup_le (fun x hx => ?_) (fun x hx => ?_)
        · have h1 : h x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh x hx
          change h x ∈ Kinf K ⊔ E
          rw [h1]; exact (le_sup_left : Kinf K ≤ Kinf K ⊔ E) hx
        · change h x ∈ Kinf K ⊔ E
          have h1 := AlgEquiv.restrictNormal_commutes h E ⟨x, hx⟩
          have h2 : h x ∈ E := by
            have : h x = (h.restrictNormal E ⟨x, hx⟩ : E) := h1.symm
            rw [this]; exact Subtype.property _
          exact (le_sup_right : E ≤ Kinf K ⊔ E) h2
      exact fun x hx => this hx)
    (fun s hs => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs
      exact hH t)
    (fun h hh => by
      rw [← hr] at hh
      obtain ⟨g, rfl⟩ := hh
      obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := hS g
      refine ⟨ι s, ⟨Finset.mem_image_of_mem _ hs, ?_⟩, ?_⟩
      · rw [hsup, ← map_inv, ← map_mul]; exact ⟨hH _, hs'⟩
      · rintro _ ⟨ht, ht'⟩
        obtain ⟨t, ht0, rfl⟩ := Finset.mem_image.1 ht
        rw [hsup, ← map_inv, ← map_mul] at ht'
        rw [hu t ⟨ht0, ht'.2⟩])
  refine ⟨N, hEn.comap ι, ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen.mem_nhds (one_mem _), subset_rfl⟩,
    fun g hg => hWU (hE hg), S, hS, β, fun n hn => hβ _ (hsup ▸ ⟨hH n, hn⟩), ?_⟩
  rw [Finset.sum_image fun _ _ _ _ h => hι.injective h] at hsum
  exact hsum
end GlobalTheory.Cyc.FontW
