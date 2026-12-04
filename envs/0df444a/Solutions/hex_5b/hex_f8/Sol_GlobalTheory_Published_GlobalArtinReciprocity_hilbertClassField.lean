-- Prove2me | solution 1 for GlobalTheory.Published.GlobalArtinReciprocity.hilbertClassField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:29.631138+00:00
-- url     : https://prove2.me/submissions/3cb29d9a-a1d9-4296-ab0b-99ee00f448d6

import Mathlib
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlace
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlaces
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
import Definitions.hex_ef.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormNearNegOneAtRealPlaceStatement
import Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityCompStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Theorems.hex_e6.hex_23.Thm_GlobalTheory_HilbertFromArtin_art_sign_eq
import Theorems.hex_e6.hex_62.Thm_GlobalTheory_HilbertFromArtin_classHom_surjective
import Theorems.hex_91.hex_19.Thm_GlobalTheory_HilbertFromArtin_mem_ine_iff
import Theorems.hex_97.hex_2e.Thm_GlobalTheory_HilbertFromArtin_mem_hilbertSubgroup
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_HeckeGal_toAb_surjective
import Theorems.hex_db.hex_15.Thm_GlobalTheory_IdeleClass_classHom_eq_one_of_mem_unitIdl
import Theorems.hex_54.hex_3f.Thm_GlobalTheory_IdeleClass_classHom_localIdele_unif
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_IdeleClass_diagUnits_range_le_ker
import Theorems.hex_a9.hex_54.Thm_GlobalTheory_IdeleClass_infConn_le_unitIdl
import Theorems.hex_4a.hex_79.Thm_GlobalTheory_IdeleClass_localIdele_mem_unitIdl
import Theorems.hex_b3.hex_b0.Thm_GlobalTheory_IdeleClass_unitIdl_le_ker
import Theorems.hex_ad.hex_ee.Thm_GlobalTheory_Mem_UnitOpen_isOpen_unitIdl
import Theorems.hex_03.hex_0e.Thm_GlobalTheory_inertiaEl_eq_one_or_liesAbove
import Theorems.hex_9e.hex_5c.Thm_ReciprocityTheory_Neutral_Bridge_HCF_mem_inertia_map_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.NormCompat Neutral.HilbertClassField
open GlobalTheory.HilbertFromArtin
namespace GlobalTheory.Published.GlobalArtinReciprocity
theorem _root_.solution :
    GlobalTheory.Published.GlobalArtinReciprocity → Neutral.HilbertClassField.Statement := by
  intro H E Ω _ _ _ _ _
  obtain ⟨art, ha⟩ := H E Ω
  let cl := GlobalTheory.Mem.UnitIndex.classHom E
  have hclo : IsOpen (cl.ker : Set (Ideles E)) :=
    Subgroup.isOpen_mono (GlobalTheory.IdeleClass.unitIdl_le_ker E) GlobalTheory.Mem.UnitOpen.isOpen_unitIdl
  have hker : art.ker ≤ cl.ker := by
    rw [ha.ker]
    exact Subgroup.topologicalClosure_minimal _ (sup_le (GlobalTheory.IdeleClass.diagUnits_range_le_ker E)
      ((GlobalTheory.IdeleClass.infConn_le_unitIdl E).trans (GlobalTheory.IdeleClass.unitIdl_le_ker E)))
      (Subgroup.isClosed_of_isOpen _ hclo)
  let ρ := art.liftOfSurjective ha.quot.surjective ⟨cl, hker⟩
  have hρ : ∀ x, ρ (art x) = cl x := fun x => art.liftOfRightInverse_comp_apply _ _ ⟨cl, hker⟩ x
  have hρo : IsOpen (ρ.ker : Set (Gab E Ω)) := by
    rw [← ha.quot.isQuotientMap.isOpen_preimage]
    convert hclo using 1
    ext x
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, MonoidHom.mem_ker, hρ, MonoidHom.mem_ker]
  let ψ : (Ω ≃ₐ[E] Ω) →* ClassGroup (𝓞 E) := ρ.comp (GlobalTheory.HeckeGal.toAb E Ω)
  have hlies : ∀ (v : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), LiesAbove A v → IsPlaceOver A v :=
    fun v A h x => by rw [← h x, A.mem_nonunits_iff]
  have hk : ∀ σ, σ ∈ (ψ⁻¹).ker ↔ ρ (GlobalTheory.HeckeGal.toAb E Ω σ) = 1 := fun σ => by
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
    rfl
  refine ⟨ψ⁻¹, fun b => ?_, le_antisymm (fun σ hσ => ?_) ?_, fun v A φ hv hφ => ?_⟩
  · obtain ⟨x, hx⟩ := classHom_surjective (E := E) b⁻¹
    obtain ⟨σ, hσ⟩ := toAb_surjective (art x)
    refine ⟨σ, ?_⟩
    rw [MonoidHom.inv_apply, inv_eq_iff_eq_inv, ← hx, MonoidHom.comp_apply, hσ, hρ]
  · obtain ⟨x, hx⟩ := ha.quot.surjective (GlobalTheory.HeckeGal.toAb E Ω σ)
    refine mem_hilbertSubgroup ha σ x hx ?_
    rw [hk, ← hx, hρ] at hσ
    exact hσ
  · have ho : IsOpen ((ψ⁻¹).ker : Set (Ω ≃ₐ[E] Ω)) := by
      convert hρo.preimage (QuotientGroup.continuous_mk (N := (commutator (G E Ω)).topologicalClosure)) using 1
      exact Set.ext hk
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (Subgroup.isClosed_of_isOpen _ ho)
    rintro g ((hg | ⟨A, hg⟩) | ⟨j, hg⟩)
    · exact Abelianization.commutator_subset_ker _ hg
    · have hg' := (ReciprocityTheory.Neutral.Bridge.HCF.mem_inertia_map_iff E A g).1 hg
      rcases GlobalTheory.inertiaEl_eq_one_or_liesAbove E Ω A g hg' with rfl | ⟨v, hv⟩
      · exact one_mem _
      obtain ⟨x, hu, hx⟩ := (ha.ine v A (hlies v A hv) _).2 ⟨g, (mem_ine_iff A g).1 hg, rfl⟩
      rw [SetLike.mem_coe, hk, ← hx, hρ]
      exact GlobalTheory.IdeleClass.classHom_eq_one_of_mem_unitIdl E (GlobalTheory.IdeleClass.localIdele_mem_unitIdl E v x hu)
    · rw [SetLike.mem_coe, hk, ← art_sign_eq ha j g hg, hρ]
      exact GlobalTheory.IdeleClass.classHom_eq_one_of_mem_unitIdl E fun v =>
        map_one (Valued.v : Valuation (v.adicCompletion E) _)
  · have hF : IsFrob (F := E) A (normV v) φ := ⟨hφ.1, fun x hx => by
      rw [← A.mem_nonunits_iff]
      exact hφ.2 x ((A.valuation_le_one_iff x).1 hx)⟩
    obtain ⟨x, hxu, hx⟩ := (ha.frob v A (hlies v A hv) (GlobalTheory.HeckeGal.toAb E Ω φ⁻¹)).2 ⟨φ, hF, rfl⟩
    rw [MonoidHom.inv_apply, ← map_inv]
    show ρ (GlobalTheory.HeckeGal.toAb E Ω φ⁻¹) = _
    rw [← hx, hρ]
    exact GlobalTheory.IdeleClass.classHom_localIdele_unif E v x hxu
end GlobalTheory.Published.GlobalArtinReciprocity
