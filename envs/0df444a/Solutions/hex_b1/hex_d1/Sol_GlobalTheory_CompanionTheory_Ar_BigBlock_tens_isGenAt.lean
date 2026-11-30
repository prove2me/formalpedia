-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BigBlock.tens_isGenAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:14:15.808539+00:00
-- url     : https://prove2.me/submissions/1a5497b6-e4ae-4332-b832-93fc9a414f57

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_57.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundleStatement
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_e2.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueLatOfChartBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_ef.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionSum
import Theorems.hex_34.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_unitAt_div_of_span_eq
import Theorems.hex_1f.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_zpow_mem_regAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BigBlock
namespace GlobalTheory.CompanionTheory.Ar.BigBlock
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (I : Type) [Fintype I] (Λ : I → Lat ξ Ω) (a : I → ℤ) (p : Cpt ξ) (t : I → Ω), (∀ i, (Λ i).IsGenAt p (t i)) → (Lat.tens Λ a).IsGenAt p (∏ i, t i ^ a i) := by
  intro X Ω _ ξ I _ Λ a p t ht
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht i).1, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro x ⟨s', hs', rfl⟩
    have hu : ∀ i, unitAt ξ p (s' i / t i) := fun i =>
      unitAt_div_of_span_eq (hs' i).1 (ht i).1 ((hs' i).2.symm.trans (ht i).2)
    have hreg : ∏ i, (s' i / t i) ^ a i ∈ regAt ξ p := prod_mem fun i _ => zpow_mem_regAt (hu i) (a i)
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hreg⟩, ?_⟩
    show (∏ i, (s' i / t i) ^ a i) * ∏ i, t i ^ a i = ∏ i, s' i ^ a i
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_zpow, div_mul_cancel₀ _ (ht i).1]
  · refine Submodule.span_le.2 ?_
    rintro _ rfl
    exact Submodule.subset_span ⟨t, ht, rfl⟩
end GlobalTheory.CompanionTheory.Ar.BigBlock
