-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.affineDetachedComponentsNotInBoundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:23:23.5041+00:00
-- url     : https://prove2.me/submissions/1000c5a7-c8a6-4e55-96d5-8fc83115805b

import Mathlib
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_47.hex_d6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_StrictTransformAvoidance
import Definitions.hex_75.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_ChartIsolation
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_81.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineResolutionConditions
import Definitions.hex_a9.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GenericPointsAvoidCenter
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_5f.hex_cf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedComponents
import Theorems.hex_75.hex_8a.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_of_isIrreducible_subset_sUnion
import Theorems.hex_38.hex_15.Thm_FunctorialResolution_EmbeddedResolution_isIrreducible_preimage_of_isClosedEmbedding
import Theorems.hex_05.hex_e0.Thm_FunctorialResolution_EmbeddedResolution_discardedComponents_subset_irreducibleComponents
import Theorems.hex_c1.hex_42.Thm_P2M_FunctorialResolution_EmbeddedResolution_isClosedEmbedding_discarded__3734af6d88bc
import Theorems.hex_96.hex_40.Thm_P2M_FunctorialResolution_EmbeddedResolution_range_discarded__eq_sUnion_discardedComponents_5a41a52f0d35
import Theorems.hex_7a.hex_78.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_noetherianSpace_strictTransform_of_isNoetherian
import Theorems.hex_0c.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_isNoetherian_schemeAt_toEmbeddedBlowupSequence
import Theorems.hex_71.hex_7d.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_not_avoidsCenters_of_mem_boundary_support
import Theorems.hex_74.hex_f9.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_avoidsCenters_strictTransform__of_isGenericPoint_d2d275baf1a9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (A : PrincipalizationAlgorithm.{u})
    (hemb : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsm : AffineSpaceIsSmooth.{u}) :
    AffineDetachedComponentsNotInBoundary A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _ i hi j hj C hC hsubset
  have hle : i ≤ (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).ambientLength := le_of_lt hi
  have hNoeth : TopologicalSpace.NoetherianSpace
      ↥((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransform i) :=
    EmbeddedBlowupSequence.noetherianSpace_strictTransform_of_isNoetherian ((affineSpaceEmbeddingDatum hemb hsnc hsm k Y pY).toEmbeddedBlowupSequence A)
      (OpenImmersionRestriction.isNoetherian_schemeAt_toEmbeddedBlowupSequence (affineSpaceEmbeddingDatum hemb hsnc hsm k Y pY) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base :=
    isClosedEmbedding_discardedι A hemb hsnc hsm k Y pY i
  have hrange : Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base =
      ⋃₀ ((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedComponents i) :=
    range_discardedι_eq_sUnion_discardedComponents A hemb hsnc hsm k Y pY i hi
  have hsubComp : (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedComponents i ⊆
      irreducibleComponents ↥((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransform i) :=
    discardedComponents_subset_irreducibleComponents A hemb hsnc hsm k Y pY i
  have hfin : ((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedComponents i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset hsubComp
  have hCirr : IsIrreducible C := hC.1
  have himgIrr :
      IsIrreducible (⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base '' C) :=
    hCirr.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, hC₀mem, hC₀sub⟩ :=
    exists_mem_of_isIrreducible_subset_sUnion himgIrr hfin
      (fun Z hZ => isClosed_of_mem_irreducibleComponents _ (hsubComp hZ))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have hC₀ic : C₀ ∈ irreducibleComponents
      ↥((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransform i) := hsubComp hC₀mem
  have hC₀range :
      C₀ ⊆ Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem hC₀mem
  have hpre : IsIrreducible
      (⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base ⁻¹' C₀) :=
    isIrreducible_preimage_of_isClosedEmbedding hfemb hC₀range hC₀ic.1
  have hCsub : C ⊆ ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base ⁻¹' C₀ :=
    fun z hz => hC₀sub ⟨z, hz, rfl⟩
  have hCeq : ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre hCsub
  have himg : ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base '' C = C₀ := by
    refine Set.Subset.antisymm hC₀sub ?_
    intro z hz
    obtain ⟨w, rfl⟩ := hC₀range hz
    exact ⟨w, hCeq hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC₀ic.1 (isClosed_of_mem_irreducibleComponents _ hC₀ic)
  have hξmem : ξ ∈ ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base '' C := by
    rw [himg]
    exact hξ.mem
  obtain ⟨w, hwC, hw⟩ := hξmem
  have hmem : ((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformι i).base ξ ∈
      ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i ≫
        (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformι i).base '' C := by
    refine ⟨w, hwC, ?_⟩
    show ((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformι i).base
        (((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base w) =
      ((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformι i).base ξ
    rw [hw]
  have hx := hsubset hmem
  have hclear := EmbeddedBlowupSequence.avoidsCenters_strictTransformι_of_isGenericPoint
    ((affineSpaceEmbeddingDatum hemb hsnc hsm k Y pY).toEmbeddedBlowupSequence A)
    (OpenImmersionRestriction.isNoetherian_schemeAt_toEmbeddedBlowupSequence (affineSpaceEmbeddingDatum hemb hsnc hsm k Y pY) A) i hle
    C₀ hC₀ic ξ hξ
  exact OpenImmersionRestriction.not_avoidsCenters_of_mem_boundary_support (affineSpaceEmbeddingDatum hemb hsnc hsm k Y pY) A i hle
    (((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).boundary i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx hclear
end FunctorialResolution.EmbeddedResolution
