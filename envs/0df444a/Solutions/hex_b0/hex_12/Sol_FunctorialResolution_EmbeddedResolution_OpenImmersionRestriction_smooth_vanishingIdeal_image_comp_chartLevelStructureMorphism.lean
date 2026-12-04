-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction.smooth_vanishingIdeal_image_comp_chartLevelStructureMorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:25.560049+00:00
-- url     : https://prove2.me/submissions/cc11ee6c-9a46-43a8-93de-6beb3b88cffd

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_90.hex_0d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsOpenImmersion
import Definitions.hex_6d.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRule
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_20.hex_76.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_IrreducibleComponents
import Definitions.hex_3a.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_KernelFlatBaseChange
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_8a.hex_35.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_StrictTransformSmoothness
import Definitions.hex_47.hex_d6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_StrictTransformAvoidance
import Definitions.hex_75.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_ChartIsolation
import Definitions.hex_b3.hex_89.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_SmoothOrderOneCenters
import Definitions.hex_a0.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_RestrictionToOpens
import Definitions.hex_02.hex_71.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealHypotheses
import Definitions.hex_34.hex_96.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealGeometry
import Definitions.hex_f0.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealAssignment
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_5d.hex_0f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationConstruction
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_48.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IrreducibleComponentsAlongSequence
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_eb.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequenceBoundary
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_3e.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SmoothComponentsDisjoint
import Definitions.hex_81.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineResolutionConditions
import Definitions.hex_5e.hex_3e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineDetachedConditions
import Definitions.hex_a9.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GenericPointsAvoidCenter
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_7d.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedLocus
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_a4.hex_38.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_SmoothStrictTransformComponents
import Theorems.hex_cf.hex_09.Thm_P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_strictTransform__comp_chartLevelStructureMorphism_8de50f10838c
import Theorems.hex_39.hex_a6.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_isClopen_of_mem_irreducibleComponents_strictTransform
import Theorems.hex_a2.hex_ef.Thm_AlgebraicGeometry_Scheme_Hom_range_comp_base
import Theorems.hex_32.hex_64.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_30eea735de51a3be
import Theorems.hex_b1.hex_9f.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_locallyOfFiniteType_strictTransformToSpec
import Theorems.hex_62.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformToSpec_eq
import Theorems.hex_75.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_comp_of_iso_hom_eq
import Theorems.hex_1a.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_exists_iso_of_range_base_eq
import Theorems.hex_d7.hex_97.Thm_P2M_FunctorialResolution_EmbeddedResolution_range_base_subscheme__bd54f9e823e5
import Theorems.hex_8f.hex_7e.Thm_P2M_FunctorialResolution_EmbeddedResolution_smooth_subscheme__vanishingIdeal_comp_of_isClopen_a4bd6ba82aa6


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
open FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction
namespace FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction
theorem _root_.solution
    (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension)
    (hrad : SmoothSubschemeIdealIsRadical.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t ≤ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).length)
    (C : Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransform t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransform t))
    (hCcl : IsClosed
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base '' C, hCcl⟩ :
            TopologicalSpace.Closeds
              ↥((D.toEmbeddedBlowupSequence
                (canonicalPrincipalization hres hrad)).schemeAt t))).subschemeι ≫
        chartLevelStructureMorphism k Y pY D (canonicalPrincipalization hres hrad) t) := by
  have hclopen : IsClopen C :=
    isClopen_of_mem_irreducibleComponents_strictTransform hres hB hrad D hsm t ht hC
  have hsmq : AlgebraicGeometry.Smooth
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t ≫
        chartLevelStructureMorphism k Y pY D (canonicalPrincipalization hres hrad) t) :=
    smooth_strictTransformι_comp_chartLevelStructureMorphism hres hB hrad D hsm t ht
  have hPlevel : (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).schemeAtToSpec t
      = chartLevelStructureMorphism k Y pY D (canonicalPrincipalization hres hrad) t := rfl
  have hftq : AlgebraicGeometry.LocallyOfFiniteType
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t ≫
        chartLevelStructureMorphism k Y pY D (canonicalPrincipalization hres hrad) t) := by
    have h1 :=
      (D.toEmbeddedBlowupSequence
        (canonicalPrincipalization hres hrad)).locallyOfFiniteType_strictTransformToSpec t ht
    rw [FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformToSpec_eq, hPlevel] at h1
    exact h1
  have hsub := FunctorialResolution.EmbeddedResolution.smooth_subschemeι_vanishingIdeal_comp_of_isClopen
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t ≫
        chartLevelStructureMorphism k Y pY D (canonicalPrincipalization hres hrad) t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds
            ↥((D.toEmbeddedBlowupSequence
              (canonicalPrincipalization hres hrad)).strictTransform t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds
            ↥((D.toEmbeddedBlowupSequence
              (canonicalPrincipalization hres hrad)).schemeAt t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.toEmbeddedBlowupSequence
                  (canonicalPrincipalization hres hrad)).strictTransform t))).subschemeι ≫
          (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
                C, hCcl⟩ :
              TopologicalSpace.Closeds
                ↥((D.toEmbeddedBlowupSequence
                  (canonicalPrincipalization hres hrad)).schemeAt t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, FunctorialResolution.EmbeddedResolution.range_base_subschemeι,
      FunctorialResolution.EmbeddedResolution.range_base_subschemeι,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := FunctorialResolution.EmbeddedResolution.exists_iso_of_range_base_eq _ _ hrange
  exact smooth_comp_of_iso_hom_eq e _ _ _ _ he hsub
end FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction
