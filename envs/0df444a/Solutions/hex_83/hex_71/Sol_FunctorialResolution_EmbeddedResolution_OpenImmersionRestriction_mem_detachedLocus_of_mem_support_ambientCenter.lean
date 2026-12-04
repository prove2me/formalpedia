-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction.mem_detachedLocus_of_mem_support_ambientCenter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:27:52.664159+00:00
-- url     : https://prove2.me/submissions/9068b81d-c84a-449e-b811-a3c1a85c27a6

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
import Theorems.hex_b0.hex_12.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_vanishingIdeal_image_comp_chartLevelStructureMorphism
import Theorems.hex_d3.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_agreeNear_ideal_vanishingIdeal_image_of_smooth
import Theorems.hex_5c.hex_c2.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_detachedComponents
import Theorems.hex_bf.hex_91.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_notMem_ambientCenter_support_of_isGenericPoint
import Theorems.hex_ab.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_smooth_structureMorphism
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_d8.hex_d9.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_chartLevelStructureMorphism_eq_structureMorphism
import Theorems.hex_b0.hex_e1.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_false_of_mem_support_center
import Theorems.hex_a2.hex_98.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_idealSheafGeometryHypotheses_vanishingIdealAssignment
import Theorems.hex_8c.hex_56.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_nonzeroOnComponents_ideal
import Theorems.hex_75.hex_9d.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_subset_detachedLocus_of_mem_detachedComponents
import Theorems.hex_1f.hex_ca.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_subset_support_of_agreeNear
import Theorems.hex_56.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_vanishingIdealAssignment_apply
import Theorems.hex_fb.hex_4a.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_isMaxOrderReduction_outputLevelData
import Theorems.hex_f9.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_isGenericPoint_image_of_isClosedEmbedding
import Theorems.hex_08.hex_60.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_dim
import Theorems.hex_97.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_isAdmissible
import Theorems.hex_01.hex_f4.Thm_FunctorialResolution_EmbeddedResolution_nonzeroOnComponents_iff
import Theorems.hex_be.hex_9f.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isClosedEmbedding_strictTransform__8f217041c380
import Theorems.hex_06.hex_f0.Thm_P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_isClosedEmbedding_strictTransform__cba4d61295ea
import Theorems.hex_00.hex_50.Thm_P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_strictTransform__notMem_support_of_mem_boundary_4ceead86483f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_dim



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
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t < (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).length)
    (y : ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransform t))
    (hy : ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base y ∈
      ((((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).ambientCenter t).support) :
        Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).schemeAt t))) :
    y ∈ (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).detachedLocus t := by
  classical
  have hqc : AlgebraicGeometry.QuasiCompact pY := inferInstance
  refine subset_detachedLocus_of_mem_detachedComponents
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)) t ?_ mem_irreducibleComponent
  rw [EmbeddedBlowupSequence.mem_detachedComponents]
  refine ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩
  by_contra hsub
  have hCmem : irreducibleComponent y ∈
      irreducibleComponents
        ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransform t) :=
    irreducibleComponent_mem_irreducibleComponents y
  have hCfr : irreducibleComponent y ∉
      (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).detachedComponents t := by
    intro hmem
    exact hsub
      (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).mem_detachedComponents t
        (irreducibleComponent y)).1 hmem).2
  have hCcl : IsClosed (irreducibleComponent y) :=
    isClosed_of_mem_irreducibleComponents _ hCmem
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hCmem.1 hCcl
  have hemb : Topology.IsClosedEmbedding
      ⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base :=
    (D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).isClosedEmbedding_strictTransformι t
  have himcl : IsClosed (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
      irreducibleComponent y) := hemb.isClosedMap _ hCcl
  have himirr : IsIrreducible
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
        irreducibleComponent y) := hCmem.1.image _ hemb.continuous.continuousOn
  have hgim : IsGenericPoint
      (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ξ)
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
        irreducibleComponent y) :=
    FunctorialResolution.EmbeddedResolution.isGenericPoint_image_of_isClosedEmbedding hemb hξ
  have hxi : ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ξ ∉
      ((((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).ambientCenter t).support) :
        Set ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).schemeAt t)) :=
    (D.toEmbeddedBlowupSequence
      (canonicalPrincipalization hres hrad)).notMem_ambientCenter_support_of_isGenericPoint t
      (irreducibleComponent y) hCmem hCfr ξ hξ
  have hagreeId : ∀ x ∈
        (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
          irreducibleComponent y),
      AgreeNear ((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).ideal t)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
              irreducibleComponent y, himcl⟩ :
            TopologicalSpace.Closeds
              ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).schemeAt t))) x := by
    intro x hx
    exact agreeNear_ideal_vanishingIdeal_image_of_smooth hres hB hrad D hsm t (le_of_lt ht)
      (irreducibleComponent y) hCmem himcl x hx
  have hsubsupp : (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
        irreducibleComponent y) ⊆
      ((((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).ideal t).support) :
        Set ↥((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).schemeAt t)) := by
    refine subset_support_of_agreeNear idealSheafGeometryHypotheses_vanishingIdealAssignment _ _ _ himcl ?_
    intro x hx
    rw [vanishingIdealAssignment_apply]
    exact hagreeId x hx
  have hnz : FunctorialResolution.EmbeddedResolution.NonzeroOnComponents
      ((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).ideal t) :=
    nonzeroOnComponents_ideal (principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad))
      D.nonzeroOnComponents_ker t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).schemeAt t),
      ¬ E ⊆ (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
        irreducibleComponent y) := by
    intro E hE hEsub
    exact (FunctorialResolution.EmbeddedResolution.nonzeroOnComponents_iff _).1 hnz E hE (hEsub.trans hsubsupp)
  have hdisj : Disjoint
      (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
        irreducibleComponent y)
      (⋃ E ∈ (principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).boundary t,
        (E.support :
          Set ↥((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).schemeAt t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ha
    obtain ⟨E, hE, haE⟩ := Set.mem_iUnion₂.mp ha
    exact strictTransformι_notMem_support_of_mem_boundary hres hB hrad D hsm t (le_of_lt ht) z E hE haE
  have hspec := (PrincipalizationRules.isMaxOrderReduction_outputLevelData (canonicalAlgorithmRules hres) hB
      (krullDimSucc D.ambient)).cert
      (markedTripleOrderOne k D.ambient D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (markedTripleOrderOne_isAdmissible k D.ambient D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker [] D.sncEmpty)
      (le_of_eq (markedTripleOrderOne_dim k D.ambient D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have hcert : FunctorialResolution.EmbeddedResolution.PrincipalizationCertificate
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).schemeAt t)
      (chartLevelStructureMorphism k Y pY D (canonicalPrincipalization hres hrad) t)
      ((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).ideal t) 1
      (⋃ E ∈ (principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).boundary t,
        (E.support :
          Set ↥((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).schemeAt t)))
      ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).ambientCenter t) := hspec
  have hp : AlgebraicGeometry.Smooth
      (chartLevelStructureMorphism k Y pY D (canonicalPrincipalization hres hrad) t) := by
    rw [chartLevelStructureMorphism_eq_structureMorphism]
    exact IdealBlowupSequence.smooth_structureMorphism
      (principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)) t (le_of_lt ht)
  exact false_of_mem_support_center
    (chartLevelStructureMorphism k Y pY D (canonicalPrincipalization hres hrad) t) hp
    ((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).ideal t)
    ((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).ambientCenter t)
    (⋃ E ∈ (principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).boundary t,
      (E.support :
        Set ↥((principalizationOfEmbedding k Y pY D (canonicalPrincipalization hres hrad)).schemeAt t)))
    hcert
    (⇑((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ''
      irreducibleComponent y)
    himcl himirr
    (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base ξ)
    (((D.toEmbeddedBlowupSequence (canonicalPrincipalization hres hrad)).strictTransformι t).base y)
    hgim ⟨y, mem_irreducibleComponent, rfl⟩
    (smooth_vanishingIdeal_image_comp_chartLevelStructureMorphism hres hB hrad D hsm t (le_of_lt ht)
      (irreducibleComponent y) hCmem himcl)
    hcomp hxi hdisj hagreeId hy
end FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction
