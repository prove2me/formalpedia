-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.divisorReductionHypotheses_canonicalAlgorithmRules
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:39:16.705319+00:00
-- url     : https://prove2.me/submissions/f99fae9b-2129-47fd-be89-66d753e7be8d

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_a8.hex_0c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_KernelSupport
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_a0.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionHypotheses
import Definitions.hex_ed.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothPullbackCompatibility
import Definitions.hex_40.hex_ed.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ContainedComponentsIdeal
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_EmptyOrderLocus
import Definitions.hex_84.hex_56.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_FieldBaseChangeCompatibility
import Definitions.hex_50.hex_7e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_OrderLocusFieldBaseChange
import Definitions.hex_e9.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorRestrictionFieldBaseChange
import Definitions.hex_0a.hex_7e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_RestrictedBaseChangeComparison
import Definitions.hex_aa.hex_c5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ContainedComponentsFieldBaseChange
import Definitions.hex_71.hex_92.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryFieldBaseChange
import Definitions.hex_b0.hex_28.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_BalancedDivisorReduction
import Definitions.hex_c6.hex_d7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_InducedSubschemePullback
import Definitions.hex_b3.hex_58.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_EmptyPulledBackCenter
import Definitions.hex_24.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientEmbeddingCompatibility
import Definitions.hex_e2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_PrependedAmbientSequence
import Definitions.hex_30.hex_57.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_PushedBlowupSequence
import Definitions.hex_01.hex_58.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_BoundaryComponentsInOrderLocus
import Definitions.hex_36.hex_9d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_NontrivialBoundaryReindexing
import Definitions.hex_11.hex_7a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ContainedComponentsSmoothPullback
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_df.hex_f0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionStepProperties
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_86.hex_c4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionProperties
import Definitions.hex_2a.hex_f4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerIdealFunctoriality
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_66.hex_39.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_BaseChangeMorphismProperties
import Definitions.hex_7a.hex_eb.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_KernelOfAmbientEmbedding
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_5d.hex_71.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderAlongBlowupSequence
import Definitions.hex_57.hex_0a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_OrderOffExceptionalDivisor
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_a8.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_DimensionNonincreasing
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_39.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_CanonicalDivisorReduction
import Theorems.hex_1c.hex_92.Thm_FunctorialResolution_EmbeddedResolution_DivisorReductionEmptyOrderLocus_divisorFamily_isPullbackSequenceOfBlowups_of_orderAtLeastLocus_empty
import Theorems.hex_ca.hex_bf.Thm_FunctorialResolution_EmbeddedResolution_DivisorReductionProperties_toDivisorReductionStepProperties
import Theorems.hex_27.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_DivisorReductionStepProperties_toDivisorReductionTerminationProperties
import Theorems.hex_5f.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_boundaryLocus_subset_preimage_otherBoundaryLocus
import Theorems.hex_dd.hex_de.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_boundaryLocus_subset_preimage_otherBoundaryLocus_succ
import Theorems.hex_9b.hex_fe.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_boundaryReindexingInvariance
import Theorems.hex_d1.hex_03.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_comap_lowerBoundaryAfterBlowup_sameNontrivialBoundary_of_eq_top
import Theorems.hex_fc.hex_f4.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_comap_lowerIdealAfterBlowup_eq_comap_lowerIdealWithoutBlowup
import Theorems.hex_89.hex_26.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_comap_ne_top_of_surjective
import Theorems.hex_6e.hex_1b.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_containedComponentsIdeal_pullbackAlong_of_smooth
import Theorems.hex_1a.hex_59.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_exists_smooth_surjective_to_restrictToBoundaryDivisor_baseChange
import Theorems.hex_ac.hex_98.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isOpen_preimage_support_containedComponentsIdeal
import Theorems.hex_35.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isPullback_subschemeMapOfComap
import Theorems.hex_80.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isSmoothDivisor_boundary_comap_isoObjZero
import Theorems.hex_25.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isSmoothDivisor_ker_embeddingIntoAmbient
import Theorems.hex_6b.hex_92.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isSmoothDivisor_ker_embeddingIntoAmbient_of_eq_top
import Theorems.hex_5e.hex_34.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ker_embeddingIntoAmbient_zero_eq_comap_blowupMorphism
import Theorems.hex_a2.hex_e9.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ker_embeddingIntoAmbient_zero_eq_comap_isoObjZero
import Theorems.hex_e4.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_lowerBoundaryAfterBlowup_fieldBaseChange
import Theorems.hex_e0.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_lowerBoundaryAfterBlowup_sameNontrivialBoundary_of_smooth
import Theorems.hex_b0.hex_f5.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_lowerBoundaryWithoutBlowup_baseChange_sameNontrivialBoundary
import Theorems.hex_5b.hex_6d.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_lowerIdealAfterBlowup_fieldBaseChange
import Theorems.hex_69.hex_97.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_lowerIdealAfterBlowup_pullbackAlong_of_smooth
import Theorems.hex_c0.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_one_le_mult_of_isAdmissible
import Theorems.hex_98.hex_48.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_orderAtLeastLocus_comap_of_smooth
import Theorems.hex_dd.hex_af.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_preimageSupportEqComponentsInOrderLocus_of_isAdmissible
import Theorems.hex_7a.hex_12.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_projectionToSpec_eq_comp_ambientMarkedSeq
import Theorems.hex_4c.hex_8a.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_projectionToSpec_eq_comp_prependedAmbientSeq
import Theorems.hex_89.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_smooth_of_isPullback
import Theorems.hex_a3.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_support_containedComponentsIdeal_subset_support_boundary
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_ea.hex_6c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_validOfSameNontrivialBoundary
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_dc.hex_7c.Thm_FunctorialResolution_EmbeddedResolution_comap_comap
import Theorems.hex_46.hex_81.Thm_FunctorialResolution_EmbeddedResolution_comap_fieldBaseChangeProjection_ne_top
import Theorems.hex_bc.hex_f2.Thm_FunctorialResolution_EmbeddedResolution_comap_ne_top_of_surjective
import Theorems.hex_f0.hex_e4.Thm_FunctorialResolution_EmbeddedResolution_containedComponentsIdeal_pullbackAlong_of_smooth
import Theorems.hex_34.hex_77.Thm_FunctorialResolution_EmbeddedResolution_containedComponentsIdeal_withBoundary_baseChange
import Theorems.hex_43.hex_8e.Thm_FunctorialResolution_EmbeddedResolution_divisorReductionProperties_of_blowupPreservesNoetherian
import Theorems.hex_cc.hex_b6.Thm_FunctorialResolution_EmbeddedResolution_exists_mul_pow_containedComponentsIdeal_eq_ideal
import Theorems.hex_57.hex_07.Thm_FunctorialResolution_EmbeddedResolution_flat_fieldBaseChangeProjection
import Theorems.hex_f1.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_isBlowupAlongIdealSheaf_id_containedComponentsIdeal
import Theorems.hex_b6.hex_42.Thm_FunctorialResolution_EmbeddedResolution_lowerIdealWithoutBlowup_withBoundary_baseChange
import Theorems.hex_c4.hex_b3.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_withBoundary_baseChange_eq_preimage
import Theorems.hex_13.hex_25.Thm_FunctorialResolution_EmbeddedResolution_orderAt_comap_eq_of_notMem_exceptionalIdeal
import Theorems.hex_41.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_support_ker_comp_subset_support_ker
import Theorems.hex_b9.hex_39.Thm_FunctorialResolution_EmbeddedResolution_surjective_fieldBaseChangeProjection
import Theorems.hex_1b.hex_76.Thm_P2M_FunctorialResolution_EmbeddedResolution_DivisorReduction_embeddingIntoAmbient_comp_projectionToBase_eq_comp_subscheme__896246f12547

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry
namespace FunctorialResolution.EmbeddedResolution
private theorem exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible →
    (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * DivisorReduction.containedComponentsIdeal T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, hJ⟩ := exists_mul_pow_containedComponentsIdeal_eq_ideal T hV j hj
  exact ⟨J, by rw [mul_comm]; exact hJ⟩
private theorem orderAtComapOffExceptionalLocus : OrderAtComapOffExceptionalLocus.{u} := by
  delta OrderAtComapOffExceptionalLocus
  exact fun T hT X' π Z hπ x' hx' A =>
    orderAt_comap_eq_of_notMem_exceptionalIdeal T hT Z X' π hπ x' hx' A
private theorem smoothPullbackCompatibility_of_divisorReductionTermination (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian) :
    DivisorReduction.SmoothPullbackCompatibility.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comap_ne_top_of_surjective
  · intro T hV Y q h inst hq m
    exact DivisorReduction.orderAtLeastLocus_comap_of_smooth T hV Y q h hq m
  · exact DivisorReduction.isPullback_subschemeMapOfComap
  · exact DivisorReduction.smooth_of_isPullback
  · exact DivisorReduction.lowerIdealAfterBlowup_pullbackAlong_of_smooth exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le isBlowupAlongIdealSheaf_id_containedComponentsIdeal
  · exact DivisorReduction.lowerBoundaryAfterBlowup_sameNontrivialBoundary_of_smooth exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le
      isBlowupAlongIdealSheaf_id_containedComponentsIdeal
  · exact DivisorReduction.containedComponentsIdeal_pullbackAlong_of_smooth hfacts
private theorem fieldBaseChangeCompatibility_of_divisorReductionTermination (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian) :
    FieldBaseChangeCompatibility.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact orderAtLeastLocus_withBoundary_baseChange_eq_preimage T hV K f E' m
  · exact flat_fieldBaseChangeProjection
  · exact surjective_fieldBaseChangeProjection
  · exact containedComponentsIdeal_withBoundary_baseChange hfacts MarkedIdealWithBoundary.validOfSameNontrivialBoundary
private theorem divisorRestrictionFieldBaseChange : DivisorReduction.DivisorRestrictionFieldBaseChange.{u} := by
  refine ⟨comap_comap, comap_fieldBaseChangeProjection_ne_top, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' hjE hD I₀ E₀ I₀' E₀' hI hE
    obtain ⟨E'', e, hs, hsu, h1, h2, h3, h4, h5, h6⟩ :=
      DivisorReduction.exists_smooth_surjective_to_restrictToBoundaryDivisor_baseChange T j hj K f E' hjE hD I₀ E₀ I₀' E₀' hI hE
    exact ⟨E'', e, hs, hsu, h1.symm, h2, h3, h4, h5, h6⟩
  · intro T K inst1 inst2 f E'
    exact lowerIdealWithoutBlowup_withBoundary_baseChange T K f E'
  · intro T j hj K inst1 inst2 f E' hBE htake hjE
    exact DivisorReduction.lowerBoundaryWithoutBlowup_baseChange_sameNontrivialBoundary T j hj K f E' hBE htake hjE
  · intro T hV hO j hj K inst1 inst2 f E' hBE hjE htake hV' hpre
    exact DivisorReduction.lowerIdealAfterBlowup_fieldBaseChange exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le isBlowupAlongIdealSheaf_id_containedComponentsIdeal T hV
      hO j hj K f E' hBE.symm hjE htake hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' hBE hjE htake hV' hpre
    exact DivisorReduction.lowerBoundaryAfterBlowup_fieldBaseChange exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le isBlowupAlongIdealSheaf_id_containedComponentsIdeal T hV hO
      j hj K f E' hBE.symm hjE htake hV' hpre
private theorem emptyPulledBackCenterCompatibility : DivisorReduction.EmptyPulledBackCenterCompatibility.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact DivisorReduction.comap_lowerIdealAfterBlowup_eq_comap_lowerIdealWithoutBlowup exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le
      isBlowupAlongIdealSheaf_id_containedComponentsIdeal T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact DivisorReduction.comap_lowerBoundaryAfterBlowup_sameNontrivialBoundary_of_eq_top exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le
      isBlowupAlongIdealSheaf_id_containedComponentsIdeal T hV j hj Y h htop
private theorem pushedBlowupSequenceProperties_canonicalAlgorithmRules (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    PushedBlowupSequenceProperties hres blowupPreservesNoetherian := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact DivisorReduction.isOpen_preimage_support_containedComponentsIdeal T j hj
      (DivisorReduction.preimageSupportEqComponentsInOrderLocus_of_isAdmissible T hV j hj)
  · intro T inst j hj s hpr hmk
    exact DivisorReduction.ker_embeddingIntoAmbient_zero_eq_comap_isoObjZero hres blowupPreservesNoetherian T j hj s hpr hmk
  · intro T inst j hj hb s hpr hmk
    exact DivisorReduction.ker_embeddingIntoAmbient_zero_eq_comap_blowupMorphism hres blowupPreservesNoetherian T j hj hb s hpr
      hmk
  · intro T hV j hj S
    exact DivisorReduction.isSmoothDivisor_boundary_comap_isoObjZero T hV j hj S
  · intro T inst j hj s hpr hmk t ht
    exact DivisorReduction.boundaryLocus_subset_preimage_otherBoundaryLocus hres blowupPreservesNoetherian T j hj s hpr
      hmk t ht
  · intro T inst j hj hb s hpr hmk t ht
    exact DivisorReduction.boundaryLocus_subset_preimage_otherBoundaryLocus_succ hres blowupPreservesNoetherian T j hj hb s
      hpr hmk t ht
  · intro T hV
    exact DivisorReduction.one_le_mult_of_isAdmissible T hV
  · intro T hV hOB hbal j hj hpre hlow inst s hpr hmk t ht
    exact DivisorReduction.isSmoothDivisor_ker_embeddingIntoAmbient_of_eq_top hres blowupPreservesNoetherian T hV
      hOB hbal j hj hpre hlow s hpr hmk t ht
  · intro T hV hOB hbal j hj hne hb hlow inst s hpr hmk t ht
    exact DivisorReduction.isSmoothDivisor_ker_embeddingIntoAmbient hres blowupPreservesNoetherian
      orderAtComapOffExceptionalLocus T hV hOB j hj hb hlow s hpr hmk
      (fun t _ => DivisorReduction.embeddingIntoAmbient_comp_projectionToBase_eq_comp_subschemeι hres
        blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
        (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t) t ht
  · intro T inst j hj s hpr hmk t
    exact DivisorReduction.projectionToSpec_eq_comp_ambientMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk t
  · intro T inst j hj hb s hpr hmk t
    exact DivisorReduction.projectionToSpec_eq_comp_prependedAmbientSeq hres blowupPreservesNoetherian T j hj hb s hpr hmk t
  · intro X Y f inst I
    exact support_ker_comp_subset_support_ker I.subschemeι f
  · intro T hV j hj
    exact DivisorReduction.support_containedComponentsIdeal_subset_support_boundary T j hj
private theorem divisorReductionStepProperties_canonicalAlgorithmRules (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    DivisorReductionStepProperties hres blowupPreservesNoetherian :=
  (divisorReductionProperties_of_blowupPreservesNoetherian hres blowupPreservesNoetherian).toDivisorReductionStepProperties
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    DivisorReduction.DivisorReductionHypotheses hres := by
  have hstepProps := divisorReductionStepProperties_canonicalAlgorithmRules hres
  have hfacts := hstepProps.toDivisorReductionTerminationProperties
  refine
    { trivial_of_coSupport_empty := ?_
      baseChange := smoothPullbackCompatibility_of_divisorReductionTermination hres hfacts
      smoothImpliesFlat := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      degenerateTransversal := emptyPulledBackCenterCompatibility
      fieldBaseChangeCompatibility := fieldBaseChangeCompatibility_of_divisorReductionTermination hres hfacts
      boundaryReindexingInvariance := DivisorReduction.boundaryReindexingInvariance
      fieldLower := divisorRestrictionFieldBaseChange
      divisorReduction := hstepProps
      pushedBlowupSequenceProperties := pushedBlowupSequenceProperties_canonicalAlgorithmRules hres }
  intro L j T hV hj Y q h inst hq E' hV' hne hempty B' hB'
  exact DivisorReductionEmptyOrderLocus.divisorFamily_isPullbackSequenceOfBlowups_of_orderAtLeastLocus_empty hres L j T hV hj Y q h hq E' hV'
    hne hempty B' hB'
end FunctorialResolution.EmbeddedResolution
