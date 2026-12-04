-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.affineDetachedSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:22.659675+00:00
-- url     : https://prove2.me/submissions/e6e2cdbc-978a-4392-8d72-849a96788394

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_6d.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothRegular
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_20.hex_76.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_IrreducibleComponents
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_47.hex_d6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_StrictTransformAvoidance
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_81.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineResolutionConditions
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_7d.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedLocus
import Definitions.hex_5e.hex_3e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineDetachedConditions
import Theorems.hex_d7.hex_97.Thm_P2M_FunctorialResolution_EmbeddedResolution_range_base_subscheme__bd54f9e823e5
import Theorems.hex_1a.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_exists_iso_of_range_base_eq
import Theorems.hex_bb.hex_33.Thm_FunctorialResolution_EmbeddedResolution_isNoetherian_ambientLevel_ofAffine
import Theorems.hex_a2.hex_ef.Thm_AlgebraicGeometry_Scheme_Hom_range_comp_base
import Theorems.hex_32.hex_64.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_30eea735de51a3be
import Theorems.hex_f0.hex_bd.Thm_AlgebraicGeometry_Scheme_IdealSheafData_mem_support_comap
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_f8.hex_92.Thm_FunctorialResolution_Blowup_exceptionalIdeal_eq_comap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_f5.hex_ab.Thm_FunctorialResolution_Blowup_strictTransformImmersion_eq
import Theorems.hex_63.hex_94.Thm_FunctorialResolution_Blowup_strictTransformOpens_eq
import Theorems.hex_3d.hex_0d.Thm_FunctorialResolution_Blowup_strictTransform_eq_ker
import Theorems.hex_b4.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_center
import Theorems.hex_9e.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_length
import Theorems.hex_aa.hex_43.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_tower
import Theorems.hex_4e.hex_04.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_coe_discardedLocusClosure
import Theorems.hex_c7.hex_35.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedIdeal_eq_vanishingIdeal
import Theorems.hex_66.hex_28.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedLocus_eq_sUnion_discardedComponents
import Theorems.hex_3f.hex_53.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_succ
import Theorems.hex_ea.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_zero
import Theorems.hex_62.hex_7c.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_image_discardedLocus_subset_support
import Theorems.hex_d2.hex_79.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_isClosed_discardedLocus
import Theorems.hex_a9.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_mem_discardedComponents_iff
import Theorems.hex_1f.hex_55.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_noetherianSpace_strictTransform_of_ambientLevel
import Theorems.hex_90.hex_c6.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_schemeAtToSpec_def
import Theorems.hex_7f.hex_47.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ
import Theorems.hex_7e.hex_90.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ_eq_strictTransform
import Theorems.hex_ec.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_zero
import Theorems.hex_ae.hex_12.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformToZero_succ
import Theorems.hex_cf.hex_2f.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformToZero_zero
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_ae.hex_62.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_blowupMorphism_succ
import Theorems.hex_b9.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_blowupMorphism_zero
import Theorems.hex_2b.hex_c6.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_center_succ
import Theorems.hex_9f.hex_aa.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_center_zero
import Theorems.hex_14.hex_6e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_isoObjZero
import Theorems.hex_8b.hex_37.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_length
import Theorems.hex_88.hex_9f.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_schemeAt_succ
import Theorems.hex_33.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_schemeAt_zero
import Theorems.hex_3d.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_blowupMorphism
import Theorems.hex_24.hex_76.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_boundary
import Theorems.hex_8e.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_center
import Theorems.hex_ce.hex_70.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_ideal
import Theorems.hex_42.hex_60.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_length
import Theorems.hex_f4.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_d9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toBlowupSequenceData
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_aa.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_avoidsCenters_succ_iff
import Theorems.hex_4a.hex_40.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_avoidsCenters_zero
import Theorems.hex_ec.hex_62.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_blowdownIterate_succ
import Theorems.hex_50.hex_34.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_blowdownIterate_zero
import Theorems.hex_0f.hex_45.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_succ
import Theorems.hex_a8.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_zero
import Theorems.hex_cf.hex_93.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_center
import Theorems.hex_3d.hex_71.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_length
import Theorems.hex_48.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_tower
import Theorems.hex_50.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_ambientCenterSupportCompl
import Theorems.hex_d5.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_strictTransformOffCenter
import Theorems.hex_02.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_succ
import Theorems.hex_ec.hex_88.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_zero
import Theorems.hex_4b.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformMapIterate_succ
import Theorems.hex_92.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformMapIterate_zero
import Theorems.hex_8e.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedResolutionRule_toAffineResolutionRule_apply
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_be.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_baseField
import Theorems.hex_e2.hex_52.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_dim
import Theorems.hex_01.hex_d8.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_ideal
import Theorems.hex_e3.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_mult
import Theorems.hex_62.hex_d2.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_scheme
import Theorems.hex_e8.hex_11.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_structureMorphism
import Theorems.hex_92.hex_58.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_not_image_irreducibleComponent_subset_boundary_support
import Theorems.hex_04.hex_57.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_principalizationOfEmbedding_ideal_zero_eq_vanishingIdeal
import Theorems.hex_35.hex_20.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_succ
import Theorems.hex_16.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_zero
import Theorems.hex_82.hex_04.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_maxOrderReduction
import Theorems.hex_d5.hex_52.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_orderReduction
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_7c.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_center
import Theorems.hex_a0.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_length
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_d6.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_irreducibleComponents_eq_of_stalk_isDomain
import Theorems.hex_a7.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_isIrreducible_preimage_of_isEmbedding
import Theorems.hex_c7.hex_91.Thm_FunctorialResolution_EmbeddedResolution_isOpen_sUnion_of_irreducibleComponents
import Theorems.hex_32.hex_4d.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_baseField
import Theorems.hex_8a.hex_f9.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_boundary
import Theorems.hex_08.hex_60.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_dim
import Theorems.hex_6d.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_ideal
import Theorems.hex_3d.hex_e9.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_mult
import Theorems.hex_a6.hex_f0.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_scheme
import Theorems.hex_1e.hex_2a.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_structureMorphism
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_15.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_mem_orderAtLeastLocus_one_iff
import Theorems.hex_92.hex_80.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_subset_of_le_ideal
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_69.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_smooth_isDomain_stalk
import Theorems.hex_d8.hex_2c.Thm_FunctorialResolution_EmbeddedResolution_smooth_isReduced
import Theorems.hex_7c.hex_26.Thm_FunctorialResolution_EmbeddedResolution_support_comap_eq
import Theorems.hex_31.hex_4c.Thm_FunctorialResolution_EmbeddedResolution_vanishesAlong_iff_le
import Theorems.hex_56.hex_83.Thm_P2M_AlgebraicGeometry_Scheme_Opens_isClosedImmersion___of_isClosed_0d81dabaa08f
import Theorems.hex_b6.hex_64.Thm_P2M_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransform__eq_subscheme__a25c28be5dce
import Theorems.hex_3b.hex_9b.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransform__eq_subscheme__367255c1349a
import Theorems.hex_a1.hex_7d.Thm_P2M_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_smooth_center_subscheme__2538ef76115a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.schemeAtToSpec_def
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformToZero_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformToZero_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.controlledTransform_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_blowupMorphism_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_blowupMorphism_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_center_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_center_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_isoObjZero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_schemeAt_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.avoidsCenters_succ_iff
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.avoidsCenters_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.blowdownIterate_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.blowdownIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.mem_ambientCenterSupportCompl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.mem_strictTransformOffCenter
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformMapIterate_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformMapIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedResolutionRule.toAffineResolutionRule_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_maxOrderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_orderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.coe_complOpensOfIsClosed
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.exceptionalIdeal_id
attribute [local simp] FunctorialResolution.EmbeddedResolution.intersectionIdeal_eq_iSup
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem mem_of_mem_support_vanishingIdeal {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2
private theorem mem_support_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (mem_orderAtLeastLocus_one_iff I x).mp
    (orderAtLeastLocus_subset_of_le_ideal h 1 ((mem_orderAtLeastLocus_one_iff J x).mpr hx))
private theorem mem_support_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2
private theorem mem_support_comap {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [support_comap_eq] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [support_comap_eq]
      exact hx
    exact h
private theorem exists_mem_list_subset_of_isIrreducible {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro hcl hsub
      have hsub' : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have hacl : IsClosed (g a) := hcl a (List.mem_cons.mpr (Or.inl rfl))
      have hUcl : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => hcl t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ hacl hUcl hsub' with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, hts⟩ := ih (fun t ht => hcl t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), hts⟩
private theorem quasiCompact_strictTransformImmersion {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (Blowup.strictTransformImmersion π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (Blowup.strictTransformImmersion π Z J) := by
    rw [Blowup.strictTransformImmersion_eq]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((Blowup.strictTransformImmersion π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _
private theorem mem_support_strictTransform {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (Blowup.strictTransformImmersion π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (Blowup.strictTransform π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [range_base_subschemeι]
    exact (mem_support_comap π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (mem_support_comap π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ Blowup.strictTransformOpens π Z J := by
    rw [Blowup.strictTransformOpens_eq]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(Blowup.strictTransformOpens π Z J).ι.base := by
    have hrι : Set.range ⇑(Blowup.strictTransformOpens π Z J).ι.base
        = ((Blowup.strictTransformOpens π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (Blowup.strictTransformOpens π Z J).range_ι
    rw [hrι]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(Blowup.strictTransformImmersion π Z J).base y' = x := by
    rw [Blowup.strictTransformImmersion_eq]
    show ⇑(J.comap π).subschemeι.base (⇑(Blowup.strictTransformOpens π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((Blowup.strictTransform π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [Blowup.strictTransform_eq_ker, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin
private theorem exceptionalIdeal_mul_weakTransform_succ {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : AffineSpacePrincipalizationData k Y pY) (j : ℕ)
    (hj : j < S.ambientLength) :
    Blowup.exceptionalIdeal (S.ambientBlowupMorphism j) (S.ambientCenter j) * principalizationSequenceIdeal S (j + 1)
      = (principalizationSequenceIdeal S j).comap (S.ambientBlowupMorphism j) :=
  S.principalizationSequence.ideal_succ j hj
private theorem weakTransform_le_ambientCenter {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : AffineSpacePrincipalizationData k Y pY) (j : ℕ)
    (hj : j < S.ambientLength) : principalizationSequenceIdeal S j ≤ S.ambientCenter j :=
  (vanishesAlong_iff_le _ _).mp (S.principalizationSequence.ideal_vanishes j hj)
private theorem boundary_succ_eq {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : AffineSpacePrincipalizationData k Y pY) (j : ℕ)
    (hj : j < S.ambientLength) :
    S.boundary (j + 1)
      = List.map (Blowup.strictTransform (S.ambientBlowupMorphism j) (S.ambientCenter j)) (S.boundary j)
        ++ [Blowup.exceptionalIdeal (S.ambientBlowupMorphism j) (S.ambientCenter j)] :=
  S.principalizationSequence.boundary_succ j hj
private theorem mem_range_strictTransformι_iff {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : AffineSpacePrincipalizationData k Y pY) (j : ℕ)
    (x : ↥(S.ambientLevel j)) :
    x ∈ Set.range ⇑(S.strictTransformι j).base ↔ x ∈ (S.strictTransformIdeal j).support := by
  have h : Set.range ⇑(S.strictTransformι j).base
      = (((S.strictTransformIdeal j).support : TopologicalSpace.Closeds ↥(S.ambientLevel j))
          : Set ↥(S.ambientLevel j)) := by
    rw [S.strictTransformι_eq_subschemeι j]
    exact range_base_subschemeι _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.strictTransformι j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.strictTransformIdeal j).support : TopologicalSpace.Closeds ↥(S.ambientLevel j))
        : Set ↥(S.ambientLevel j)) := hx
    rw [← h] at h2
    exact h2
private theorem support_weakTransform_subset_range_or_boundary {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : AffineSpacePrincipalizationData k Y pY)
    (hN : ∀ j ≤ S.ambientLength, AlgebraicGeometry.IsNoetherian (S.ambientLevel j))
    (hbase : ∀ x : ↥(S.ambientLevel 0), x ∈ (principalizationSequenceIdeal S 0).support →
      x ∈ Set.range ⇑(S.strictTransformι 0).base) :
    ∀ j ≤ S.ambientLength, ∀ x : ↥(S.ambientLevel j), x ∈ (principalizationSequenceIdeal S j).support →
      x ∈ Set.range ⇑(S.strictTransformι j).base ∨ ∃ E ∈ S.boundary j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have hjlt : j < S.ambientLength := hj
      have hNs : AlgebraicGeometry.IsNoetherian (S.ambientLevel (j + 1)) := hN (j + 1) hj
      have hNSs : TopologicalSpace.NoetherianSpace ↥(S.ambientLevel (j + 1)) := inferInstance
      have hxp : x ∈ (Blowup.exceptionalIdeal (S.ambientBlowupMorphism j) (S.ambientCenter j)
          * principalizationSequenceIdeal S (j + 1)).support :=
        (mem_support_mul (Blowup.exceptionalIdeal (S.ambientBlowupMorphism j) (S.ambientCenter j))
          (principalizationSequenceIdeal S (j + 1)) x).mpr (Or.inr hx)
      rw [exceptionalIdeal_mul_weakTransform_succ S j hjlt] at hxp
      have hx1 : ⇑(S.ambientBlowupMorphism j).base x ∈ (principalizationSequenceIdeal S j).support :=
        (mem_support_comap (S.ambientBlowupMorphism j) (principalizationSequenceIdeal S j) x).mp hxp
      by_cases hexc : x ∈ (Blowup.exceptionalIdeal (S.ambientBlowupMorphism j) (S.ambientCenter j)).support
      · have hmem1 : Blowup.exceptionalIdeal (S.ambientBlowupMorphism j) (S.ambientCenter j) ∈ S.boundary (j + 1) := by
          rw [boundary_succ_eq S j hjlt]
          simp
        exact Or.inr ⟨_, hmem1, hexc⟩
      · have hnc : ⇑(S.ambientBlowupMorphism j).base x ∉ (S.ambientCenter j).support := by
          intro hc
          apply hexc
          have h6 : x ∈ ((S.ambientCenter j).comap (S.ambientBlowupMorphism j)).support :=
            (mem_support_comap (S.ambientBlowupMorphism j) (S.ambientCenter j) x).mpr hc
          rw [Blowup.exceptionalIdeal_eq_comap]
          exact h6
        rcases ih (le_of_lt hjlt) (⇑(S.ambientBlowupMorphism j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.ambientBlowupMorphism j).base x ∈ (S.strictTransformIdeal j).support :=
            (mem_range_strictTransformι_iff S j _).mp hA
          have h2 := mem_support_strictTransform (S.ambientBlowupMorphism j) (S.ambientCenter j)
            (S.strictTransformIdeal j)
            (quasiCompact_strictTransformImmersion (S.ambientBlowupMorphism j) (S.ambientCenter j)
              (S.strictTransformIdeal j)) x h1 hnc
          refine (mem_range_strictTransformι_iff S (j + 1) x).mpr ?_
          rw [S.strictTransformIdeal_succ_eq_strictTransform j]
          exact h2
        · have hmem1 : Blowup.strictTransform (S.ambientBlowupMorphism j) (S.ambientCenter j) E
              ∈ S.boundary (j + 1) := by
            rw [boundary_succ_eq S j hjlt]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have hmem2 := mem_support_strictTransform (S.ambientBlowupMorphism j) (S.ambientCenter j) E
            (quasiCompact_strictTransformImmersion (S.ambientBlowupMorphism j) (S.ambientCenter j) E) x hxE hnc
          exact Or.inr ⟨_, hmem1, hmem2⟩
private theorem detachedClopenInCenter_of_isNoetherian_of_support {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : AffineSpacePrincipalizationData k Y pY)
    (hN : ∀ j ≤ S.ambientLength, AlgebraicGeometry.IsNoetherian (S.ambientLevel j))
    (hsupp : ∀ j ≤ S.ambientLength, ∀ x : ↥(S.ambientLevel j), x ∈ (principalizationSequenceIdeal S j).support →
      x ∈ Set.range ⇑(S.strictTransformι j).base ∨ ∃ E ∈ S.boundary j, x ∈ E.support)
    (hmk : ∀ j ≤ S.ambientLength, ∀ C ∈ irreducibleComponents ↥(S.strictTransform j), ∀ E ∈ S.boundary j,
      ¬ (⇑(S.strictTransformι j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.ambientLevel j)) : Set ↥(S.ambientLevel j)))) :
    S.DetachedClopenInCenter := by
  intro i hi
  have hNi : AlgebraicGeometry.IsNoetherian (S.ambientLevel i) := hN i hi.le
  have hNSi : TopologicalSpace.NoetherianSpace ↥(S.ambientLevel i) := inferInstance
  have hnoeth : TopologicalSpace.NoetherianSpace ↥(S.strictTransform i) :=
    S.noetherianSpace_strictTransform_of_ambientLevel i hNSi
  have hsmW : AlgebraicGeometry.Smooth
      ((S.ambientCenter i).subschemeι ≫ S.schemeAtToSpec i) := S.principalizationSequence.smooth_center_subschemeι i hi
  have hredW : AlgebraicGeometry.IsReduced (S.ambientCenter i).subscheme :=
    smooth_isReduced ((S.ambientCenter i).subschemeι ≫ S.schemeAtToSpec i) hsmW
  have hNW : TopologicalSpace.NoetherianSpace ↥(S.ambientCenter i).subscheme := inferInstance
  have hrangeA : Set.range ⇑(S.strictTransformι i).base
      = (((S.strictTransformIdeal i).support : TopologicalSpace.Closeds ↥(S.ambientLevel i))
          : Set ↥(S.ambientLevel i)) := by
    rw [S.strictTransformι_eq_subschemeι i]
    exact range_base_subschemeι _
  have hrangeC : Set.range ⇑((S.ambientCenter i).subschemeι).base
      = (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.ambientLevel i))
          : Set ↥(S.ambientLevel i)) :=
    range_base_subschemeι _
  have hdom : ∀ x : ↥(S.ambientCenter i).subscheme,
      IsDomain (((S.ambientCenter i).subscheme).presheaf.stalk x) := fun x =>
    smooth_isDomain_stalk ((S.ambientCenter i).subschemeι ≫ S.schemeAtToSpec i) hsmW x
  have hsubr : ⇑(S.strictTransformι i).base '' S.discardedLocus i
      ⊆ Set.range ⇑((S.ambientCenter i).subschemeι).base := by
    rw [hrangeC]
    exact S.image_discardedLocus_subset_support i
  have hRcl : IsClosed (Set.range ⇑(S.strictTransformι i).base ∪
      ⋃ E ∈ S.boundary i,
        ((E.support : TopologicalSpace.Closeds ↥(S.ambientLevel i)) : Set ↥(S.ambientLevel i))) := by
    refine IsClosed.union ?_ ?_
    · rw [hrangeA]
      exact ((S.strictTransformIdeal i).support).2
    · exact Set.Finite.isClosed_biUnion (S.boundary i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.discardedComponents i,
      ⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.strictTransformι i).base '' C)
        ∈ irreducibleComponents ↥(S.ambientCenter i).subscheme := by
    intro C hC
    obtain ⟨hCcomp, hCsub⟩ := (S.mem_discardedComponents_iff i C).mp hC
    have himg : IsIrreducible (⇑(S.strictTransformι i).base '' C) :=
      hCcomp.1.image _ ((S.strictTransformι i).continuous).continuousOn
    have hsubrC : ⇑(S.strictTransformι i).base '' C
        ⊆ Set.range ⇑((S.ambientCenter i).subschemeι).base := by
      rw [hrangeC]
      exact hCsub
    refine ⟨isIrreducible_preimage_of_isEmbedding
      ((S.ambientCenter i).subschemeι.isEmbedding) himg hsubrC, ?_⟩
    intro s hs hKle
    have hcimg : ⇑((S.ambientCenter i).subschemeι).base ''
        (⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.strictTransformι i).base '' C))
        = ⇑(S.strictTransformι i).base '' C := Set.image_preimage_eq_of_subset hsubrC
    have hFirr : IsIrreducible (closure (⇑((S.ambientCenter i).subschemeι).base '' s)) :=
      (hs.image _ (((S.ambientCenter i).subschemeι).continuous).continuousOn).closure
    have hCsubF : ⇑(S.strictTransformι i).base '' C
        ⊆ closure (⇑((S.ambientCenter i).subschemeι).base '' s) := by
      rw [← hcimg]
      exact (Set.image_mono hKle).trans subset_closure
    have hcsI : ⇑((S.ambientCenter i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.strictTransformι i).base ∪
          ⋃ E ∈ S.boundary i,
            ((E.support : TopologicalSpace.Closeds ↥(S.ambientLevel i)) : Set ↥(S.ambientLevel i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.ambientCenter i).subschemeι).base w ∈ (S.ambientCenter i).support := by
        have h0 : ⇑((S.ambientCenter i).subschemeι).base w
            ∈ (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.ambientLevel i))
                : Set ↥(S.ambientLevel i)) := by
          rw [← hrangeC]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.ambientCenter i).subschemeι).base w ∈ (principalizationSequenceIdeal S i).support :=
        mem_support_of_le (weakTransform_le_ambientCenter S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have hFsub : closure (⇑((S.ambientCenter i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.strictTransformι i).base ∪
          ⋃ E ∈ S.boundary i,
            ((E.support : TopologicalSpace.Closeds ↥(S.ambientLevel i)) : Set ↥(S.ambientLevel i)) :=
      (IsClosed.closure_subset_iff hRcl).mpr hcsI
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFirr.2 _ _
        (by rw [hrangeA]; exact ((S.strictTransformIdeal i).support).2)
        (Set.Finite.isClosed_biUnion (S.boundary i).finite_toSet (fun E _ => (E.support).2))
        hFsub with hcase | hcase
    · have hG := hCcomp.2
        (isIrreducible_preimage_of_isEmbedding ((S.strictTransformι i).isEmbedding) hFirr hcase)
        (fun z hz => hCsubF (Set.mem_image_of_mem _ hz))
      have hclosure : closure (⇑((S.ambientCenter i).subschemeι).base '' s)
          ⊆ ⇑(S.strictTransformι i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset hcase]
        exact Set.image_mono hG
      intro z hz
      exact hclosure (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFsubE⟩ := exists_mem_list_subset_of_isIrreducible hFirr
        (fun E : (S.ambientLevel i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.ambientLevel i)) : Set ↥(S.ambientLevel i)))
        (S.boundary i) (fun E _ => (E.support).2) hcase
      exact ((hmk i hi.le C hCcomp E hE) (hCsubF.trans hFsubE)).elim
  have hPreimageDiscarded : ⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.strictTransformι i).base '' S.discardedLocus i)
      = ⋃₀ ((fun C : Set ↥(S.strictTransform i) =>
          ⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.strictTransformι i).base '' C))
            '' S.discardedComponents i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.discardedLocus_eq_sUnion_discardedComponents i] at hw
      obtain ⟨C, hC, hwC⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, hwC, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, hwC, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.discardedLocus_eq_sUnion_discardedComponents i]
      exact ⟨C, hC, hwC⟩
  have hopenU : IsOpen (⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.strictTransformι i).base '' S.discardedLocus i)) := by
    rw [hPreimageDiscarded]
    refine isOpen_sUnion_of_irreducibleComponents _ ?_
    · intro Zs hZs W hW hWnot
      obtain ⟨C, hC, rfl⟩ := hZs
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have heqq := irreducibleComponents_eq_of_stalk_isDomain _ hdom (hcomp C hC) hW hz1 hz2
      refine hWnot ?_
      rw [← heqq]
      exact ⟨C, hC, rfl⟩
  have hembA : Topology.IsClosedEmbedding ⇑(S.strictTransformι i).base := by
    refine ⟨(S.strictTransformι i).isEmbedding, ?_⟩
    rw [hrangeA]
    exact ((S.strictTransformIdeal i).support).2
  have hclosedU : IsClosed (⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.strictTransformι i).base '' S.discardedLocus i)) :=
    (hembA.isClosedMap _ (S.isClosed_discardedLocus i)).preimage
      ((S.ambientCenter i).subschemeι).continuous
  obtain ⟨U, hUcoe⟩ : ∃ U : ((S.ambientCenter i).subscheme).Opens,
      (U : Set ↥(S.ambientCenter i).subscheme)
        = ⇑((S.ambientCenter i).subschemeι).base ⁻¹'
          (⇑(S.strictTransformι i).base '' S.discardedLocus i) :=
    ⟨⟨_, hopenU⟩, rfl⟩
  have hUcl : IsClosed ((U : Set ↥(S.ambientCenter i).subscheme)) := by
    rw [hUcoe]
    exact hclosedU
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.isClosedImmersion_ι_of_isClosed U hUcl
  have : AlgebraicGeometry.IsReduced (S.discardedIdeal i).subscheme := by
    rw [S.discardedIdeal_eq_vanishingIdeal i]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have hRangeDiscarded : Set.range ⇑(S.discardedι i).base = S.discardedLocus i := by
    have h1 : Set.range ⇑(S.discardedι i).base
        = (((S.discardedIdeal i).support : TopologicalSpace.Closeds ↥(S.strictTransform i))
            : Set ↥(S.strictTransform i)) := range_base_subschemeι _
    rw [h1, S.discardedIdeal_eq_vanishingIdeal i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.coe_discardedLocusClosure i]
  have hrf : Set.range ⇑(S.discardedι i ≫ S.strictTransformι i).base
      = ⇑(S.strictTransformι i).base '' S.discardedLocus i := by
    rw [Scheme.Hom.range_comp_base, hRangeDiscarded]
  have hrU : Set.range ⇑U.ι.base = (U : Set ↥(S.ambientCenter i).subscheme) := U.range_ι
  have hrg : Set.range ⇑(U.ι ≫ (S.ambientCenter i).subschemeι).base
      = ⇑(S.strictTransformι i).base '' S.discardedLocus i := by
    rw [Scheme.Hom.range_comp_base, hrU, hUcoe]
    exact Set.image_preimage_eq_of_subset hsubr
  obtain ⟨e, he⟩ := exists_iso_of_range_base_eq (S.discardedι i ≫ S.strictTransformι i)
    (U.ι ≫ (S.ambientCenter i).subschemeι) (hrf.trans hrg.symm)
  exact ⟨U, hUcl, e, he⟩
private theorem detachedClopenInCenter_ofAffine (A : PrincipalizationAlgorithm.{u})
    (hemb : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] :
    (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).DetachedClopenInCenter := by
  have hN := isNoetherian_ambientLevel_ofAffine A hemb hsnc hsm k Y pY
  have hcl0 :
      IsClosed (Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformι 0).base) := by
    rw [(AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformι_eq_subschemeι 0, range_base_subschemeι]
    exact (((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformIdeal 0).support).2
  have heq : principalizationSequenceIdeal (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformι 0).base, hcl0⟩ :
          TopologicalSpace.Closeds ↥((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).ambientLevel 0)) :=
    OpenImmersionRestriction.principalizationOfEmbedding_ideal_zero_eq_vanishingIdeal
      (affineSpaceEmbeddingDatum hemb hsnc hsm k Y pY) A hcl0
  have hbase : ∀ x : ↥((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).ambientLevel 0),
      x ∈ (principalizationSequenceIdeal (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY) 0).support →
        x ∈ Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformι 0).base := by
    intro x hx
    rw [heq] at hx
    exact mem_of_mem_support_vanishingIdeal _ x hx
  refine detachedClopenInCenter_of_isNoetherian_of_support _ hN (support_weakTransform_subset_range_or_boundary _ hN hbase) ?_
  intro j hj C hC E hE
  exact OpenImmersionRestriction.not_image_irreducibleComponent_subset_boundary_support
    (affineSpaceEmbeddingDatum hemb hsnc hsm k Y pY) A j hj C hC E hE
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (A : PrincipalizationAlgorithm.{u})
    (hemb : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsm : AffineSpaceIsSmooth.{u}) :
    AffineDetachedSmooth A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _ i hi
  obtain ⟨T, hTcl, e, he⟩ := detachedClopenInCenter_ofAffine A hemb hsnc hsm k Y pY i hi
  have hsmC : AlgebraicGeometry.Smooth
      (((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).ambientCenter i).subschemeι
        ≫ (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).schemeAtToSpec i) :=
    (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).principalizationSequence.smooth_center_subschemeι i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.isClosedImmersion_ι_of_isClosed T hTcl
  have key := congrArg
    (fun m => m ≫ (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).schemeAtToSpec i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance
end FunctorialResolution.EmbeddedResolution
