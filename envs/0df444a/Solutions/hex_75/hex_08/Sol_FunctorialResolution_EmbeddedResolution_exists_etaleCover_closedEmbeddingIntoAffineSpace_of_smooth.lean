-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_etaleCover_closedEmbeddingIntoAffineSpace_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:54:47.378615+00:00
-- url     : https://prove2.me/submissions/d9dcf5c9-75f5-4045-8985-78e1c45489c8

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_c1.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupFlatBaseChange
import Definitions.hex_37.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AffineSpaceCoordinates
import Definitions.hex_22.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCoordinateCodimension
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_2c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceZeroSection
import Definitions.hex_4a.hex_84.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SmoothPullbackLocalAmbientEmbedding
import Definitions.hex_37.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceChartPresentation
import Definitions.hex_6d.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRule
import Definitions.hex_15.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SupportFlatPullback
import Definitions.hex_4d.hex_b3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ClosedEmbeddingIntoAffineSpace
import Definitions.hex_c2.hex_2f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BasicOpenClosedEmbedding
import Definitions.hex_fc.hex_05.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PresentedLocalChart
import Definitions.hex_2a.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SmoothLocalChart
import Definitions.hex_b5.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_LastCoordinateSlices
import Definitions.hex_1d.hex_6a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_CoproductBaseChange
import Definitions.hex_3a.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_KernelFlatBaseChange
import Definitions.hex_0f.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_DisjointUnionOfOpens
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_11.hex_9b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EtaleCoverClosedEmbedding
import Theorems.hex_bf.hex_86.Thm_AlgebraicGeometry_quasiCompact_of_compactSpace_of_subsingleton
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_cc.hex_1a.Thm_FunctorialResolution_Blowup_IsLocallyGeneratedByNonZeroDivisor_comap_of_flat
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_b4.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_center
import Theorems.hex_9e.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_length
import Theorems.hex_aa.hex_43.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_tower
import Theorems.hex_3f.hex_53.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_succ
import Theorems.hex_ea.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_zero
import Theorems.hex_7f.hex_47.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ
import Theorems.hex_ec.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_zero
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
import Theorems.hex_0f.hex_45.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_succ
import Theorems.hex_a8.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_zero
import Theorems.hex_cf.hex_93.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_center
import Theorems.hex_3d.hex_71.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_length
import Theorems.hex_48.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_tower
import Theorems.hex_02.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_succ
import Theorems.hex_ec.hex_88.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_zero
import Theorems.hex_8e.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedResolutionRule_toAffineResolutionRule_apply
import Theorems.hex_42.hex_18.Thm_FunctorialResolution_EmbeddedResolution_EmbeddingDatum_ofClosedImmersionAffineSpace_ambient
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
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
import Theorems.hex_94.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_baseField
import Theorems.hex_a8.hex_e1.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_boundary
import Theorems.hex_1e.hex_05.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_dim
import Theorems.hex_de.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_ideal
import Theorems.hex_c3.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_mult
import Theorems.hex_a3.hex_39.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_scheme
import Theorems.hex_c1.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_structureMorphism
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_05.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_depth
import Theorems.hex_ec.hex_6f.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_indices
import Theorems.hex_0b.hex_60.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_order
import Theorems.hex_10.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_sortedIndices
import Theorems.hex_3f.hex_51.Thm_FunctorialResolution_EmbeddedResolution_NonzeroOnComponents_comap_of_flat
import Theorems.hex_35.hex_20.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_succ
import Theorems.hex_16.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_zero
import Theorems.hex_82.hex_04.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_maxOrderReduction
import Theorems.hex_d5.hex_52.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_orderReduction
import Theorems.hex_4f.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChangeTowerObjZeroIso_hom
import Theorems.hex_90.hex_85.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_blowupMorphism
import Theorems.hex_1a.hex_30.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_center
import Theorems.hex_85.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_isoObjZero_hom
import Theorems.hex_7d.hex_44.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_length
import Theorems.hex_16.hex_54.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_schemeAt
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_3d.hex_01.Thm_FunctorialResolution_EmbeddedResolution_SmoothLocalChart_isAffineOpen_chartDomain
import Theorems.hex_66.hex_6b.Thm_FunctorialResolution_EmbeddedResolution_SmoothLocalChart_isPullback_morphismRestrict_basicOpen
import Theorems.hex_6c.hex_02.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInl_comp_projLeft
import Theorems.hex_bc.hex_57.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInl_comp_projLeft_assoc
import Theorems.hex_34.hex_f1.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInrEmbedding_comp_projRight
import Theorems.hex_1d.hex_f5.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInrEmbedding_comp_projRight_assoc
import Theorems.hex_7c.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_center
import Theorems.hex_a0.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_length
import Theorems.hex_5b.hex_89.Thm_FunctorialResolution_EmbeddedResolution_basicOpenEmbedding_comp_affineSpaceIndexedByToSpec
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_db.hex_09.Thm_FunctorialResolution_EmbeddedResolution_coproductSliceMapReindexed_comp_affineSpaceIndexedByToSpec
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
import Theorems.hex_b9.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_hasSmoothCoordCodim_basicOpenEmbedding
import Theorems.hex_97.hex_2c.Thm_FunctorialResolution_EmbeddedResolution_hasSmoothCoordCodim_coproductSliceMapReindexed
import Theorems.hex_09.hex_52.Thm_FunctorialResolution_EmbeddedResolution_homOfSumCoords_appTop_coord_inl
import Theorems.hex_27.hex_bf.Thm_FunctorialResolution_EmbeddedResolution_homOfSumCoords_appTop_coord_inr
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_43.hex_f2.Thm_FunctorialResolution_EmbeddedResolution_isAffine_sigmaOpens
import Theorems.hex_ed.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_isClosedImmersion_coproductSliceMap
import Theorems.hex_8c.hex_41.Thm_FunctorialResolution_EmbeddedResolution_isPullback_sigmaMap_sigmaDesc
import Theorems.hex_b8.hex_2f.Thm_FunctorialResolution_EmbeddedResolution_ker_eq_comap_ker_of_isPullback_of_flat
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_58.hex_73.Thm_FunctorialResolution_EmbeddedResolution_nonempty_presentedLocalChart
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_48.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_projLeft_appTop_coord
import Theorems.hex_61.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_projLeft_comp_affineSpaceIndexedByToSpec
import Theorems.hex_50.hex_59.Thm_FunctorialResolution_EmbeddedResolution_projRight_appTop_coord
import Theorems.hex_b9.hex_7d.Thm_FunctorialResolution_EmbeddedResolution_projRight_comp_affineSpaceIndexedByToSpec
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_6b.hex_2b.Thm_FunctorialResolution_EmbeddedResolution_quasiCompact_of_isPullback
import Theorems.hex_af.hex_c1.Thm_FunctorialResolution_EmbeddedResolution_smooth_sigmaDesc
import Theorems.hex_bd.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_sumUliftEquivUliftSum_inl
import Theorems.hex_ab.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_sumUliftEquivUliftSum_inr
import Theorems.hex_81.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_sumUliftEquivUliftSum_symm_inl
import Theorems.hex_d6.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_sumUliftEquivUliftSum_symm_inr
import Theorems.hex_5d.hex_dd.Thm_FunctorialResolution_EmbeddedResolution_surjective_sigmaOpensDesc
import Theorems.hex_77.hex_e0.Thm_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp_restrict
import Theorems.hex_f9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp_restrict_assoc
import Theorems.hex_0d.hex_35.Thm_P2M_FunctorialResolution_EmbeddedResolution_componentIsoSliceOpen_hom_comp___assoc_3fa077fd692a
import Theorems.hex_0b.hex_97.Thm_P2M_FunctorialResolution_EmbeddedResolution_componentIsoSliceOpen_hom_comp___b86243d51f7c
import Theorems.hex_fd.hex_90.Thm_P2M_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp___assoc_b4097f0d8cfa
import Theorems.hex_ab.hex_e8.Thm_P2M_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp___cf7f62e7ba76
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_zero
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedResolutionRule.toAffineResolutionRule_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddingDatum.ofClosedImmersionAffineSpace_ambient
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_depth
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_indices
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_order
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_sortedIndices
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_maxOrderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_orderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChangeTowerObjZeroIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_isoObjZero_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInl_comp_projLeft
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInl_comp_projLeft_assoc
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInrEmbedding_comp_projRight
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInrEmbedding_comp_projRight_assoc
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.coe_complOpensOfIsClosed
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.homOfSumCoords_appTop_coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.homOfSumCoords_appTop_coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.intersectionIdeal_eq_iSup
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.preimageOpensIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.projLeft_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.projLeft_comp_affineSpaceIndexedByToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.projRight_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.projRight_comp_affineSpaceIndexedByToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def
attribute [local simp] FunctorialResolution.EmbeddedResolution.sumUliftEquivUliftSum_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.sumUliftEquivUliftSum_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.sumUliftEquivUliftSum_symm_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.sumUliftEquivUliftSum_symm_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.zeroSectionOverOpen_comp_restrict
attribute [local simp] FunctorialResolution.EmbeddedResolution.zeroSectionOverOpen_comp_restrict_assoc
attribute [local simp] P2M_FunctorialResolution_EmbeddedResolution_componentIsoSliceOpen_hom_comp___assoc_3fa077fd692a
attribute [local simp] P2M_FunctorialResolution_EmbeddedResolution_componentIsoSliceOpen_hom_comp___b86243d51f7c
attribute [local simp] P2M_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp___assoc_b4097f0d8cfa
attribute [local simp] P2M_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp___cf7f62e7ba76


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem isZariskiLocalAtSource_locallyOfFiniteType :
    IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) := by
  have hrh : HasRingHomProperty (@LocallyOfFiniteType.{u}) RingHom.FiniteType := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) _ hrh
private theorem isZariskiLocalAtSource_flat :
    IsZariskiLocalAtSource (@Flat.{u}) := by
  have hrh : HasRingHomProperty (@Flat.{u}) RingHom.Flat := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Flat.{u}) _ hrh
private theorem locallyOfFiniteType_sigmaDesc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, LocallyOfFiniteType (f i)) :
    LocallyOfFiniteType (Limits.Sigma.desc f) := by
  have := isZariskiLocalAtSource_locallyOfFiniteType
  exact IsZariskiLocalAtSource.sigmaDesc hf
private theorem flat_sigmaDesc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Flat (f i)) : Flat (Limits.Sigma.desc f) := by
  have := isZariskiLocalAtSource_flat
  exact IsZariskiLocalAtSource.sigmaDesc hf
private theorem exists_etaleCover_closedEmbeddingIntoAffineSpace_of_localCharts (hsm : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k]
    (hsnc : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → InStrictNormalCrossingPosition q [])
    (Y V : Scheme.{u}) (pY : Y ⟶ Spec (CommRingCat.of k))
    (pV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    [AlgebraicGeometry.LocallyOfFiniteType pV] [AlgebraicGeometry.QuasiCompact pV]
    (G : EmbeddingDatum k Y pY) (P : ClosedEmbeddingIntoAffineSpace G)
    (H : EmbeddingDatum k V pV) (Q : ClosedEmbeddingIntoAffineSpace H)
    (u : V ⟶ Y) (r : ℕ) (hu : u ≫ pY = pV)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (pt : ι → ↥V)
    (ch : ∀ i, PresentedLocalChart P H u r (pt i))
    (N : ℕ) (hN : ∀ i, (ch i).threshold ≤ N)
    (hcov : (⨆ i, (ch i).chartDomain) = ⊤) :
    ∃ (V'' : Scheme.{u}) (pV'' : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType pV'' ∧ AlgebraicGeometry.QuasiCompact pV'' ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ pV = pV'' ∧
      (∃ (G' : EmbeddingDatum k V'' pV'') (f : G'.ambient ⟶ G.ambient),
        Nonempty (ClosedEmbeddingIntoAffineSpace G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.ambientStruct = G'.ambientStruct ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : EmbeddingDatum k V'' pV'') (g : H'.ambient ⟶ H.ambient),
        Nonempty (ClosedEmbeddingIntoAffineSpace H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.ambientStruct = H'.ambientStruct ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have hsubs : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hDaff : ∀ i, IsAffine (((ch i).chartDomain).toScheme) := fun i =>
    (ch i).isAffineOpen_chartDomain
  have hambaff : ∀ i, IsAffine ((ch i).ambient) := fun i => (ch i).isAffine_ambient
  have hBaff : ∀ i, IsAffine ((H.ambient.basicOpen ((ch i).func)).toScheme) := fun i =>
    (isAffineOpen_top H.ambient).basicOpen ((ch i).func)
  have hVaff : IsAffine (sigmaOpens V fun i => (ch i).chartDomain) :=
    isAffine_sigmaOpens V _ fun i => (ch i).isAffineOpen_chartDomain
  have hVcs : CompactSpace ↥(sigmaOpens V fun i => (ch i).chartDomain) := inferInstance
  obtain ⟨e, he⟩ : ∃ e : ι → k, Function.Injective e := by
    refine ⟨fun i => ((Fintype.equivFin ι i : ℕ) : k), fun a b hab => ?_⟩
    have h2 : (Fintype.equivFin ι a : ℕ) = (Fintype.equivFin ι b : ℕ) := Nat.cast_injective hab
    exact (Fintype.equivFin ι).injective (Fin.eq_of_val_eq h2)
  refine ⟨sigmaOpens V (fun i => (ch i).chartDomain),
    (sigmaOpensDesc V fun i => (ch i).chartDomain) ≫ pV,
    sigmaOpensDesc V (fun i => (ch i).chartDomain),
    hVaff, inferInstance, inferInstance,
    quasiCompact_of_compactSpace_of_subsingleton .., inferInstance,
    surjective_sigmaOpensDesc V _ hcov, rfl, ?_, ?_⟩
  · have hpullbackG : IsPullback (Limits.Sigma.map fun i => (ch i).imm)
        ((sigmaOpensDesc V fun i => (ch i).chartDomain) ≫ u)
        (Limits.Sigma.desc fun i => (ch i).toAmbient) G.emb := by
      have h0 : IsPullback (Limits.Sigma.map fun i => (ch i).imm)
          (Limits.Sigma.desc fun i => ((ch i).chartDomain).ι ≫ u)
          (Limits.Sigma.desc fun i => (ch i).toAmbient) G.emb :=
        isPullback_sigmaMap_sigmaDesc G.emb (fun i => (ch i).ambient)
          (fun i => ((ch i).chartDomain).toScheme) (fun i => (ch i).imm)
          (fun i => ((ch i).chartDomain).ι ≫ u) (fun i => (ch i).toAmbient)
          (fun i => (ch i).isPullback)
      have hdescu : (Limits.Sigma.desc fun i => ((ch i).chartDomain).ι ≫ u)
          = (sigmaOpensDesc V fun i => (ch i).chartDomain) ≫ u := by
        refine Limits.Sigma.hom_ext _ _ fun i => ?_
        simp
      rwa [hdescu] at h0
    have hsmfG : Smooth (Limits.Sigma.desc fun i => (ch i).toAmbient) :=
      smooth_sigmaDesc _ fun i => (ch i).smooth_toAmbient
    have hstructeq : (Limits.Sigma.desc fun i => (ch i).toAmbient) ≫ G.ambientStruct
        = Limits.Sigma.desc fun i => (ch i).ambientStruct := by
      refine Limits.Sigma.hom_ext _ _ fun i => ?_
      simp [(ch i).comp_eq]
    have hsmstructG :
        Smooth ((Limits.Sigma.desc fun i => (ch i).toAmbient) ≫ G.ambientStruct) := by
      rw [hstructeq]
      exact smooth_sigmaDesc _ fun i => (ch i).smooth_ambientStruct
    have hlftstructG :
        LocallyOfFiniteType ((Limits.Sigma.desc fun i => (ch i).toAmbient) ≫ G.ambientStruct) := by
      rw [hstructeq]
      exact locallyOfFiniteType_sigmaDesc _ fun i => (ch i).locallyOfFiniteType_ambientStruct
    have hGaff : IsAffine (∐ fun i => (ch i).ambient) := inferInstance
    have hGcs : CompactSpace ↥(∐ fun i => (ch i).ambient) := inferInstance
    have hqcstructG :
        QuasiCompact ((Limits.Sigma.desc fun i => (ch i).toAmbient) ≫ G.ambientStruct) :=
      quasiCompact_of_compactSpace_of_subsingleton ..
    have hCIembG : IsClosedImmersion (Limits.Sigma.map fun i => (ch i).imm) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        hpullbackG.flip G.isClosedImmersion_emb
    have hqcGemb : QuasiCompact G.emb := inferInstance
    have hqcembG : QuasiCompact (Limits.Sigma.map fun i => (ch i).imm) :=
      quasiCompact_of_isPullback hpullbackG.flip
    have hflatfG : Flat (Limits.Sigma.desc fun i => (ch i).toAmbient) :=
      flat_sigmaDesc _ fun i => inferInstance
    have hkerG : (Limits.Sigma.map fun i => (ch i).imm).ker
        = G.emb.ker.comap (Limits.Sigma.desc fun i => (ch i).toAmbient) :=
      ker_eq_comap_ker_of_isPullback_of_flat hpullbackG.flip
    have hnzG : NonzeroOnComponents (Limits.Sigma.map fun i => (ch i).imm).ker := by
      rw [hkerG]
      exact NonzeroOnComponents.comap_of_flat G.nonzeroOnComponents_ker _
    have hcompG : (Limits.Sigma.map fun i => (ch i).imm) ≫
        ((Limits.Sigma.desc fun i => (ch i).toAmbient) ≫ G.ambientStruct)
        = (sigmaOpensDesc V fun i => (ch i).chartDomain) ≫ pV := by
      rw [← Category.assoc, hpullbackG.w, Category.assoc, G.comp_eq, Category.assoc, hu]
    refine ⟨embeddingDatumOfClosedImmersion (∐ fun i => (ch i).ambient)
        ((Limits.Sigma.desc fun i => (ch i).toAmbient) ≫ G.ambientStruct)
        (Limits.Sigma.map fun i => (ch i).imm) hnzG hcompG (hsnc _ _ hsmstructG),
      Limits.Sigma.desc fun i => (ch i).toAmbient, ⟨?_⟩, hsmfG, rfl, hpullbackG⟩
    have hpres : ∀ i, ∃ σ : (ch i).ambient ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin (P.dim + N + 1))),
        IsClosedImmersion σ ∧
        σ ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (P.dim + N + 1))) = (ch i).ambientStruct ∧
        HasSmoothCoordCodim (affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
          (P.codimBound + (N - r) + 1) := fun i => (ch i).presentation N (hN i)
    choose σ hσCI hσcomp hσcod using hpres
    have hσCI' : ∀ i, IsClosedImmersion (σ i) := hσCI
    have hCIunionG :
        IsClosedImmersion (coproductSliceMap k (P.dim + N + 1) e (fun i => (ch i).ambient) σ) :=
      isClosedImmersion_coproductSliceMap k (P.dim + N + 1) e he (fun i => (ch i).ambient) σ
    have hCIfinG :
        IsClosedImmersion (coproductSliceMapReindexed k (P.dim + N + 1) e (fun i => (ch i).ambient) σ) :=
      inferInstance
    refine ⟨P.codimBound + (N - r) + 1 + 1, P.dim + N + 1 + 1,
      coproductSliceMapReindexed k (P.dim + N + 1) e (fun i => (ch i).ambient) σ, by omega, by omega,
      hCIfinG, ?_, ?_⟩
    · refine coproductSliceMapReindexed_comp_affineSpaceIndexedByToSpec k (P.dim + N + 1) e (fun i => (ch i).ambient) σ _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (ch j).ambient) i ≫
          ((Limits.Sigma.desc fun j => (ch j).toAmbient) ≫ G.ambientStruct) =
          σ i ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (P.dim + N + 1)))
      simp [(ch i).comp_eq, hσcomp i]
    · exact hasSmoothCoordCodim_coproductSliceMapReindexed hsm k (P.dim + N + 1)
        (P.codimBound + (N - r) + 1) e he (fun i => (ch i).ambient) σ hσcod
  · have hpullbackH : IsPullback
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient.basicOpen ((ch i).func)))
        (sigmaOpensDesc V fun i => (ch i).chartDomain)
        (sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) H.emb :=
      isPullback_sigmaMap_sigmaDesc H.emb
        (fun i => (H.ambient.basicOpen ((ch i).func)).toScheme)
        (fun i => ((ch i).chartDomain).toScheme)
        (fun i => H.emb ∣_ H.ambient.basicOpen ((ch i).func))
        (fun i => ((ch i).chartDomain).ι)
        (fun i => (H.ambient.basicOpen ((ch i).func)).ι)
        (fun i => (ch i).isPullback_morphismRestrict_basicOpen)
    have hsmg : Smooth (sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) :=
      smooth_sigmaDesc _ fun i => inferInstance
    have hlftg : LocallyOfFiniteType
        (sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) :=
      inferInstance
    have hflatg : Flat (sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) :=
      flat_sigmaDesc _ fun i => inferInstance
    have hHaff : IsAffine (sigmaOpens H.ambient fun i => H.ambient.basicOpen ((ch i).func)) :=
      isAffine_sigmaOpens H.ambient _ fun i =>
        (isAffineOpen_top H.ambient).basicOpen ((ch i).func)
    have hHcs :
        CompactSpace ↥(sigmaOpens H.ambient fun i => H.ambient.basicOpen ((ch i).func)) :=
      inferInstance
    have hsmq : Smooth
        ((sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) ≫
          H.ambientStruct) := inferInstance
    have hlftq : LocallyOfFiniteType
        ((sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) ≫
          H.ambientStruct) := inferInstance
    have hqcq : QuasiCompact
        ((sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) ≫
          H.ambientStruct) := quasiCompact_of_compactSpace_of_subsingleton ..
    have hCIembH : IsClosedImmersion
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient.basicOpen ((ch i).func))) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        hpullbackH.flip H.isClosedImmersion_emb
    have hqcHemb : QuasiCompact H.emb := inferInstance
    have hqcembH : QuasiCompact
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient.basicOpen ((ch i).func))) :=
      quasiCompact_of_isPullback hpullbackH.flip
    have hkerH :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient.basicOpen ((ch i).func))).ker
          = H.emb.ker.comap
            (sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) :=
      ker_eq_comap_ker_of_isPullback_of_flat hpullbackH.flip
    have hnzH : NonzeroOnComponents
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient.basicOpen ((ch i).func))).ker := by
      rw [hkerH]
      exact NonzeroOnComponents.comap_of_flat H.nonzeroOnComponents_ker _
    have hcompH :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient.basicOpen ((ch i).func))) ≫
          ((sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) ≫
            H.ambientStruct)
          = (sigmaOpensDesc V fun i => (ch i).chartDomain) ≫ pV := by
      rw [← Category.assoc, hpullbackH.w, Category.assoc, H.comp_eq]
    refine ⟨embeddingDatumOfClosedImmersion
        (sigmaOpens H.ambient fun i => H.ambient.basicOpen ((ch i).func))
        ((sigmaOpensDesc H.ambient fun i => H.ambient.basicOpen ((ch i).func)) ≫ H.ambientStruct)
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient.basicOpen ((ch i).func)))
        hnzH hcompH (hsnc _ _ hsmq),
      sigmaOpensDesc H.ambient (fun i => H.ambient.basicOpen ((ch i).func)), ⟨?_⟩, hsmg, rfl,
      hpullbackH⟩
    have hCIrho : ∀ i, IsClosedImmersion
        (basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) :=
      fun i => inferInstance
    have hrhocomp : ∀ i,
        (basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (Q.dim + 1)))
          = (H.ambient.basicOpen ((ch i).func)).ι ≫ H.ambientStruct := by
      intro i
      rw [Category.assoc, affineSpaceIsoOfEquiv_hom_comp_toSpec]
      exact basicOpenEmbedding_comp_affineSpaceIndexedByToSpec k Q.dim Q.toAffine ((ch i).func) H.ambientStruct
        Q.toAffine_comp
    have hrhocod : ∀ i,
        HasSmoothCoordCodim (affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (Q.dim + 1))))
          (basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
            (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
          (Q.codimBound + 1) :=
      fun i => hasSmoothCoordCodim_basicOpenEmbedding hsm k Q.dim Q.codimBound Q.toAffine
        ((ch i).func) Q.locallyConstCodim
    have hCIunionH : IsClosedImmersion
        (coproductSliceMap k (Q.dim + 1) e (fun i => (H.ambient.basicOpen ((ch i).func)).toScheme)
          (fun i => basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
            (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      isClosedImmersion_coproductSliceMap k (Q.dim + 1) e he
        (fun i => (H.ambient.basicOpen ((ch i).func)).toScheme)
        (fun i => basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
    have hCIfinH : IsClosedImmersion
        (coproductSliceMapReindexed k (Q.dim + 1) e (fun i => (H.ambient.basicOpen ((ch i).func)).toScheme)
          (fun i => basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
            (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      inferInstance
    refine ⟨Q.codimBound + 1 + 1, Q.dim + 1 + 1,
      coproductSliceMapReindexed k (Q.dim + 1) e (fun i => (H.ambient.basicOpen ((ch i).func)).toScheme)
        (fun i => basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom),
      by omega, by omega, hCIfinH, ?_, ?_⟩
    · refine coproductSliceMapReindexed_comp_affineSpaceIndexedByToSpec k (Q.dim + 1) e
        (fun i => (H.ambient.basicOpen ((ch i).func)).toScheme)
        (fun i => basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (H.ambient.basicOpen ((ch j).func)).toScheme) i ≫
          ((sigmaOpensDesc H.ambient fun j => H.ambient.basicOpen ((ch j).func)) ≫
            H.ambientStruct) =
          (basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
            (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin (Q.dim + 1)))
      rw [hrhocomp i]
      simp
    · exact hasSmoothCoordCodim_coproductSliceMapReindexed hsm k (Q.dim + 1) (Q.codimBound + 1) e he
        (fun i => (H.ambient.basicOpen ((ch i).func)).toScheme)
        (fun i => basicOpenEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceIsoOfEquiv (uliftFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
        hrhocod
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution
    (hS : SmoothPullbackHasLocalAmbientEmbedding.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k]
    (hsnc : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → InStrictNormalCrossingPosition q [])
    (Y V : Scheme.{u}) (pY : Y ⟶ Spec (CommRingCat.of k))
    (pV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    [AlgebraicGeometry.LocallyOfFiniteType pV] [AlgebraicGeometry.QuasiCompact pV]
    (G : EmbeddingDatum k Y pY) (P : ClosedEmbeddingIntoAffineSpace G)
    (H : EmbeddingDatum k V pV) (Q : ClosedEmbeddingIntoAffineSpace H)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ pY = pV) :
    ∃ (V'' : Scheme.{u}) (pV'' : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType pV'' ∧ AlgebraicGeometry.QuasiCompact pV'' ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ pV = pV'' ∧
      (∃ (G' : EmbeddingDatum k V'' pV'') (f : G'.ambient ⟶ G.ambient),
        Nonempty (ClosedEmbeddingIntoAffineSpace G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.ambientStruct = G'.ambientStruct ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : EmbeddingDatum k V'' pV'') (g : H'.ambient ⟶ H.ambient),
        Nonempty (ClosedEmbeddingIntoAffineSpace H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.ambientStruct = H'.ambientStruct ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have hVcs : CompactSpace ↥V := inferInstance
  have hch : ∀ y : ↥V, Nonempty (PresentedLocalChart P H u r y) := fun y =>
    nonempty_presentedLocalChart hS hsm k Y V pY pV G P H u r hu y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ↥V => ((((hch y).some.chartDomain) : V.Opens) : Set ↥V))
    (fun y => ((hch y).some.chartDomain).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, (hch x).some.mem_domain⟩)
  have hfin : Fintype { y : ↥V // y ∈ t } := FinsetCoe.fintype t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : { y : ↥V // y ∈ t }, ((hch i.1).some).threshold ≤ N :=
    ⟨Finset.univ.sup fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold,
      fun i => Finset.le_sup
        (f := fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold) (Finset.mem_univ i)⟩
  refine exists_etaleCover_closedEmbeddingIntoAffineSpace_of_localCharts hsm k hsnc Y V pY pV G P H Q u r hu
    { y : ↥V // y ∈ t } (fun i => i.1) (fun i => (hch i.1).some) N hN ?_
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩
end FunctorialResolution.EmbeddedResolution
