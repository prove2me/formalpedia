-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.maxOrderCandidatePairs_ncard_lt_of_blowup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:54:07.370785+00:00
-- url     : https://prove2.me/submissions/c45ceee2-e089-43a4-8f9f-450ed1b1bc35

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_63.hex_73.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtMultiplicativity
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_0b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialCenter
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_cb.hex_32.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LexOrderEncoding
import Definitions.hex_95.hex_cb.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LocallyMonomial
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cd.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BlowupAtMonomialCenter
import Theorems.hex_c0.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_scheme
import Theorems.hex_b8.hex_ad.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_ideal
import Theorems.hex_5c.hex_42.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_mult
import Theorems.hex_76.hex_20.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_boundary
import Theorems.hex_ee.hex_b4.Thm_FunctorialResolution_EmbeddedResolution_orderAlong_transform_eq_of_genericPoint_not_mem_exceptional
import Theorems.hex_96.hex_50.Thm_FunctorialResolution_EmbeddedResolution_orderAlong_transform_add_mult_of_exceptionalIndex_mem
import Theorems.hex_f0.hex_bd.Thm_AlgebraicGeometry_Scheme_IdealSheafData_mem_support_comap
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_f8.hex_92.Thm_FunctorialResolution_Blowup_exceptionalIdeal_eq_comap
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
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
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
import Theorems.hex_fc.hex_d8.Thm_FunctorialResolution_EmbeddedResolution_closure_image_genericPoint
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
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
import Theorems.hex_e5.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIndex_val
import Theorems.hex_a1.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_isIrreducibleComponentOf_mem
import Theorems.hex_14.hex_aa.Thm_FunctorialResolution_EmbeddedResolution_finite_maxOrderCandidatePairs
import Theorems.hex_4b.hex_65.Thm_FunctorialResolution_EmbeddedResolution_genericPoint_mem_support_iff_mem
import Theorems.hex_bc.hex_79.Thm_FunctorialResolution_EmbeddedResolution_hasStrictNormalCrossingsWith_monomialCenter
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_e0.hex_4f.Thm_FunctorialResolution_EmbeddedResolution_isClosed_intersectionComponents_of_mem
import Theorems.hex_a4.hex_17.Thm_FunctorialResolution_EmbeddedResolution_isGenericPoint_genericPoint_of_mem_intersectionComponents
import Theorems.hex_90.hex_23.Thm_FunctorialResolution_EmbeddedResolution_lexMaxIndices_spec
import Theorems.hex_5b.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_maxCandidateOrder_spec
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_df.hex_a1.Thm_FunctorialResolution_EmbeddedResolution_mem_intersectionComponents_iff
import Theorems.hex_a0.hex_9f.Thm_FunctorialResolution_EmbeddedResolution_mem_maxOrderCandidatePairs_iff
import Theorems.hex_99.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_mem_preimageStrictTransformIndex_iff
import Theorems.hex_ae.hex_60.Thm_FunctorialResolution_EmbeddedResolution_mem_support_intersectionIdeal
import Theorems.hex_79.hex_7e.Thm_FunctorialResolution_EmbeddedResolution_minIndexCard_spec
import Theorems.hex_fc.hex_97.Thm_FunctorialResolution_EmbeddedResolution_monomialCenterSet_eq_sUnion_centerComponents
import Theorems.hex_6b.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_monomialCenter_eq_componentUnionIdeal
import Theorems.hex_f5.hex_ef.Thm_FunctorialResolution_EmbeddedResolution_one_le_orderAt_iff_mem_support
import Theorems.hex_3f.hex_f5.Thm_FunctorialResolution_EmbeddedResolution_orderAlong_eq_of_closure_eq
import Theorems.hex_ec.hex_94.Thm_FunctorialResolution_EmbeddedResolution_orderAlong_eq_sum_of_monomial
import Theorems.hex_0c.hex_66.Thm_FunctorialResolution_EmbeddedResolution_orderAt_comap
import Theorems.hex_ea.hex_79.Thm_FunctorialResolution_EmbeddedResolution_orderAt_mul
import Theorems.hex_21.hex_22.Thm_FunctorialResolution_EmbeddedResolution_orderAt_pow
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_09.hex_52.Thm_FunctorialResolution_EmbeddedResolution_smooth_monomialCenter
import Theorems.hex_34.hex_43.Thm_FunctorialResolution_EmbeddedResolution_strictTransformIndex_val
import Theorems.hex_d1.hex_fa.Thm_FunctorialResolution_EmbeddedResolution_support_monomialCenter
import Theorems.hex_4c.hex_07.Thm_FunctorialResolution_EmbeddedResolution_support_monomialCenter_subset_orderAtLeastLocus
import Theorems.hex_1e.hex_54.Thm_FunctorialResolution_EmbeddedResolution_unitMultiIndex_apply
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.idealSheafColon_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.intersectionIdeal_eq_iSup
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.preimageOpensIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def
attribute [local simp] FunctorialResolution.EmbeddedResolution.unitMultiIndex_apply


attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_boundary
section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem get_transformedBoundary_strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (transformedBoundary π Z L).get (strictTransformIndex π Z L j) = Blowup.strictTransform π Z (L.get j) := by
  have hlt : ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ)
      < (L.map (Blowup.strictTransform π Z)).length := by
    rw [strictTransformIndex_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  exact List.getElem_map _
private theorem get_transformedBoundary_exceptionalIndex {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (transformedBoundary π Z L).get (exceptionalIndex π Z L) = Blowup.exceptionalIdeal π Z := by
  have hge : (L.map (Blowup.strictTransform π Z)).length
      ≤ ((exceptionalIndex π Z L : Fin (transformedBoundary π Z L).length) : ℕ) := by
    rw [exceptionalIndex_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right hge]
  simp [exceptionalIndex_val]
private theorem strictTransformIndex_injective {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (strictTransformIndex π Z L) := by
  intro i j hij
  have hv : ((strictTransformIndex π Z L i : Fin (transformedBoundary π Z L).length) : ℕ)
      = ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ) := by rw [hij]
  rw [strictTransformIndex_val, strictTransformIndex_val] at hv
  exact Fin.val_injective hv
private theorem eq_exceptionalIndex_or_exists_strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (i : Fin (transformedBoundary π Z L).length) :
    i = exceptionalIndex π Z L ∨ ∃ j : Fin L.length, strictTransformIndex π Z L j = i := by
  have hlen := transformedBoundary_length π Z L
  have hi : (i : ℕ) < (transformedBoundary π Z L).length := i.isLt
  have hlt : (i : ℕ) < L.length + 1 := by omega
  rcases Nat.lt_or_ge (i : ℕ) L.length with hj | hj
  · exact Or.inr ⟨⟨(i : ℕ), hj⟩, Fin.val_injective (by rw [strictTransformIndex_val])⟩
  · refine Or.inl (Fin.val_injective ?_)
    rw [exceptionalIndex_val]
    omega
private theorem image_strictTransformIndex_preimageStrictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length))
    (hnew : exceptionalIndex π Z L ∉ J') :
    (preimageStrictTransformIndex π Z L J').image (strictTransformIndex π Z L) = J' := by
  classical
  ext i
  simp only [Finset.mem_image, mem_preimageStrictTransformIndex_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    rcases eq_exceptionalIndex_or_exists_strictTransformIndex π Z L i with rfl | ⟨j, rfl⟩
    · exact absurd hi hnew
    · exact ⟨j, hi, rfl⟩
private theorem card_preimageStrictTransformIndex_of_not_mem {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) (hnew : exceptionalIndex π Z L ∉ J') :
    (preimageStrictTransformIndex π Z L J').card = J'.card := by
  classical
  have h1 := Finset.card_image_of_injective (preimageStrictTransformIndex π Z L J') (strictTransformIndex_injective π Z L)
  rw [image_strictTransformIndex_preimageStrictTransformIndex π Z L J' hnew] at h1
  exact h1.symm
private theorem card_preimageStrictTransformIndex_add_one_of_mem {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) (hnew : exceptionalIndex π Z L ∈ J') :
    (preimageStrictTransformIndex π Z L J').card + 1 = J'.card := by
  classical
  have himg : (preimageStrictTransformIndex π Z L J').image (strictTransformIndex π Z L) = J'.erase (exceptionalIndex π Z L) := by
    ext i
    simp only [Finset.mem_image, mem_preimageStrictTransformIndex_iff, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      intro hc
      have hval : ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ)
          = ((exceptionalIndex π Z L : Fin (transformedBoundary π Z L).length) : ℕ) := by rw [hc]
      rw [strictTransformIndex_val, exceptionalIndex_val] at hval
      exact absurd hval (Nat.ne_of_lt j.isLt)
    · rintro ⟨hne, hi⟩
      rcases eq_exceptionalIndex_or_exists_strictTransformIndex π Z L i with rfl | ⟨j, rfl⟩
      · exact absurd rfl hne
      · exact ⟨j, hi, rfl⟩
  have h1 := Finset.card_image_of_injective (preimageStrictTransformIndex π Z L J') (strictTransformIndex_injective π Z L)
  rw [himg, Finset.card_erase_of_mem hnew] at h1
  have h2 : 1 ≤ J'.card := Finset.card_pos.2 ⟨_, hnew⟩
  omega
private theorem exists_orderAt_comap_eq_strictTransform_add_exceptional (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hq : AlgebraicGeometry.Smooth q)
    (hπ : Blowup.IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (i : Fin T.boundary.length) (x' : ↥X') :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
        ((↑(monomialCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) ∩
            (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
      orderAt ((T.boundary.get i).comap π) x'
        = orderAt (Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
          + (ε : ℕ∞) *
            orderAt (Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)) x' := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hq
  have hmemL : T.boundary.get i ∈ T.boundary := by simp
  obtain ⟨U', ε, hx'U', hε01, hεiff, hfact⟩ :=
    hGeom.blowup_total_transform T hT.valid (monomialCenter T.ideal T.mult T.boundary)
      (smooth_monomialCenter hGeom hT h) (hasStrictNormalCrossingsWith_monomialCenter hGeom hT h) X' π hπ
      (T.boundary.get i) hmemL x'
  refine ⟨ε, hε01, hεiff, ?_⟩
  have : AlgebraicGeometry.Smooth U'.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U'.ι ≫ q) := inferInstance
  have e1 : orderAt (((T.boundary.get i).comap π).comap U'.ι) ⟨x', hx'U'⟩
      = orderAt ((T.boundary.get i).comap π) x' :=
    orderAt_comap T.base q U'.ι ((T.boundary.get i).comap π) ⟨x', hx'U'⟩
  have e2 : orderAt ((Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι) ⟨x', hx'U'⟩
      = orderAt (Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
          (T.boundary.get i)) x' :=
    orderAt_comap T.base q U'.ι
      (Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary) (T.boundary.get i))
      ⟨x', hx'U'⟩
  have e3 : orderAt ((Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι)
        ⟨x', hx'U'⟩
      = orderAt (Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)) x' :=
    orderAt_comap T.base q U'.ι
      (Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)) ⟨x', hx'U'⟩
  have hmul := orderAt_mul T.base (U'.ι ≫ q)
      ((Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι)
      (((Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
      ⟨x', hx'U'⟩
  have hpow := orderAt_pow T.base (U'.ι ≫ q)
      ((Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι) ε
      ⟨x', hx'U'⟩
  have h4 : orderAt (((Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι)
        ^ ε) ⟨x', hx'U'⟩
      = (ε : ℕ∞) *
        orderAt (Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)) x' :=
    hpow.trans (congrArg (fun z : ℕ∞ => (ε : ℕ∞) * z) e3)
  calc orderAt ((T.boundary.get i).comap π) x'
      = orderAt (((T.boundary.get i).comap π).comap U'.ι) ⟨x', hx'U'⟩ := e1.symm
    _ = orderAt ((Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι *
          ((Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
          ⟨x', hx'U'⟩ := by rw [hfact]
    _ = orderAt ((Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι) ⟨x', hx'U'⟩
        + orderAt (((Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι)
            ^ ε) ⟨x', hx'U'⟩ := hmul
    _ = orderAt (Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
        + (ε : ℕ∞) *
          orderAt (Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)) x' := by
        rw [e2, h4]
private theorem exceptionalIndex_not_mem_of_orderAlong_eq_maxCandidateOrder (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : Blowup.IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (monomialCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : MonomialCenter.IsLocallyMonomialTriple (blowupTriple T π q I'))
    (hr : minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      = minIndexCard T.ideal T.mult T.boundary)
    (hv : maxCandidateOrder I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      = maxCandidateOrder T.ideal T.mult T.boundary)
    {J' : Finset (Fin (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
      T.boundary).length)}
    {C' : Set ↥X'}
    (hcand : IsCandidateComponent I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      (minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) J' C')
    (hordmax : orderAlong I' C'
      = maxCandidateOrder I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) :
    exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary ∉ J' := by
  classical
  intro hnew
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hC'comp : C' ∈ intersectionComponents
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) J' := by
    have hc := hcand
    unfold IsCandidateComponent at hc
    tauto
  have hC'' : C' ∈ intersectionComponents (blowupTriple T π q I').boundary J' := hC'comp
  have hmemiff : ∀ i : Fin (transformedBoundary π
      (monomialCenter T.ideal T.mult T.boundary) T.boundary).length,
      ((isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
        ((transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => genericPoint_mem_support_iff_mem hGeom hT' hC'' i
  have hEmem : (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
      (Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)).support := by
    have hx := (hmemiff (exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)).2 hnew
    rwa [get_transformedBoundary_exceptionalIndex] at hx
  have hZmem : (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
      ((monomialCenter T.ideal T.mult T.boundary).comap π).support := by
    rw [← Blowup.exceptionalIdeal_eq_comap]
    exact hEmem
  have hπZ : π (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
      (monomialCenter T.ideal T.mult T.boundary).support :=
    (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap ..).mp hZmem
  have hπZset : π (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
      (↑(monomialCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) := hπZ
  have hcos : π (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
      orderAtLeastLocus T.ideal T.mult := support_monomialCenter_subset_orderAtLeastLocus hGeom hT h hπZset
  obtain ⟨U, hU, a, hmon⟩ := hT.monomialNear _ hcos
  have hπcenter : π (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
      monomialCenterSet T.ideal T.mult T.boundary := by
    rw [← support_monomialCenter hGeom hT h]
    exact hπZset
  rw [monomialCenterSet_eq_sUnion_centerComponents] at hπcenter
  obtain ⟨C₀, hC₀, hmem₀⟩ := Set.mem_sUnion.1 hπcenter
  have hformula := orderAlong_transform_add_mult_of_exceptionalIndex_mem hGeom hT h π q hπ I' hI' hT'
    hnew hC'comp U hU a hmon hC₀ hmem₀
  have hv0 : orderAlong T.ideal C₀ = maxCandidateOrder T.ideal T.mult T.boundary :=
    ((mem_centerComponents_iff T.ideal T.mult T.boundary C₀).1 hC₀).2
  have hvU : orderAlong I' C' = maxCandidateOrder T.ideal T.mult T.boundary := by rw [hordmax, hv]
  rw [hvU, hv0] at hformula
  have hvlt : maxCandidateOrder T.ideal T.mult T.boundary < ⊤ := (maxCandidateOrder_spec hGeom hT h).2.2.2
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hvlt)
  rw [← hN] at hformula
  have hnateq : N + T.mult
      = (∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i) + N := by
    exact_mod_cast hformula
  have hsumeq : (∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i)
      = T.mult := by omega
  have hmpos : 1 ≤ T.mult := hT.valid.one_le_mult
  have hcardpos :
      1 ≤ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card := by
    rcases Finset.eq_empty_or_nonempty
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') with he | hne
    · exfalso
      rw [he, Finset.sum_empty] at hsumeq
      omega
    · exact Finset.card_pos.2 hne
  have hdiv : ∀ j ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J',
      π (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    have hj' : strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary j ∈ J' :=
      (mem_preimageStrictTransformIndex_iff π (monomialCenter T.ideal T.mult T.boundary) T.boundary J' j).1 hj
    have hmem := (hmemiff
      (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary j)).2 hj'
    rw [get_transformedBoundary_strictTransformIndex] at hmem
    obtain ⟨ε, hε01, hεiff, hfact⟩ :=
      exists_orderAt_comap_eq_strictTransform_add_exceptional hGeom hT h π q hT'.valid.smooth hπ j
        (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint
    have h1 : (1 : ℕ∞) ≤ orderAt (Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
        (T.boundary.get j)) (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint :=
      (one_le_orderAt_iff_mem_support _ _).2 hmem
    have h2 : (1 : ℕ∞) ≤ orderAt ((T.boundary.get j).comap π)
        (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint := by
      rw [hfact]
      exact le_trans h1 le_self_add
    have h3 : (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
        ((T.boundary.get j).comap π).support :=
      (one_le_orderAt_iff_mem_support _ _).1 h2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap ..).mp h3
  have hsupp : π (isIrreducible_of_mem_intersectionComponents hC'comp).genericPoint ∈
      (intersectionIdeal T.boundary
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J')).support :=
    mem_support_intersectionIdeal T.boundary
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') _ hdiv
  obtain ⟨C₁, hxC₁, hcomp₁⟩ := exists_isIrreducibleComponentOf_mem
    (↑(intersectionIdeal T.boundary
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J')).support :
        Set ↥T.scheme) _ hsupp
  have hC₁ : C₁ ∈ intersectionComponents T.boundary
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') :=
    (mem_intersectionComponents_iff _ _ _).2 hcomp₁
  have hord₁ : orderAlong T.ideal C₁
      = ((∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J',
          a i : ℕ) : ℕ∞) :=
    orderAlong_eq_sum_of_monomial hGeom hT hC₁ hxC₁ U hU a hmon
  have hcand₁ : IsCandidateComponent T.ideal T.mult T.boundary
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') C₁ := by
    unfold IsCandidateComponent
    refine ⟨rfl, hC₁, ?_⟩
    rw [hord₁, hsumeq]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsCandidateComponent T.ideal T.mult T.boundary r J C :=
    ⟨_, hcardpos, _, _, hcand₁⟩
  have hle := (minIndexCard_spec T.ideal T.mult T.boundary hex).2.2 _ hcardpos _ _ hcand₁
  have hcardJ' : J'.card = minIndexCard I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) := by
    have hc := hcand
    unfold IsCandidateComponent at hc
    exact hc.1
  have hcard2 : (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card + 1
      = J'.card :=
    card_preimageStrictTransformIndex_add_one_of_mem π (monomialCenter T.ideal T.mult T.boundary) T.boundary J' hnew
  rw [hr] at hcardJ'
  omega
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : Blowup.IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (monomialCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : MonomialCenter.IsLocallyMonomialTriple (blowupTriple T π q I'))
    (_h' : minIndexCard I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ≠ 0)
    (hr : minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      = minIndexCard T.ideal T.mult T.boundary)
    (hv : maxCandidateOrder I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      = maxCandidateOrder T.ideal T.mult T.boundary) :
    (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)).ncard
      < (maxOrderCandidatePairs T.ideal T.mult T.boundary).ncard := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hfinD : (maxOrderCandidatePairs T.ideal T.mult T.boundary).Finite :=
    finite_maxOrderCandidatePairs hGeom hT
  have hbest := (lexMaxIndices_spec hGeom hT h).1
  unfold IsMaxOrderIndexSet at hbest
  obtain ⟨C₀, hcand₀, hord₀⟩ := hbest
  have hC₀opt : C₀ ∈ centerComponents T.ideal T.mult T.boundary :=
    (mem_centerComponents_iff T.ideal T.mult T.boundary C₀).2 ⟨hcand₀, hord₀⟩
  have hp₀ : (lexMaxIndices T.ideal T.mult T.boundary, C₀)
      ∈ maxOrderCandidatePairs T.ideal T.mult T.boundary :=
    (mem_maxOrderCandidatePairs_iff T.ideal T.mult T.boundary _).2 ⟨hcand₀, hord₀⟩
  have hπ' : Blowup.IsBlowupAlongIdealSheaf π (componentUnionIdeal T.boundary (lexMaxIndices T.ideal T.mult T.boundary)
      (centerComponents T.ideal T.mult T.boundary)
      (isOpen_preimage_sUnion_centerComponents hGeom hT)) := by
    rw [← monomialCenter_eq_componentUnionIdeal hGeom hT h]
    exact hπ
  have htc := hGeom.transformed_components T hT.valid
    (lexMaxIndices T.ideal T.mult T.boundary)
    (centerComponents T.ideal T.mult T.boundary)
    (centerComponents_subset_intersectionComponents T.ideal T.mult T.boundary)
    (isOpen_preimage_sUnion_centerComponents hGeom hT) X' π hπ'
  rw [← monomialCenter_eq_componentUnionIdeal hGeom hT h] at htc
  have hkey : ∀ p ∈ maxOrderCandidatePairs I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary),
      ((preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)) ∈ maxOrderCandidatePairs T.ideal T.mult T.boundary) ∧
        closure (⇑π '' p.2) ∉ centerComponents T.ideal T.mult T.boundary ∧
        exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary ∉ p.1 ∧
        p.2 = closure ((⇑π ⁻¹' closure (⇑π '' p.2)) \
          (↑(Blowup.exceptionalIdeal π (monomialCenter T.ideal T.mult T.boundary)).support :
            Set ↥X')) := by
    intro p hp
    obtain ⟨hcand, hordmax⟩ := (mem_maxOrderCandidatePairs_iff I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) p).1 hp
    have hnew := exceptionalIndex_not_mem_of_orderAlong_eq_maxCandidateOrder hGeom hT h π q hπ I' hI' hT' hr hv
      hcand hordmax
    have hC'comp : p.2 ∈ intersectionComponents
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) p.1 := by
      have hc := hcand
      unfold IsCandidateComponent at hc
      tauto
    have hC'img : p.2 ∈ intersectionComponents
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
        ((preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1).image
          (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) := by
      rw [image_strictTransformIndex_preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1
        hnew]
      exact hC'comp
    have hgen : IsGenericPoint (isIrreducible_of_mem_intersectionComponents hC'img).genericPoint p.2 :=
      isGenericPoint_genericPoint_of_mem_intersectionComponents hC'img
    obtain ⟨hoff, C, hC, hCnot, hC'eq, hlast⟩ :=
      htc (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1) p.2 hC'img _ hgen
    have hCirr : IsIrreducible C := isIrreducible_of_mem_intersectionComponents hC
    have hCcl : IsClosed C := isClosed_intersectionComponents_of_mem hC
    have hgpC : IsGenericPoint hCirr.genericPoint C :=
      isGenericPoint_genericPoint_of_mem_intersectionComponents hC
    have hπgp : π (isIrreducible_of_mem_intersectionComponents hC'img).genericPoint = hCirr.genericPoint :=
      hlast _ hgpC
    have hclim : closure (⇑π '' p.2) = C := by
      rw [closure_image_genericPoint (f := ⇑π) π.continuous hgen, hπgp, hgpC]
    have hSirr : IsIrreducible (⇑π '' p.2) :=
      (isIrreducible_of_mem_intersectionComponents hC'img).image _ π.continuous.continuousOn
    have hcl2 : closure (⇑π '' p.2) = closure C := by
      rw [hclim, hCcl.closure_eq]
    have hordeq : orderAlong I' p.2 = orderAlong T.ideal C := by
      have h1 := orderAlong_transform_eq_of_genericPoint_not_mem_exceptional hGeom hT h π hπ I' hI' hC'img hoff
      rw [h1]
      exact orderAlong_eq_of_closure_eq T.ideal hSirr hCirr hcl2
    have hordC : orderAlong T.ideal C = maxCandidateOrder T.ideal T.mult T.boundary := by
      rw [← hordeq, hordmax, hv]
    refine ⟨?_, ?_, hnew, ?_⟩
    · refine (mem_maxOrderCandidatePairs_iff T.ideal T.mult T.boundary _).2 ⟨?_, ?_⟩
      · unfold IsCandidateComponent
        refine ⟨?_, ?_, ?_⟩
        · rw [card_preimageStrictTransformIndex_of_not_mem π (monomialCenter T.ideal T.mult T.boundary)
            T.boundary p.1 hnew]
          have hc := hcand
          unfold IsCandidateComponent at hc
          rw [hc.1]
          exact hr
        · rw [hclim]
          exact hC
        · rw [hclim, hordC]
          exact (maxCandidateOrder_spec hGeom hT h).2.2.1
      · rw [hclim, hordC]
    · rw [hclim]
      exact hCnot
    · rw [hclim]
      exact hC'eq
  have hinj : Set.InjOn
      (fun p : Finset (Fin (transformedBoundary π
          (monomialCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)))
      (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hnew1, hrep1⟩ := hkey p hp
    obtain ⟨-, -, hnew2, hrep2⟩ := hkey p' hp'
    have hJ : preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1
        = preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p'.1 :=
      congrArg Prod.fst heq
    have hC : closure (⇑π '' p.2) = closure (⇑π '' p'.2) := congrArg Prod.snd heq
    have hfst : p.1 = p'.1 := by
      rw [← image_strictTransformIndex_preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1
          hnew1,
        ← image_strictTransformIndex_preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p'.1
          hnew2,
        hJ]
    have hsnd : p.2 = p'.2 := by
      rw [hrep1, hC]
      exact hrep2.symm
    exact Prod.ext hfst hsnd
  have himg : (fun p : Finset (Fin (transformedBoundary π
        (monomialCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))
      ⊆ maxOrderCandidatePairs T.ideal T.mult T.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hkey p hp).1
  have hnotin : (lexMaxIndices T.ideal T.mult T.boundary, C₀) ∉
      (fun p : Finset (Fin (transformedBoundary π
          (monomialCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2))) ''
      (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) := by
    rintro ⟨p, hp, heq⟩
    have hsnd : closure (⇑π '' p.2) = C₀ := congrArg Prod.snd heq
    refine (hkey p hp).2.1 ?_
    rw [hsnd]
    exact hC₀opt
  have hss : (fun p : Finset (Fin (transformedBoundary π
        (monomialCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))
      ⊂ maxOrderCandidatePairs T.ideal T.mult T.boundary := by
    refine Set.ssubset_iff_subset_ne.2 ⟨himg, ?_⟩
    intro hEq
    apply hnotin
    rw [hEq]
    exact hp₀
  have hlt := Set.ncard_lt_ncard hss hfinD
  rwa [Set.InjOn.ncard_image hinj] at hlt
end FunctorialResolution.EmbeddedResolution
