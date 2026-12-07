-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.minIndexCard_blowupTripleAtCenterIdeal_eq_zero_or_centerInvariant_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:51:41.174484+00:00
-- url     : https://prove2.me/submissions/10e980aa-f4f9-425b-8a22-6094fd64420c

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_c1.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupFlatBaseChange
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_5b.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformFlatBaseChange
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_0b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialCenter
import Definitions.hex_cd.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BlowupAtMonomialCenter
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_cb.hex_32.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LexOrderEncoding
import Definitions.hex_95.hex_cb.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LocallyMonomial
import Definitions.hex_eb.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialNearPoint
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_61.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialCenterSmoothPullback
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_e7.hex_c8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_5f.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialInvariantDecrease
import Theorems.hex_b5.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_isLocallyMonomialTriple_blowupTripleAtCenterIdeal
import Theorems.hex_f0.hex_bd.Thm_AlgebraicGeometry_Scheme_IdealSheafData_mem_support_comap
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_89.hex_c2.Thm_FunctorialResolution_Blowup_blowup_isBlowupAlongIdealSheaf_proj
import Theorems.hex_39.hex_5b.Thm_FunctorialResolution_Blowup_comap_le_strictTransform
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
import Theorems.hex_d9.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_mem_sortedIndices
import Theorems.hex_db.hex_07.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackAlongIndex_val
import Theorems.hex_d8.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackIndexSymm_pullbackIndex
import Theorems.hex_04.hex_42.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackIndexSymm_val
import Theorems.hex_6b.hex_74.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackIndex_pullbackIndexSymm
import Theorems.hex_1f.hex_dd.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackIndex_val
import Theorems.hex_4f.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_sortedIndices_image_of_strictMono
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
import Theorems.hex_76.hex_20.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_boundary
import Theorems.hex_b8.hex_ad.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_ideal
import Theorems.hex_5c.hex_42.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_mult
import Theorems.hex_c0.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_scheme
import Theorems.hex_29.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_card_lexMaxIndices
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_ed.hex_20.Thm_FunctorialResolution_EmbeddedResolution_comap_le_strictTransform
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
import Theorems.hex_b2.hex_18.Thm_FunctorialResolution_EmbeddedResolution_exists_controlledTransform_monomialCenter
import Theorems.hex_6d.hex_67.Thm_FunctorialResolution_EmbeddedResolution_exists_isCandidateComponent_minIndexCard
import Theorems.hex_b4.hex_1b.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_intersectionComponents_of_mem_support
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_a4.hex_17.Thm_FunctorialResolution_EmbeddedResolution_isGenericPoint_genericPoint_of_mem_intersectionComponents
import Theorems.hex_90.hex_23.Thm_FunctorialResolution_EmbeddedResolution_lexMaxIndices_spec
import Theorems.hex_5b.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_maxCandidateOrder_spec
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_99.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_mem_preimageStrictTransformIndex_iff
import Theorems.hex_50.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_mem_support_iff_stalkIdeal_ne_top
import Theorems.hex_ae.hex_60.Thm_FunctorialResolution_EmbeddedResolution_mem_support_intersectionIdeal
import Theorems.hex_79.hex_7e.Thm_FunctorialResolution_EmbeddedResolution_minIndexCard_spec
import Theorems.hex_fc.hex_97.Thm_FunctorialResolution_EmbeddedResolution_monomialCenterSet_eq_sUnion_centerComponents
import Theorems.hex_6b.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_monomialCenter_eq_componentUnionIdeal
import Theorems.hex_53.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_orderAlong_eq_orderAt_of_mem_intersectionComponents
import Theorems.hex_ec.hex_94.Thm_FunctorialResolution_EmbeddedResolution_orderAlong_eq_sum_of_monomial
import Theorems.hex_96.hex_50.Thm_FunctorialResolution_EmbeddedResolution_orderAlong_transform_add_mult_of_exceptionalIndex_mem
import Theorems.hex_09.hex_03.Thm_FunctorialResolution_EmbeddedResolution_orderAt_eq_of_stalkIdeal_eq
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_81.hex_65.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_mul
import Theorems.hex_e3.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_pow
import Theorems.hex_34.hex_43.Thm_FunctorialResolution_EmbeddedResolution_strictTransformIndex_val
import Theorems.hex_f5.hex_05.Thm_FunctorialResolution_EmbeddedResolution_subset_support_iff_mem_of_mem_intersectionComponents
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackAlongIndex_val
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackIndexSymm_pullbackIndex
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackIndexSymm_val
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackIndex_pullbackIndexSymm
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackIndex_val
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_scheme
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


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem orderAt_controlledTransform_eq_of_notMem_support (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}}
    (hT : MonomialCenter.IsLocallyMonomialTriple T) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (Z : T.scheme.IdealSheafData) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π) (x' : ↥X')
    (hx' : x' ∉ (Z.comap π).support) :
    orderAt I' x' = orderAt T.ideal (π x') := by
  have h1 : stalkIdeal (Z.comap π) x' = 1 := by
    rw [Ideal.one_eq_top]
    by_contra hc
    exact hx' ((mem_support_iff_stalkIdeal_ne_top _ _).2 hc)
  have h2 : stalkIdeal (T.ideal.comap π) x' = stalkIdeal I' x' := by
    rw [← hI', stalkIdeal_mul, stalkIdeal_pow, h1, one_pow, one_mul]
  have h3 : orderAt I' x' = orderAt (T.ideal.comap π) x' :=
    orderAt_eq_of_stalkIdeal_eq h2.symm
  rw [h3]
  exact hGeom.orderAt_comap_off_exceptional T hT.valid _ π Z hπ x'
    (by rw [Blowup.exceptionalIdeal_eq_comap]; exact hx') T.ideal
private theorem get_transformedBoundary_strictTransformIndex_eq_strictTransform {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (transformedBoundary π Z L).get (strictTransformIndex π Z L j) = Blowup.strictTransform π Z (L.get j) := by
  simp [transformedBoundary, List.get_eq_getElem, strictTransformIndex_val, j.isLt]
private theorem get_transformedBoundary_exceptionalIndex_eq_comap {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (transformedBoundary π Z L).get (exceptionalIndex π Z L) = Z.comap π := by
  have hlen : (transformedBoundary π Z L).length = L.length + 1 :=
    transformedBoundary_length π Z L
  have hg2 : (transformedBoundary π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = Blowup.exceptionalIdeal π Z := by
    simp [transformedBoundary, List.get_eq_getElem]
  have hfin : exceptionalIndex π Z L = Fin.cast hlen.symm (Fin.last L.length) := by
    apply Fin.val_injective
    simp [exceptionalIndex_val]
  rw [hfin, hg2, Blowup.exceptionalIdeal_eq_comap]
private theorem injective_strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (strictTransformIndex π Z L) := by
  intro i j hij
  apply Fin.val_injective
  have h := congrArg (fun z : Fin (transformedBoundary π Z L).length => (z : ℕ)) hij
  simpa [strictTransformIndex_val] using h
private theorem strictMono_strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : StrictMono (strictTransformIndex π Z L) := by
  intro i j hij
  rw [Fin.lt_def, strictTransformIndex_val, strictTransformIndex_val]
  exact hij
private theorem sortedIndices_image_strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (S : Finset (Fin L.length)) :
    MonomialCenter.sortedIndices (Finset.image (strictTransformIndex π Z L) S)
      = MonomialCenter.sortedIndices S := by
  rw [MonomialCenter.sortedIndices_image_of_strictMono (strictTransformIndex π Z L)
    (strictMono_strictTransformIndex π Z L) S]
  simp only [strictTransformIndex_val]
  rfl
private theorem image_strictTransformIndex_preimageStrictTransformIndex_eq_erase {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) :
    Finset.image (strictTransformIndex π Z L) (preimageStrictTransformIndex π Z L J') = J'.erase (exceptionalIndex π Z L) := by
  classical
  have hlen : (transformedBoundary π Z L).length = L.length + 1 :=
    transformedBoundary_length π Z L
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_erase.2 ⟨?_, (mem_preimageStrictTransformIndex_iff π Z L J' j).1 hj⟩
    intro hc
    have h1 : ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ) = L.length := by
      rw [hc, exceptionalIndex_val]
    rw [strictTransformIndex_val] at h1
    exact absurd h1 (Nat.ne_of_lt j.isLt)
  · intro hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hi
    have h1 : (i : ℕ) < (transformedBoundary π Z L).length := i.isLt
    have h2 : (i : ℕ) ≠ L.length := by
      intro hc
      exact hne (Fin.val_injective (by rw [hc, exceptionalIndex_val]))
    have hlt : (i : ℕ) < L.length := by omega
    have hid : strictTransformIndex π Z L ⟨(i : ℕ), hlt⟩ = i := Fin.val_injective (by rw [strictTransformIndex_val])
    refine Finset.mem_image.2 ⟨⟨(i : ℕ), hlt⟩, ?_, hid⟩
    exact (mem_preimageStrictTransformIndex_iff π Z L J' ⟨(i : ℕ), hlt⟩).2 (by rw [hid]; exact hmem)
private theorem sum_lt_mult_of_card_lt_minIndexCard (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}}
    (hT : MonomialCenter.IsLocallyMonomialTriple T) {x : ↥T.scheme} {U : T.scheme.Opens}
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (hmon : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (S : Finset (Fin T.boundary.length)) (hS : ∀ j ∈ S, x ∈ (T.boundary.get j).support)
    (hcard : S.card < minIndexCard T.ideal T.mult T.boundary) :
    ∑ j ∈ S, a j < T.mult := by
  classical
  by_contra hc
  push Not at hc
  have hxsupp : x ∈ (↑(intersectionIdeal T.boundary S).support : Set ↥T.scheme) :=
    mem_support_intersectionIdeal T.boundary S x hS
  obtain ⟨C, hxC, hC⟩ := exists_mem_intersectionComponents_of_mem_support T.boundary S x hxsupp
  have hord : orderAlong T.ideal C = ((∑ j ∈ S, a j : ℕ) : ℕ∞) :=
    orderAlong_eq_sum_of_monomial hGeom hT hC hxC U hxU a hmon
  have hcand : IsCandidateComponent T.ideal T.mult T.boundary S.card S C :=
    ⟨rfl, hC, by rw [hord]; exact_mod_cast hc⟩
  have hone : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hp
    · exfalso
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      rw [hS0, Finset.sum_empty] at hc
      have hm1 : 1 ≤ T.mult := hT.valid.one_le_mult
      omega
    · exact hp
  have hle := (minIndexCard_spec T.ideal T.mult T.boundary ⟨S.card, hone, S, C, hcand⟩).2.2
    S.card hone S C hcand
  omega
private theorem exists_mem_intersectionComponents_orderAlong_eq (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}}
    (hT : MonomialCenter.IsLocallyMonomialTriple T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (hZ : Z = componentUnionIdeal T.boundary (lexMaxIndices T.ideal T.mult T.boundary)
      (centerComponents T.ideal T.mult T.boundary)
      (isOpen_preimage_sUnion_centerComponents hGeom hT))
    (hπ : Blowup.IsBlowupAlongIdealSheaf π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π)
    (J' : Finset (Fin (transformedBoundary π Z T.boundary).length))
    (hnew : exceptionalIndex π Z T.boundary ∉ J') {C' : Set ↥X'}
    (hC' : C' ∈ intersectionComponents (transformedBoundary π Z T.boundary) J') :
    ∃ C : Set ↥T.scheme,
      C ∈ intersectionComponents T.boundary (preimageStrictTransformIndex π Z T.boundary J') ∧
        C ∉ centerComponents T.ideal T.mult T.boundary ∧
        orderAlong I' C' = orderAlong T.ideal C := by
  classical
  have himg := (image_strictTransformIndex_preimageStrictTransformIndex_eq_erase π Z T.boundary J').trans
    (Finset.erase_eq_of_notMem hnew)
  subst hZ
  obtain ⟨hoff, C, hC, hCnot, -, hgen⟩ :=
    hGeom.transformed_components T hT.valid (lexMaxIndices T.ideal T.mult T.boundary)
      (centerComponents T.ideal T.mult T.boundary)
      (centerComponents_subset_intersectionComponents _ _ _)
      (isOpen_preimage_sUnion_centerComponents hGeom hT) X' π hπ
      (preimageStrictTransformIndex π _ T.boundary J') C' (by rw [himg]; exact hC')
      (isIrreducible_of_mem_intersectionComponents hC').genericPoint
      (isGenericPoint_genericPoint_of_mem_intersectionComponents hC')
  refine ⟨C, hC, hCnot, ?_⟩
  have hπgen : π (isIrreducible_of_mem_intersectionComponents hC').genericPoint
      = (isIrreducible_of_mem_intersectionComponents hC).genericPoint :=
    hgen _ (isGenericPoint_genericPoint_of_mem_intersectionComponents hC)
  rw [orderAlong_eq_orderAt_of_mem_intersectionComponents I' hC', orderAlong_eq_orderAt_of_mem_intersectionComponents T.ideal hC,
    ← hπgen]
  refine orderAt_controlledTransform_eq_of_notMem_support hGeom hT π _ hπ I' hI' _ ?_
  rw [Blowup.exceptionalIdeal_eq_comap] at hoff
  exact hoff
private theorem minIndexCard_le_card_add_one_of_exceptionalIndex_mem (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}}
    (hT : MonomialCenter.IsLocallyMonomialTriple T) (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : Blowup.IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((monomialCenter T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : MonomialCenter.IsLocallyMonomialTriple (blowupTriple T π q I'))
    (J' : Finset (Fin (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
      T.boundary).length))
    (hnew : exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ intersectionComponents (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
      T.boundary) J')
    (hord : (T.mult : ℕ∞) ≤ orderAlong I' C') :
    minIndexCard T.ideal T.mult T.boundary
        ≤ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card + 1 ∧
      ((preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card
          < minIndexCard T.ideal T.mult T.boundary →
        orderAlong I' C' < maxCandidateOrder T.ideal T.mult T.boundary) := by
  classical
  have hgenericPtC : IsGenericPoint (isIrreducible_of_mem_intersectionComponents hC').genericPoint C' :=
    isGenericPoint_genericPoint_of_mem_intersectionComponents hC'
  have hξmem : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈ C' := by
    have h0 : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
        closure ({(isIrreducible_of_mem_intersectionComponents hC').genericPoint} : Set ↥X') :=
      subset_closure rfl
    rwa [hgenericPtC] at h0
  have hdiv : ∀ i : Fin (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
      T.boundary).length, i ∈ J' →
      C' ⊆ (↑((transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
        T.boundary).get i).support : Set ↥X') := by
    intro i hi
    exact (hGeom.components_subset_divisor_iff (blowupTriple T π q I') hT'.valid J' C' hC' i).2 hi
  have hξE : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
      ((monomialCenter T.ideal T.mult T.boundary).comap π).support := by
    have h1 := hdiv _ hnew
    rw [get_transformedBoundary_exceptionalIndex_eq_comap] at h1
    exact h1 hξmem
  have hπξ : π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
      (monomialCenter T.ideal T.mult T.boundary).support :=
    Scheme.IdealSheafData.mem_support_comap.1 hξE
  have hπξset : π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
      (↑(monomialCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) := hπξ
  rw [support_monomialCenter hGeom hT h, monomialCenterSet_eq_sUnion_centerComponents] at hπξset
  obtain ⟨C₀, hC₀opt, hmem₀⟩ := hπξset
  have hcoS : π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈ orderAtLeastLocus T.ideal T.mult :=
    support_monomialCenter_subset_orderAtLeastLocus hGeom hT h hπξ
  obtain ⟨U, hU, a, hmon⟩ := hT.monomialNear _ hcoS
  have hkey := orderAlong_transform_add_mult_of_exceptionalIndex_mem hGeom hT h π q hπ I' hI' hT' hnew hC'
    U hU a hmon hC₀opt hmem₀
  have hC₀comp : C₀ ∈ intersectionComponents T.boundary (lexMaxIndices T.ideal T.mult T.boundary) :=
    centerComponents_subset_intersectionComponents _ _ _ hC₀opt
  have hordC₀ : orderAlong T.ideal C₀
      = ((∑ j ∈ lexMaxIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    orderAlong_eq_sum_of_monomial hGeom hT hC₀comp hmem₀ U hU a hmon
  have hmaxC₀ : orderAlong T.ideal C₀ = maxCandidateOrder T.ideal T.mult T.boundary :=
    ((mem_centerComponents_iff _ _ _ C₀).1 hC₀opt).2
  rw [hordC₀] at hkey
  obtain ⟨S1, hS1⟩ : ∃ s : ℕ, s = ∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary)
      T.boundary J', a i := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ s : ℕ, s = ∑ j ∈ lexMaxIndices T.ideal T.mult T.boundary, a j :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2] at hkey
  have hltop : orderAlong I' C' < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (le_top : ((S1 : ℕ∞) + (S2 : ℕ∞)) ≤ ⊤) ?_)
    · rw [← hkey]
      exact le_self_add
    · intro hc
      have hcc : ((S1 + S2 : ℕ) : ℕ∞) = ⊤ := by rw [Nat.cast_add]; exact hc
      simp at hcc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hltop)
  have hnm : n + T.mult = S1 + S2 := by
    have hc2 : ((n + T.mult : ℕ) : ℕ∞) = ((S1 + S2 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_add, hn]
      exact hkey
    exact_mod_cast hc2
  have hmn : T.mult ≤ n := by
    have hc3 : ((T.mult : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by rw [hn]; exact hord
    exact_mod_cast hc3
  by_cases hk : (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card
      < minIndexCard T.ideal T.mult T.boundary
  · have holdsub : ∀ j ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J',
        π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      have h1 := hdiv _ ((mem_preimageStrictTransformIndex_iff _ _ _ _ j).1 hj)
      rw [get_transformedBoundary_strictTransformIndex_eq_strictTransform] at h1
      have h2 : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
          (Blowup.strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get j)).support := h1 hξmem
      have h3 : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
          ((T.boundary.get j).comap π).support :=
        Scheme.IdealSheafData.support_antitone (comap_le_strictTransform π _ _) h2
      exact Scheme.IdealSheafData.mem_support_comap.1 h3
    have hp : S1 < T.mult := by
      rw [hS1]
      exact sum_lt_mult_of_card_lt_minIndexCard hGeom hT hU a hmon _ holdsub hk
    have hcardch : (lexMaxIndices T.ideal T.mult T.boundary).card
        = minIndexCard T.ideal T.mult T.boundary := card_lexMaxIndices hGeom hT h
    have hchsub : ∀ j ∈ lexMaxIndices T.ideal T.mult T.boundary,
        π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      exact (subset_support_iff_mem_of_mem_intersectionComponents hGeom hT hC₀comp j).2 hj hmem₀
    obtain ⟨j₀, hj₀ch, hj₀old⟩ : ∃ j₀ ∈ lexMaxIndices T.ideal T.mult T.boundary,
        j₀ ∉ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J' := by
      by_contra hc
      push Not at hc
      have hsub : lexMaxIndices T.ideal T.mult T.boundary
          ⊆ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J' :=
        fun j hj => hc j hj
      have hcc := Finset.card_le_card hsub
      omega
    have herase : (∑ j ∈ (lexMaxIndices T.ideal T.mult T.boundary).erase j₀, a j) < T.mult := by
      refine sum_lt_mult_of_card_lt_minIndexCard hGeom hT hU a hmon _
        (fun j hj => hchsub j (Finset.mem_of_mem_erase hj)) ?_
      have hce := Finset.card_erase_of_mem hj₀ch
      omega
    have hsplit : (∑ j ∈ (lexMaxIndices T.ideal T.mult T.boundary).erase j₀, a j) + a j₀ = S2 := by
      rw [hS2]
      exact Finset.sum_erase_add _ _ hj₀ch
    have hSge : T.mult ≤ ∑ j ∈ insert j₀ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary)
        T.boundary J'), a j := by
      rw [Finset.sum_insert hj₀old, ← hS1]
      omega
    have hmemsupp : π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
        (↑(intersectionIdeal T.boundary (insert j₀ (preimageStrictTransformIndex π
          (monomialCenter T.ideal T.mult T.boundary) T.boundary J'))).support : Set ↥T.scheme) := by
      refine mem_support_intersectionIdeal T.boundary _ _ ?_
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · exact hchsub _ hj₀ch
      · exact holdsub _ hj2
    obtain ⟨C, hxC, hCcomp⟩ :=
      exists_mem_intersectionComponents_of_mem_support T.boundary _ _ hmemsupp
    have hordC : orderAlong T.ideal C
        = ((∑ j ∈ insert j₀ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary)
            T.boundary J'), a j : ℕ) : ℕ∞) :=
      orderAlong_eq_sum_of_monomial hGeom hT hCcomp hxC U hU a hmon
    have hcand : IsCandidateComponent T.ideal T.mult T.boundary
        (insert j₀ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J')).card
        (insert j₀ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J')) C :=
      ⟨rfl, hCcomp, by rw [hordC]; exact_mod_cast hSge⟩
    have hone : 1 ≤ (insert j₀ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary)
        T.boundary J')).card := Finset.card_pos.2 ⟨j₀, Finset.mem_insert_self _ _⟩
    have hminle := (minIndexCard_spec T.ideal T.mult T.boundary ⟨_, hone, _, _, hcand⟩).2.2
      _ hone _ _ hcand
    have hcardS : (insert j₀ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary)
        T.boundary J')).card
        ≤ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card + 1 :=
      Finset.card_insert_le _ _
    refine ⟨by omega, fun _ => ?_⟩
    rw [← hn, ← hmaxC₀, hordC₀, ← hS2]
    have hlt : n < S2 := by omega
    exact_mod_cast hlt
  · exact ⟨by omega, fun hc => absurd hc hk⟩
private theorem minIndexCard_lt_or_maxCandidateOrder_lt_of_isBlowupAlongIdealSheaf (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}}
    (hT : MonomialCenter.IsLocallyMonomialTriple T) (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hZp : monomialCenter T.ideal T.mult T.boundary =
      componentUnionIdeal T.boundary (lexMaxIndices T.ideal T.mult T.boundary)
        (centerComponents T.ideal T.mult T.boundary)
        (isOpen_preimage_sUnion_centerComponents hGeom hT))
    (hπ : Blowup.IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((monomialCenter T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : MonomialCenter.IsLocallyMonomialTriple (blowupTriple T π q I'))
    (h' : minIndexCard I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ≠ 0) :
    minIndexCard T.ideal T.mult T.boundary
        < minIndexCard I' T.mult
          (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ∨
      (minIndexCard T.ideal T.mult T.boundary
          = minIndexCard I' T.mult
            (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ∧
        (maxCandidateOrder I' T.mult
              (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
            < maxCandidateOrder T.ideal T.mult T.boundary ∨
          (maxCandidateOrder T.ideal T.mult T.boundary
              = maxCandidateOrder I' T.mult
                (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ∧
            List.Lex (· < ·)
              (MonomialCenter.sortedIndices (lexMaxIndices T.ideal T.mult T.boundary))
              (MonomialCenter.sortedIndices
                (lexMaxIndices I' T.mult
                  (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
                    T.boundary)))))) := by
  classical
  have hA : ∀ (J' : Finset (Fin (transformedBoundary π
        (monomialCenter T.ideal T.mult T.boundary) T.boundary).length)) (C' : Set ↥X'),
      C' ∈ intersectionComponents (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
        T.boundary) J' →
      (T.mult : ℕ∞) ≤ orderAlong I' C' → 1 ≤ J'.card →
      minIndexCard T.ideal T.mult T.boundary ≤ J'.card := by
    intro J' C' hmem hordJ hone
    by_cases hnew : exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary ∈ J'
    · have hx := minIndexCard_le_card_add_one_of_exceptionalIndex_mem hGeom hT h π q hπ I' hI' hT' J' hnew hmem
        hordJ
      have hcarde := Finset.card_erase_of_mem hnew
      have himg := image_strictTransformIndex_preimageStrictTransformIndex_eq_erase π (monomialCenter T.ideal T.mult T.boundary)
        T.boundary J'
      have hcimg : (Finset.image (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
            (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J')).card
          = (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (injective_strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      rw [himg] at hcimg
      have h1 := hx.1
      omega
    · obtain ⟨C, hC, -, hordeq⟩ :=
        exists_mem_intersectionComponents_orderAlong_eq hGeom hT π (monomialCenter T.ideal T.mult T.boundary)
          hZp hπ I' hI' J' hnew hmem
      have himg := (image_strictTransformIndex_preimageStrictTransformIndex_eq_erase π (monomialCenter T.ideal T.mult T.boundary) T.boundary
        J').trans (Finset.erase_eq_of_notMem hnew)
      have hcimg : (Finset.image (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
            (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J')).card
          = (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (injective_strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      rw [himg] at hcimg
      have hcand : IsCandidateComponent T.ideal T.mult T.boundary
          (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card
          (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') C :=
        ⟨rfl, hC, by rw [← hordeq]; exact hordJ⟩
      have hone' : 1 ≤ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary)
          T.boundary J').card := by omega
      have hle := (minIndexCard_spec T.ideal T.mult T.boundary ⟨_, hone', _, _, hcand⟩).2.2
        _ hone' _ _ hcand
      omega
  obtain ⟨J₁, C₁, hcand₁⟩ := exists_isCandidateComponent_minIndexCard I' T.mult
    (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) h'
  have hsplit₁ : J₁.card = minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ∧
      C₁ ∈ intersectionComponents (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
        T.boundary) J₁ ∧ (T.mult : ℕ∞) ≤ orderAlong I' C₁ := hcand₁
  obtain ⟨hcard₁, hmem₁, hord₁⟩ := hsplit₁
  have hone₁ : 1 ≤ J₁.card := by
    rw [hcard₁]
    exact Nat.pos_of_ne_zero h'
  have hAle : minIndexCard T.ideal T.mult T.boundary
      ≤ minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) := by
    rw [← hcard₁]
    exact hA J₁ C₁ hmem₁ hord₁ hone₁
  rcases lt_or_eq_of_le hAle with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  have hbest' : ∃ C : Set ↥X',
      IsCandidateComponent I' T.mult
          (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
          (minIndexCard I' T.mult
            (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))
          (lexMaxIndices I' T.mult
            (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) C ∧
        orderAlong I' C = maxCandidateOrder I' T.mult
          (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) :=
    (lexMaxIndices_spec hGeom hT' h').1
  obtain ⟨C', hcand', hordC'⟩ := hbest'
  have hsplit' : (lexMaxIndices I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)).card
        = minIndexCard I' T.mult
          (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ∧
      C' ∈ intersectionComponents (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
        (lexMaxIndices I' T.mult
          (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) ∧
      (T.mult : ℕ∞) ≤ orderAlong I' C' := hcand'
  obtain ⟨hcardc', hmemc', hordc'⟩ := hsplit'
  by_cases hnew : exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary ∈
      lexMaxIndices I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
  · left
    have hx := minIndexCard_le_card_add_one_of_exceptionalIndex_mem hGeom hT h π q hπ I' hI' hT' _ hnew hmemc'
      hordc'
    have hcarde := Finset.card_erase_of_mem hnew
    have himg := image_strictTransformIndex_preimageStrictTransformIndex_eq_erase π (monomialCenter T.ideal T.mult T.boundary) T.boundary
      (lexMaxIndices I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))
    have hcimg : (Finset.image (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
          (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
            (lexMaxIndices I' T.mult
              (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
            (lexMaxIndices I' T.mult
              (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (injective_strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
    rw [himg] at hcimg
    have hmin' : minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ≠ 0 := h'
    have hpos : 1 ≤ (lexMaxIndices I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)).card := by
      rw [hcardc']
      exact Nat.pos_of_ne_zero hmin'
    have hlt2 : (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
        (lexMaxIndices I' T.mult
          (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))).card
        < minIndexCard T.ideal T.mult T.boundary := by omega
    rw [← hordC']
    exact hx.2 hlt2
  · obtain ⟨C, hC, hCnot, hordeq⟩ :=
      exists_mem_intersectionComponents_orderAlong_eq hGeom hT π (monomialCenter T.ideal T.mult T.boundary)
        hZp hπ I' hI' _ hnew hmemc'
    have himgc := (image_strictTransformIndex_preimageStrictTransformIndex_eq_erase π (monomialCenter T.ideal T.mult T.boundary) T.boundary
      (lexMaxIndices I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))).trans
      (Finset.erase_eq_of_notMem hnew)
    have hcimg : (Finset.image (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
          (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
            (lexMaxIndices I' T.mult
              (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
            (lexMaxIndices I' T.mult
              (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (injective_strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
    rw [himgc] at hcimg
    have hcardJ : (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
        (lexMaxIndices I' T.mult
          (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))).card
        = minIndexCard T.ideal T.mult T.boundary := by
      rw [← hcimg, hcardc']
      exact heq.symm
    have hmC : (T.mult : ℕ∞) ≤ orderAlong T.ideal C := by
      rw [← hordeq]
      exact hordc'
    have hcandJ : IsCandidateComponent T.ideal T.mult T.boundary
        (minIndexCard T.ideal T.mult T.boundary)
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
          (lexMaxIndices I' T.mult
            (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))) C :=
      ⟨hcardJ, hC, hmC⟩
    have hvle : maxCandidateOrder I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
        ≤ maxCandidateOrder T.ideal T.mult T.boundary := by
      rw [← hordC', hordeq]
      exact (maxCandidateOrder_spec hGeom hT h).2.1 _ _ hcandJ
    rcases lt_or_eq_of_le hvle with hv | hv
    · exact Or.inl hv
    refine Or.inr ⟨hv.symm, ?_⟩
    have hordC2 : orderAlong T.ideal C = maxCandidateOrder T.ideal T.mult T.boundary := by
      rw [← hordeq, hordC', hv]
    have hbestJ : IsMaxOrderIndexSet T.ideal T.mult T.boundary
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
          (lexMaxIndices I' T.mult
            (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))) :=
      ⟨C, hcandJ, hordC2⟩
    have hnotlex := (lexMaxIndices_spec hGeom hT h).2 _ hbestJ
    have hsp : MonomialCenter.sortedIndices (lexMaxIndices I' T.mult
          (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))
        = MonomialCenter.sortedIndices
          (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
            (lexMaxIndices I' T.mult
              (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))) := by
      conv_lhs => rw [← himgc]
      exact sortedIndices_image_strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary)
        T.boundary _
    rcases trichotomous_of (List.Lex (· < ·))
        (MonomialCenter.sortedIndices (lexMaxIndices T.ideal T.mult T.boundary))
        (MonomialCenter.sortedIndices
          (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
            (lexMaxIndices I' T.mult
              (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))))
      with hlex | hlexeq | hlex
    · rw [hsp]
      exact hlex
    · exfalso
      have hJeq : preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
            (lexMaxIndices I' T.mult
              (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))
          = lexMaxIndices T.ideal T.mult T.boundary := by
        ext j
        constructor
        · intro hj
          have h1 : (j : ℕ) ∈ MonomialCenter.sortedIndices
              (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary
                (lexMaxIndices I' T.mult
                  (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
                    T.boundary))) := (MonomialCenter.mem_sortedIndices _ _).2 ⟨j, hj, rfl⟩
          rw [← hlexeq] at h1
          obtain ⟨j2, hj2, hvv⟩ := (MonomialCenter.mem_sortedIndices _ _).1 h1
          have hje : j2 = j := Fin.val_injective hvv
          rwa [hje] at hj2
        · intro hj
          have h1 : (j : ℕ) ∈ MonomialCenter.sortedIndices
              (lexMaxIndices T.ideal T.mult T.boundary) :=
            (MonomialCenter.mem_sortedIndices _ _).2 ⟨j, hj, rfl⟩
          rw [hlexeq] at h1
          obtain ⟨j2, hj2, hvv⟩ := (MonomialCenter.mem_sortedIndices _ _).1 h1
          have hje : j2 = j := Fin.val_injective hvv
          rwa [hje] at hj2
      apply hCnot
      refine (mem_centerComponents_iff _ _ _ C).2 ⟨⟨?_, ?_, ?_⟩, hordC2⟩
      · exact card_lexMaxIndices hGeom hT h
      · rw [← hJeq]
        exact hC
      · exact hmC
    · exact absurd hlex hnotlex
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
    (h : minIndexCard T.ideal T.mult T.boundary ≠ 0) :
    minIndexCard (blowupTripleAtCenterIdeal T).ideal (blowupTripleAtCenterIdeal T).mult
        (blowupTripleAtCenterIdeal T).boundary = 0 ∨
      MonomialCenter.CenterInvariant.Lt (MonomialCenter.centerInvariant T.ideal T.mult T.boundary)
        (MonomialCenter.centerInvariant (blowupTripleAtCenterIdeal T).ideal (blowupTripleAtCenterIdeal T).mult
          (blowupTripleAtCenterIdeal T).boundary) := by
  classical
  by_cases h' : minIndexCard (blowupTripleAtCenterIdeal T).ideal (blowupTripleAtCenterIdeal T).mult
      (blowupTripleAtCenterIdeal T).boundary = 0
  · exact Or.inl h'
  refine Or.inr ?_
  have hT' : MonomialCenter.IsLocallyMonomialTriple
      (blowupTriple T (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary))
        (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary) ≫ T.structMap)
        (residualByPow (T.ideal.comap (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary)))
          ((monomialCenter T.ideal T.mult T.boundary).comap
            (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary))) T.mult)) :=
    isLocallyMonomialTriple_blowupTripleAtCenterIdeal hGeom hT h
  have hI' : ((monomialCenter T.ideal T.mult T.boundary).comap
        (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary))) ^ T.mult *
      residualByPow (T.ideal.comap (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary)))
        ((monomialCenter T.ideal T.mult T.boundary).comap
          (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary))) T.mult
      = T.ideal.comap (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary)) :=
    pow_mul_residualByPow _ _ _ (exists_controlledTransform_monomialCenter hGeom hT h)
  exact minIndexCard_lt_or_maxCandidateOrder_lt_of_isBlowupAlongIdealSheaf hGeom hT h
    (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary))
    (Blowup.blowup.proj (monomialCenter T.ideal T.mult T.boundary) ≫ T.structMap)
    (monomialCenter_eq_componentUnionIdeal hGeom hT h) (Blowup.blowup.isBlowupAlongIdealSheaf_proj _) _ hI' hT' h'
end FunctorialResolution.EmbeddedResolution
