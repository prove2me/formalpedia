-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.isMonomialIn_of_exceptionalIdeal_pow_mul_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:43:32.831146+00:00
-- url     : https://prove2.me/submissions/cfce15a9-63e9-4196-b9b1-e7978a091435

import Mathlib
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_63.hex_73.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtMultiplicativity
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_a3.hex_28.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_GeometryHypotheses
import Definitions.hex_da.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MaxOrder
import Definitions.hex_50.hex_b9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MonomialSplittingFunctoriality
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_2c.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequencePrefix
import Definitions.hex_8c.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CoordinateSubspaceIdeal
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_16.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialSplitting
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_48.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IrreducibleComponentsAlongSequence
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_e7.hex_c8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_3a.hex_f3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceTransforms
import Definitions.hex_3e.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SmoothComponentsDisjoint
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_e8.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MonomialFactorTransform
import Theorems.hex_1f.hex_04.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_baseField
import Theorems.hex_00.hex_fb.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_scheme
import Theorems.hex_20.hex_53.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_structureMorphism
import Theorems.hex_76.hex_23.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_ideal
import Theorems.hex_32.hex_28.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_mult
import Theorems.hex_d0.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_boundary
import Theorems.hex_0b.hex_2f.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_comap_mul_ffd4b47c5064b9ee
import Theorems.hex_98.hex_48.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_pow
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_09.hex_77.Thm_FunctorialResolution_Blowup_IsLocallyGeneratedByNonZeroDivisor_pow
import Theorems.hex_b3.hex_f6.Thm_FunctorialResolution_Blowup_comap_eq_top_of_notMem_support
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
import Theorems.hex_a9.hex_92.Thm_FunctorialResolution_EmbeddedResolution_MonomialChart_orderAt_boundary_eq_one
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
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_df.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_irreducibleComponentsDisjointOfSmooth
import Theorems.hex_9f.hex_de.Thm_FunctorialResolution_EmbeddedResolution_isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal
import Theorems.hex_9b.hex_a5.Thm_FunctorialResolution_EmbeddedResolution_isMonomialIn_iff_forall_exists_mem_closure
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_d9.hex_19.Thm_FunctorialResolution_EmbeddedResolution_mem_orderAtLeastLocus_iff
import Theorems.hex_15.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_mem_orderAtLeastLocus_one_iff
import Theorems.hex_a5.hex_61.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_subset_orderAtLeastLocus_pow
import Theorems.hex_ee.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_orderAt_comap_of_isOpenImmersion
import Theorems.hex_26.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_orderAt_eq_zero_iff_not_mem_support
import Theorems.hex_7c.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_orderAt_le_of_le
import Theorems.hex_ea.hex_79.Thm_FunctorialResolution_EmbeddedResolution_orderAt_mul
import Theorems.hex_f5.hex_48.Thm_FunctorialResolution_EmbeddedResolution_orderAt_top
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_1e.hex_54.Thm_FunctorialResolution_EmbeddedResolution_unitMultiIndex_apply
import Theorems.hex_1c.hex_9e.Thm_P2M_FunctorialResolution_Blowup_IsLocallyGeneratedByNonZeroDivisor_eq_of_mul_eq_mul_comap_opens__2329849a1a17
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


attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.withIdealAndMult_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.withIdealAndMult_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.withIdealAndMult_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.withIdealAndMult_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.withIdealAndMult_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.withIdealAndMult_boundary
section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
section
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
end
section
variable {A B : Scheme.{u}}
private theorem support_comap_coe {A' B' : Scheme.{u}} (f : A' ⟶ B') (I : B'.IdealSheafData) :
    (↑(I.comap f).support : Set ↥A') = ⇑f.base ⁻¹' (↑I.support : Set ↥B') := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  rfl
private theorem comap_homOfLE {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    (D : Y.IdealSheafData) : (D.comap V.ι).comap (Y.homOfLE h) = D.comap U.ι := by
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
private theorem comap_homOfLE_mem_closure_comap {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {U V : Y.Opens} (h : U ≤ V) :
    ∀ y ∈ Submonoid.closure ((fun D : Y.IdealSheafData => D.comap V.ι) '' {D | D ∈ E}),
      y.comap (Y.homOfLE h) ∈
        Submonoid.closure ((fun D : Y.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem D hD =>
      obtain ⟨D₀, hD₀, rfl⟩ := hD
      rw [comap_homOfLE]
      exact Submonoid.subset_closure ⟨D₀, hD₀, rfl⟩
  | one =>
      rw [comap_one]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.comap_mul]
      exact mul_mem iha ihb
private theorem exists_opens_forall_comap_mem_closure {Y : Scheme.{u}} (L2 : List Y.IdealSheafData) :
    ∀ (L : List Y.IdealSheafData), (∀ D ∈ L, IsMonomialIn L2 D) → ∀ x : ↥Y,
      ∃ V : Y.Opens, x ∈ V ∧ ∀ D ∈ L, D.comap V.ι ∈
        Submonoid.closure ((fun D' : Y.IdealSheafData => D'.comap V.ι) '' {D' | D' ∈ L2}) := by
  intro L
  induction L with
  | nil =>
      intro _ x
      refine ⟨⊤, trivial, ?_⟩
      intro D hD
      exact absurd hD (by simp)
  | cons D0 L ih =>
      intro hall x
      obtain ⟨Vleft, hxVleft, hV1⟩ := ih (fun D hD => hall D (by simp [hD])) x
      obtain ⟨Vright, hxVright, hV2⟩ :=
        (isMonomialIn_iff_forall_exists_mem_closure L2 D0).1 (hall D0 (by simp)) x
      refine ⟨Vleft ⊓ Vright, ⟨hxVleft, hxVright⟩, ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hD'
      · have hk := comap_homOfLE_mem_closure_comap (E := L2) (inf_le_right : Vleft ⊓ Vright ≤ Vright) _ hV2
        rwa [comap_homOfLE] at hk
      · have hk := comap_homOfLE_mem_closure_comap (E := L2) (inf_le_left : Vleft ⊓ Vright ≤ Vleft) _ (hV1 D hD')
        rwa [comap_homOfLE] at hk
private theorem isMonomialIn_of_forall_mem {Y : Scheme.{u}} {L1 L2 : List Y.IdealSheafData}
    (h : ∀ D ∈ L1, IsMonomialIn L2 D) {P : Y.IdealSheafData} (hP : IsMonomialIn L1 P) :
    IsMonomialIn L2 P := by
  rw [isMonomialIn_iff_forall_exists_mem_closure] at hP ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hP x
  obtain ⟨Vinter, hxW, hW⟩ := exists_opens_forall_comap_mem_closure L2 L1 h x
  refine ⟨U ⊓ Vinter, ⟨hxU, hxW⟩, ?_⟩
  have h1 := comap_homOfLE_mem_closure_comap (E := L1) (inf_le_left : U ⊓ Vinter ≤ U) _ hU
  rw [comap_homOfLE] at h1
  refine Submonoid.closure_le.2 ?_ h1
  rintro y ⟨D, hD, rfl⟩
  have h2 := comap_homOfLE_mem_closure_comap (E := L2) (inf_le_right : U ⊓ Vinter ≤ Vinter) _ (hW D hD)
  rwa [comap_homOfLE] at h2
private theorem isMonomialIn_of_locally_eq_mul_pow {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (D' A' B' : Y.IdealSheafData) (hA : A' ∈ L) (hB : B' ∈ L)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    IsMonomialIn L D' := by
  rw [isMonomialIn_iff_forall_exists_mem_closure]
  intro x
  obtain ⟨U, ε, hxU, heq⟩ := h x
  refine ⟨U, hxU, ?_⟩
  have hA2 : A'.comap U.ι ∈
      Submonoid.closure ((fun D0 : Y.IdealSheafData => D0.comap U.ι) '' {D0 | D0 ∈ L}) :=
    Submonoid.subset_closure ⟨A', hA, rfl⟩
  have hB2 : B'.comap U.ι ∈
      Submonoid.closure ((fun D0 : Y.IdealSheafData => D0.comap U.ι) '' {D0 | D0 ∈ L}) :=
    Submonoid.subset_closure ⟨B', hB, rfl⟩
  rw [heq]
  exact mul_mem hA2 (pow_mem hB2 ε)
end
section
end
section
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
end
section
end
section
private theorem mem_closeds_compl_iff {Y : Scheme.{u}} (S : TopologicalSpace.Closeds ↥Y)
    (x : ↥Y) : x ∈ S.compl ↔ x ∉ S := Iff.rfl
private theorem comap_eq_one_of_forall_notMem_support {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (h : ∀ x : ↥Y, x ∈ U → x ∉ (↑I.support : Set ↥Y)) : I.comap U.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact Blowup.comap_eq_top_of_notMem_support U.ι I (fun y => h y.1 y.2)
private theorem orderAt_comap_opens_ι {Y : Scheme.{u}} (U : Y.Opens) (I : Y.IdealSheafData)
    (x : ↥Y) (hx : x ∈ U) : orderAt (I.comap U.ι) ⟨x, hx⟩ = orderAt I x := by
  have h := orderAt_comap_of_isOpenImmersion U.ι I ⟨x, hx⟩
  simpa using h
private theorem comap_list_prod {A B : Scheme.{u}} (f : A ⟶ B) :
    ∀ L : List B.IdealSheafData,
      (L.prod).comap f = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  intro L
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      exact comap_one f
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.comap_mul, ih, List.map_cons, List.prod_cons]
private theorem exists_list_prod_eq_of_mem_closure {A B : Scheme.{u}} (f : A ⟶ B)
    (E : List B.IdealSheafData) {y : A.IdealSheafData}
    (hy : y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap f) '' {D | D ∈ E})) :
    ∃ L : List B.IdealSheafData, (∀ D ∈ L, D ∈ E) ∧
      y = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  induction hy using Submonoid.closure_induction with
  | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨[D], ?_, ?_⟩
      · intro D' hD'
        rw [List.mem_singleton.1 hD']
        exact hD
      · simp
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨L1, h1, e1⟩ := iha
      obtain ⟨L2, h2, e2⟩ := ihb
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro D hD
        rcases List.mem_append.1 hD with h | h
        · exact h1 D h
        · exact h2 D h
      · rw [e1, e2, List.map_append, List.prod_append]
private theorem isIrreducible_inter_isOpen {α : Type u} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (hne : (S ∩ O).Nonempty) :
    IsIrreducible (S ∩ O) := by
  refine ⟨hne, ?_⟩
  intro u v hu hv hsu hsv
  obtain ⟨a, ha, hau⟩ := hsu
  obtain ⟨b, hb, hbv⟩ := hsv
  obtain ⟨c, hcS, hc⟩ :=
    hS.2 (u ∩ O) (v ∩ O) (hu.inter hO) (hv.inter hO) ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨c, ⟨hcS, hc.1.2⟩, hc.1.1, hc.2.1⟩
private theorem exists_closure_singleton_eq_closure (X : Scheme.{u}) {S : Set ↥X}
    (hS : IsIrreducible S) : ∃ η : ↥X, closure ({η} : Set ↥X) = closure S := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.closure isClosed_closure
  exact ⟨η, hη⟩
private theorem mem_of_isOpen_of_closure_singleton_eq {α : Type u} [TopologicalSpace α] {S : Set α}
    {η : α} (hη : closure ({η} : Set α) = closure S) {O : Set α} (hO : IsOpen O)
    (hne : (S ∩ O).Nonempty) : η ∈ O := by
  by_contra hx
  have h1 : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 hx) hO.isClosed_compl
  rw [hη] at h1
  obtain ⟨a, haS, haO⟩ := hne
  exact (h1 (subset_closure haS)) haO
private theorem subset_of_closure_singleton_eq_closure {α : Type u} [TopologicalSpace α]
    {S : Set α} {η : α} (hη : closure ({η} : Set α) = closure S) {F : Set α} (hF : IsClosed F)
    (hmem : η ∈ F) : S ⊆ F := by
  have h1 : closure ({η} : Set α) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hmem) hF
  rw [hη] at h1
  exact fun a ha => h1 (subset_closure ha)
private theorem isNoetherian_spec_field (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := by
  rw [AlgebraicGeometry.isNoetherian_Spec]
  infer_instance
private theorem isNoetherian_subscheme_of_smooth (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissible)
    (Z : T.scheme.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap)) :
    AlgebraicGeometry.IsNoetherian Z.subscheme := by
  have := hsm
  have := hT.quasiCompact
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) :=
    isNoetherian_spec_field T.base
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ T.structMap) := inferInstance
  have : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ T.structMap) := inferInstance
  exact isNoetherian_of_locallyOfFiniteType (Z.subschemeι ≫ T.structMap)
private theorem exists_opens_isIrreducible_support_inter (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissible)
    (Z : T.scheme.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap))
    (y : ↥T.scheme) (hy : y ∈ (↑Z.support : Set ↥T.scheme)) :
    ∃ V : T.scheme.Opens, y ∈ V ∧
      IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)) := by
  have := hT.charZero
  have := hT.smooth
  have : AlgebraicGeometry.IsNoetherian Z.subscheme := isNoetherian_subscheme_of_smooth T hT Z hsm
  have : TopologicalSpace.NoetherianSpace ↥Z.subscheme := inferInstance
  have hemb : Topology.IsClosedEmbedding (⇑(Z.subschemeι).base) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding Z.subschemeι
  have hrange : Set.range (⇑(Z.subschemeι).base) = (↑Z.support : Set ↥T.scheme) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y', hy'⟩ : ∃ y' : ↥Z.subscheme, (Z.subschemeι).base y' = y := by
    have h1 : y ∈ Set.range (⇑(Z.subschemeι).base) := by rw [hrange]; exact hy
    exact h1
  have hfin : (irreducibleComponents ↥Z.subscheme).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₁ : irreducibleComponent y' ∈ irreducibleComponents ↥Z.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have hy'C : y' ∈ irreducibleComponent y' := mem_irreducibleComponent
  have hRclosed : IsClosed
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    refine Set.Finite.isClosed_biUnion (hfin.subset (fun C hC => hC.1)) ?_
    intro C hC
    exact hemb.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hyR : y ∉ (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
      C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    intro hmem
    obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨c, hcC, hceq⟩ := hyC
    have hcy : c = y' := hemb.injective (by rw [hceq, hy'])
    have hdisj := irreducibleComponentsDisjointOfSmooth T.base Z.subscheme (Z.subschemeι ≫ T.structMap) hsm
      C hC.1 (irreducibleComponent y') hC₁ hC.2
    exact (Set.disjoint_left.mp hdisj (hcy ▸ hcC)) hy'C
  have hSV : (↑Z.support : Set ↥T.scheme) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ
      = ((⇑(Z.subschemeι).base) '' (irreducibleComponent y')) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨haS, haR⟩
      rw [← hrange] at haS
      obtain ⟨c, rfl⟩ := haS
      refine ⟨⟨c, ?_, rfl⟩, haR⟩
      by_contra hcc
      have hne : irreducibleComponent c ≠ irreducibleComponent y' := by
        intro hEq
        exact hcc (hEq ▸ mem_irreducibleComponent)
      exact haR (Set.mem_iUnion₂.2 ⟨irreducibleComponent c,
        ⟨irreducibleComponent_mem_irreducibleComponents c, hne⟩,
        ⟨c, mem_irreducibleComponent, rfl⟩⟩)
    · rintro a ⟨haim, haR⟩
      refine ⟨?_, haR⟩
      rw [← hrange]
      exact Set.image_subset_range _ _ haim
  have hfinal : IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ) := by
    rw [hSV]
    exact isIrreducible_inter_isOpen
      (isIrreducible_irreducibleComponent.image _ hemb.continuous.continuousOn)
      hRclosed.isOpen_compl ⟨y, ⟨y', hy'C, hy'⟩, hyR⟩
  exact ⟨⟨_, hRclosed.isOpen_compl⟩, hyR, hfinal⟩
private theorem isMonomialIn_comap_blowup (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissible) (Z : T.scheme.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap))
    (hsnc : HasStrictNormalCrossingsWith T.structMap Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : Blowup.IsBlowupAlongIdealSheaf π Z)
    (Mon : T.scheme.IdealSheafData) (hMon : IsMonomialIn T.boundary Mon) :
    IsMonomialIn (List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z])
      (Mon.comap π) := by
  have hExcMem : Blowup.exceptionalIdeal π Z ∈
      List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z] := by simp
  have hSTmem : ∀ D₀ ∈ T.boundary, Blowup.strictTransform π Z D₀ ∈
      List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z] := by
    intro D₀ hD₀
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, hD₀, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (Blowup.strictTransform π Z D₀).comap U.ι * (Blowup.exceptionalIdeal π Z).comap U.ι ^ ε := by
    intro D₀ hD₀ x'
    obtain ⟨U, ε, hxU, _, _, hEq⟩ :=
      hG.monomialInputs.blowup_total_transform T hT Z hsm hsnc X' π hbl D₀ hD₀ x'
    exact ⟨U, ε, hxU, hEq⟩
  have hmonD : ∀ D₀ ∈ T.boundary,
      IsMonomialIn (List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z])
        (D₀.comap π) := fun D₀ hD₀ =>
    isMonomialIn_of_locally_eq_mul_pow _ _ _ _ (hSTmem D₀ hD₀) hExcMem (hfac D₀ hD₀)
  refine isMonomialIn_of_forall_mem ?_ (hMon.comap π)
  intro D hD
  obtain ⟨D₀, hD₀, rfl⟩ := List.mem_map.1 hD
  exact hmonD D₀ hD₀
private theorem exists_opens_comap_list_prod_eq_mul_exceptionalIdeal_pow (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissible) (Z : T.scheme.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap))
    (hsnc : HasStrictNormalCrossingsWith T.structMap Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : Blowup.IsBlowupAlongIdealSheaf π Z)
    (x' : ↥X') (z : ↥T.scheme)
    (hz1 : ∀ D ∈ T.boundary,
      (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∈ D.support)
    (hz0 : ∀ D ∈ T.boundary,
      ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∉ D.support) :
    ∀ L : List T.scheme.IdealSheafData, (∀ D ∈ L, D ∈ T.boundary) →
      ∃ (U : X'.Opens) (m : U.toScheme.IdealSheafData) (s : ℕ), x' ∈ U ∧
        m ∈ Submonoid.closure ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (Blowup.strictTransform π Z) T.boundary}) ∧
        ((L.prod).comap π).comap U.ι = m * ((Blowup.exceptionalIdeal π Z).comap U.ι) ^ s ∧
        orderAt (L.prod) z = (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, 1, 0, trivial, one_mem _, ?_, ?_⟩
      · rw [List.prod_nil, comap_one, comap_one, pow_zero, mul_one]
      · rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top, orderAt_top]
        simp
  | cons D L ih =>
      intro hall
      have hD : D ∈ T.boundary := hall D List.mem_cons_self
      obtain ⟨U₁, m₁, s₁, hx1, hm1, heq1, hord1⟩ :=
        ih (fun D' hD' => hall D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨U₂, ε, hx2, hε01, hεiff, heq2⟩ :=
        hG.monomialInputs.blowup_total_transform T hT Z hsm hsnc X' π hbl D hD x'
      have hDeq : (D.comap π).comap (U₁ ⊓ U₂).ι
          = (Blowup.strictTransform π Z D).comap (U₁ ⊓ U₂).ι
            * ((Blowup.exceptionalIdeal π Z).comap (U₁ ⊓ U₂).ι) ^ ε := by
        have h : ((D.comap π).comap U₂.ι).comap
              (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
            = ((Blowup.strictTransform π Z D).comap U₂.ι
              * ((Blowup.exceptionalIdeal π Z).comap U₂.ι) ^ ε).comap
                (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
          rw [heq2]
        simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_homOfLE] at h
        exact h
      have hLeq : ((L.prod).comap π).comap (U₁ ⊓ U₂).ι
          = (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)))
            * ((Blowup.exceptionalIdeal π Z).comap (U₁ ⊓ U₂).ι) ^ s₁ := by
        have h : (((L.prod).comap π).comap U₁.ι).comap
              (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
            = (m₁ * ((Blowup.exceptionalIdeal π Z).comap U₁.ι) ^ s₁).comap
                (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := by
          rw [heq1]
        simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_homOfLE] at h
        exact h
      have hordD : orderAt D z = (ε : ℕ∞) := by
        rcases hε01 with h0 | h1
        · have hnotex : ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
              (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)
                ⊆ (↑D.support : Set ↥T.scheme)) := by
            intro hex
            have h1' : ε = 1 := hεiff.2 hex
            rw [h0] at h1'
            simp at h1'
          have hzn := hz0 D hD hnotex
          rw [h0, (orderAt_eq_zero_iff_not_mem_support D z).2 hzn]
          simp
        · have hzm := hz1 D hD (hεiff.1 h1)
          rw [h1, MonomialChart.orderAt_boundary_eq_one T hT D hD z hzm]
          simp
      refine ⟨U₁ ⊓ U₂, (Blowup.strictTransform π Z D).comap (U₁ ⊓ U₂).ι
        * (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))), ε + s₁, ⟨hx1, hx2⟩, ?_, ?_, ?_⟩
      · refine mul_mem (Submonoid.subset_closure ⟨Blowup.strictTransform π Z D, ?_, rfl⟩) ?_
        · exact List.mem_map.2 ⟨D, hD, rfl⟩
        · exact comap_homOfLE_mem_closure_comap
            (E := List.map (Blowup.strictTransform π Z) T.boundary) inf_le_left m₁ hm1
      · rw [List.prod_cons, Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_mul,
          hDeq, hLeq, pow_add, mul_mul_mul_comm]
      · rw [List.prod_cons, orderAt_mul T.base T.structMap D L.prod z, hordD, hord1,
          Nat.cast_add]
end
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissible) (Z : T.scheme.IdealSheafData)
    (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap))
    (hsnc : HasStrictNormalCrossingsWith T.structMap Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : Blowup.IsBlowupAlongIdealSheaf π Z)
    (Mon : T.scheme.IdealSheafData) (hMon : IsMonomialIn T.boundary Mon)
    (d : ℕ) (hd : Mon ≤ Z ^ d)
    (C : X'.IdealSheafData) (hC : Blowup.exceptionalIdeal π Z ^ d * C = Mon.comap π) :
    IsMonomialIn (List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z]) C := by
  have := hT.charZero
  have := hT.smooth
  have hEC : Blowup.IsLocallyGeneratedByNonZeroDivisor (Blowup.exceptionalIdeal π Z) := isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal hbl
  have hExcMem : Blowup.exceptionalIdeal π Z ∈
      List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z] := by simp
  have hMonComap := isMonomialIn_comap_blowup hG T hT Z hsm hsnc X' π hbl Mon hMon
  have hsubimg : ∀ U : X'.Opens,
      ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (Blowup.strictTransform π Z) T.boundary})
        ⊆ ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z]}) := by
    intro U
    exact Set.image_mono (fun D hD => List.mem_append_left _ hD)
  rw [isMonomialIn_iff_forall_exists_mem_closure]
  intro x'
  by_cases hx'E : x' ∈ (Blowup.exceptionalIdeal π Z).support
  · have hyZ : (π.base x') ∈ (↑Z.support : Set ↥T.scheme) := by
      have h0 : (↑(Blowup.exceptionalIdeal π Z).support : Set ↥X')
          = ⇑π.base ⁻¹' (↑Z.support : Set ↥T.scheme) := by
        rw [Blowup.exceptionalIdeal_eq_comap, support_comap_coe]
      have h1 : x' ∈ (↑(Blowup.exceptionalIdeal π Z).support : Set ↥X') := hx'E
      rw [h0] at h1
      exact h1
    obtain ⟨V₀, hyV₀, hirr₀⟩ :=
      exists_opens_isIrreducible_support_inter T hT Z hsm (π.base x') hyZ
    obtain ⟨W, hyW, hWmem⟩ :=
      (isMonomialIn_iff_forall_exists_mem_closure T.boundary Mon).1 hMon (π.base x')
    obtain ⟨L, hLsub, hLeq⟩ := exists_list_prod_eq_of_mem_closure W.ι T.boundary hWmem
    have hWeq : Mon.comap W.ι = (L.prod).comap W.ι := by
      rw [comap_list_prod W.ι L]
      exact hLeq
    have hyS₀ : π.base x' ∈ ((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme) := ⟨⟨hyZ, hyV₀⟩, hyW⟩
    have hirr : IsIrreducible (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme)) := isIrreducible_inter_isOpen hirr₀ W.2 ⟨_, hyS₀⟩
    obtain ⟨η, hη⟩ := exists_closure_singleton_eq_closure T.scheme hirr
    have hηZ : η ∈ (↑Z.support : Set ↥T.scheme) := by
      have h1 : closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) ⊆ (↑Z.support : Set ↥T.scheme) :=
        closure_minimal (fun a ha => ha.1.1) (Z.support).2
      have h2 : η ∈ closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) := by
        rw [← hη]
        exact subset_closure rfl
      exact h1 h2
    have hηW : η ∈ W := mem_of_isOpen_of_closure_singleton_eq hη W.2 ⟨_, hyS₀, hyW⟩
    have hz1 : ∀ D ∈ T.boundary, (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∈ D.support := by
      rintro D hD ⟨V, hyV, hsub⟩
      have hηV : η ∈ V := mem_of_isOpen_of_closure_singleton_eq hη V.2 ⟨_, hyS₀, hyV⟩
      exact hsub ⟨hηZ, hηV⟩
    have hz0 : ∀ D ∈ T.boundary, ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∉ D.support := by
      intro D _ hnot hmem
      refine hnot ⟨V₀ ⊓ W, ⟨hyV₀, hyW⟩, ?_⟩
      have hsub := subset_of_closure_singleton_eq_closure hη (D.support).2 hmem
      intro a ha
      have ha1 : a ∈ (↑Z.support : Set ↥T.scheme) := ha.1
      have ha2 : a ∈ (↑(V₀ ⊓ W) : Set ↥T.scheme) := ha.2
      rw [TopologicalSpace.Opens.coe_inf] at ha2
      exact hsub ⟨⟨ha1, ha2.1⟩, ha2.2⟩
    obtain ⟨U₂, m, s, hx2, hmclo, hUeq, hords⟩ :=
      exists_opens_comap_list_prod_eq_mul_exceptionalIdeal_pow hG T hT Z hsm hsnc X' π hbl x' η hz1 hz0 L hLsub
    have hMonord : ((d : ℕ) : ℕ∞) ≤ orderAt Mon η := by
      have h1 : η ∈ orderAtLeastLocus Z 1 := (mem_orderAtLeastLocus_one_iff Z η).2 hηZ
      have h2 : η ∈ orderAtLeastLocus (Z ^ d) (d * 1) := orderAtLeastLocus_subset_orderAtLeastLocus_pow Z d 1 h1
      rw [mul_one] at h2
      have h3 : ((d : ℕ) : ℕ∞) ≤ orderAt (Z ^ d) η := (mem_orderAtLeastLocus_iff _ _ _).1 h2
      exact le_trans h3 (orderAt_le_of_le hd η)
    have hMonLprod : orderAt Mon η = orderAt (L.prod) η := by
      rw [← orderAt_comap_opens_ι W Mon η hηW, ← orderAt_comap_opens_ι W (L.prod) η hηW, hWeq]
    have hds : d ≤ s := by
      rw [hMonLprod, hords] at hMonord
      exact_mod_cast hMonord
    refine ⟨U₂ ⊓ π ⁻¹ᵁ W, ⟨hx2, hyW⟩, ?_⟩
    have hkey : ∀ J : T.scheme.IdealSheafData,
        (J.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          = (J.comap W.ι).comap (π.resLE W (U₂ ⊓ π ⁻¹ᵁ W) inf_le_right) := by
      intro J
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Scheme.Hom.resLE_comp_ι]
    have hMonL : (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
      rw [hkey Mon, hkey (L.prod), hWeq]
    have hfact : ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
          * ((Blowup.exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := by
      have h : (((L.prod).comap π).comap U₂.ι).comap
            (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))
          = (m * ((Blowup.exceptionalIdeal π Z).comap U₂.ι) ^ s).comap
              (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)) := by
        rw [hUeq]
      simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
        comap_homOfLE] at h
      exact h
    have hm' : (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))) ∈
        Submonoid.closure ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (Blowup.strictTransform π Z) T.boundary}) :=
      comap_homOfLE_mem_closure_comap (E := List.map (Blowup.strictTransform π Z) T.boundary)
        inf_le_left m hmclo
    have hexp : d + (s - d) = s := Nat.add_sub_cancel' hds
    have hCmul : ((Blowup.exceptionalIdeal π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
        = ((Blowup.exceptionalIdeal π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
            * ((Blowup.exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
      calc ((Blowup.exceptionalIdeal π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
          = (((Blowup.exceptionalIdeal π Z) ^ d) * C).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
            rw [Scheme.IdealSheafData.comap_mul]
        _ = (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by rw [hC]
        _ = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := hMonL
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((Blowup.exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := hfact
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((Blowup.exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (d + (s - d)) := by
            rw [hexp]
        _ = ((Blowup.exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ d
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((Blowup.exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [pow_add]
            exact mul_left_comm _ _ _
        _ = ((Blowup.exceptionalIdeal π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((Blowup.exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [Scheme.IdealSheafData.comap_pow]
    have hCeq := (hEC.pow d).eq_of_mul_eq_mul_comap_opensι (U₂ ⊓ π ⁻¹ᵁ W) hCmul
    rw [hCeq]
    have hEmem : (Blowup.exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι ∈
        ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z]}) :=
      ⟨Blowup.exceptionalIdeal π Z, hExcMem, rfl⟩
    refine mul_mem (Submonoid.closure_mono (hsubimg (U₂ ⊓ π ⁻¹ᵁ W)) hm') ?_
    exact pow_mem (Submonoid.subset_closure hEmem) (s - d)
  · obtain ⟨U₀, hx0, hmem0⟩ :=
      (isMonomialIn_iff_forall_exists_mem_closure _ _).1 hMonComap x'
    have hxVc : x' ∈ (Blowup.exceptionalIdeal π Z).support.compl :=
      (mem_closeds_compl_iff _ _).2 hx'E
    refine ⟨U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl, ⟨hx0, hxVc⟩, ?_⟩
    have hE1 : (Blowup.exceptionalIdeal π Z).comap (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι = 1 := by
      refine comap_eq_one_of_forall_notMem_support _ _ ?_
      intro x hx
      exact (mem_closeds_compl_iff _ _).1 hx.2
    have hCU : C.comap (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι
        = (Mon.comap π).comap (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι := by
      calc C.comap (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι
          = (1 : (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).toScheme.IdealSheafData) ^ d
              * C.comap (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι := by
            rw [one_pow, one_mul]
        _ = ((Blowup.exceptionalIdeal π Z).comap (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι) ^ d
              * C.comap (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι := by rw [hE1]
        _ = (((Blowup.exceptionalIdeal π Z) ^ d) * C).comap
              (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι := by
            rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow]
        _ = (Mon.comap π).comap (U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl).ι := by rw [hC]
    rw [hCU]
    have hfin := comap_homOfLE_mem_closure_comap
      (E := List.map (Blowup.strictTransform π Z) T.boundary ++ [Blowup.exceptionalIdeal π Z])
      (inf_le_left : U₀ ⊓ (Blowup.exceptionalIdeal π Z).support.compl ≤ U₀) _ hmem0
    rwa [comap_homOfLE] at hfin
end FunctorialResolution.EmbeddedResolution
