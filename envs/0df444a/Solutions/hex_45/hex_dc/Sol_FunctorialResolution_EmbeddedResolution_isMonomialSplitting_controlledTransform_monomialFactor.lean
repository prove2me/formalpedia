-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.isMonomialSplitting_controlledTransform_monomialFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:44:44.573602+00:00
-- url     : https://prove2.me/submissions/461736ce-ef23-44bc-ba4c-1ae7b70ff5d8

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
import Theorems.hex_c8.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_IsMonomialSplitting_comap_iso
import Theorems.hex_1f.hex_04.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_baseField
import Theorems.hex_00.hex_fb.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_scheme
import Theorems.hex_20.hex_53.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_structureMorphism
import Theorems.hex_76.hex_23.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_ideal
import Theorems.hex_32.hex_28.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_mult
import Theorems.hex_d0.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_withIdealAndMult_boundary
import Theorems.hex_4f.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_IsAdmissible_withIdealAndMult
import Theorems.hex_0b.hex_2f.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_comap_mul_ffd4b47c5064b9ee
import Theorems.hex_98.hex_48.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_pow
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_ca.hex_8f.Thm_FunctorialResolution_Blowup_IsLocallyGeneratedByNonZeroDivisor_comap_iso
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
import Theorems.hex_5b.hex_11.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_IsPrefix_trans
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
import Theorems.hex_a5.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_exceptionalDivisor_eq
import Theorems.hex_1d.hex_47.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_projectionToSpec_eq
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_05.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_depth
import Theorems.hex_ec.hex_6f.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_indices
import Theorems.hex_0b.hex_60.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_order
import Theorems.hex_10.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_sortedIndices
import Theorems.hex_d8.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_OrderCertificate_comap_iso
import Theorems.hex_d7.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationCertificate_comap_iso
import Theorems.hex_35.hex_20.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_succ
import Theorems.hex_16.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_zero
import Theorems.hex_82.hex_04.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_maxOrderReduction
import Theorems.hex_d5.hex_52.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_orderReduction
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_2e.hex_ca.Thm_FunctorialResolution_EmbeddedResolution_add_orderAt_le_orderAt_mul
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
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_effectiveCartierSupportContainsNoComponent
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_29.hex_3c.Thm_FunctorialResolution_EmbeddedResolution_eq_of_isLocallyGeneratedByNonZeroDivisor_pow_mul_eq_mul
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_9f.hex_de.Thm_FunctorialResolution_EmbeddedResolution_isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal
import Theorems.hex_9b.hex_a5.Thm_FunctorialResolution_EmbeddedResolution_isMonomialIn_iff_forall_exists_mem_closure
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_d9.hex_19.Thm_FunctorialResolution_EmbeddedResolution_mem_orderAtLeastLocus_iff
import Theorems.hex_50.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_mem_support_iff_stalkIdeal_ne_top
import Theorems.hex_2d.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_subset_of_le
import Theorems.hex_ee.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_orderAt_comap_of_isOpenImmersion
import Theorems.hex_26.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_orderAt_eq_zero_iff_not_mem_support
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_e3.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_pow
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
private theorem support_mul_subset {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑(P * Q).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) ∪ (↑Q.support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.Subset.rfl
private theorem support_pow_subset {Y : Scheme.{u}} (P : Y.IdealSheafData) (n : ℕ) :
    (↑(P ^ n).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x hx
    have h1 : stalkIdeal (P ^ 0) x = ⊤ := by
      rw [stalkIdeal_pow, pow_zero, ← Ideal.one_eq_top]
    exact absurd h1 ((mem_support_iff_stalkIdeal_ne_top (P ^ 0) x).1 hx)
  · rw [Scheme.IdealSheafData.support_pow]
    exact hn
private theorem support_subset_support_mul_right {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑Q.support : Set ↥Y) ⊆ (↑(P * Q).support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right
private theorem isIrreducibleComponentOf_of_maximal {Y : Scheme.{u}} {C S : Set ↥Y} (h1 : IsIrreducible C)
    (h2 : C ⊆ S) (h3 : ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C) :
    IsIrreducibleComponentOf C S := by
  unfold IsIrreducibleComponentOf
  exact ⟨h1, h2, fun C' hC' hCle hC'S => Set.Subset.antisymm (h3 C' hC' hC'S hCle) hCle⟩
private theorem isIrreducible_subset_maximal_of_isIrreducibleComponentOf {Y : Scheme.{u}} {C S : Set ↥Y} (h : IsIrreducibleComponentOf C S) :
    IsIrreducible C ∧ C ⊆ S ∧ ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C := by
  unfold IsIrreducibleComponentOf at h
  exact ⟨h.1, h.2.1, fun C' hC' hC'S hCle => (h.2.2 C' hC' hCle hC'S).subset⟩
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
private theorem isMonomialIn_of_mem {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {D : Y.IdealSheafData} (hD : D ∈ E) : IsMonomialIn E D := by
  rw [isMonomialIn_iff_forall_exists_mem_closure]
  intro x
  refine ⟨⊤, trivial, ?_⟩
  exact Submonoid.subset_closure ⟨D, hD, rfl⟩
private theorem isMonomialIn_mul {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P Q : Y.IdealSheafData} (hP : IsMonomialIn E P) (hQ : IsMonomialIn E Q) :
    IsMonomialIn E (P * Q) := by
  rw [isMonomialIn_iff_forall_exists_mem_closure] at hP hQ ⊢
  intro x
  obtain ⟨U1, hx1, h1⟩ := hP x
  obtain ⟨U2, hx2, h2⟩ := hQ x
  refine ⟨U1 ⊓ U2, ⟨hx1, hx2⟩, ?_⟩
  have k1 := comap_homOfLE_mem_closure_comap (E := E) (inf_le_left : U1 ⊓ U2 ≤ U1) _ h1
  have k2 := comap_homOfLE_mem_closure_comap (E := E) (inf_le_right : U1 ⊓ U2 ≤ U2) _ h2
  rw [comap_homOfLE] at k1 k2
  rw [Scheme.IdealSheafData.comap_mul]
  exact mul_mem k1 k2
private theorem isMonomialIn_pow {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P : Y.IdealSheafData} (hP : IsMonomialIn E P) (n : ℕ) : IsMonomialIn E (P ^ n) := by
  rw [isMonomialIn_iff_forall_exists_mem_closure] at hP ⊢
  intro x
  obtain ⟨U, hxU, h⟩ := hP x
  refine ⟨U, hxU, ?_⟩
  rw [Scheme.IdealSheafData.comap_pow]
  exact pow_mem h n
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
private theorem support_subset_union_of_locally_eq_mul_pow {Y : Scheme.{u}} (D' A' B' : Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    (↑D'.support : Set ↥Y) ⊆ (↑A'.support : Set ↥Y) ∪ (↑B'.support : Set ↥Y) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨U, ε, hxU, heq⟩ := h x
  have hA0 : orderAt A' x = 0 := (orderAt_eq_zero_iff_not_mem_support A' x).2 hA
  have hB0 : orderAt B' x = 0 := (orderAt_eq_zero_iff_not_mem_support B' x).2 hB
  have hAy : orderAt (A'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [orderAt_comap_of_isOpenImmersion U.ι A' (⟨x, hxU⟩ : ↥U)]
    exact hA0
  have hBy : orderAt (B'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [orderAt_comap_of_isOpenImmersion U.ι B' (⟨x, hxU⟩ : ↥U)]
    exact hB0
  have hnA := (orderAt_eq_zero_iff_not_mem_support (A'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 hAy
  have hnB := (orderAt_eq_zero_iff_not_mem_support (B'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 hBy
  have hDy : orderAt (D'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    refine (orderAt_eq_zero_iff_not_mem_support (D'.comap U.ι) (⟨x, hxU⟩ : ↥U)).2 ?_
    rw [heq]
    intro hmem
    rcases support_mul_subset (A'.comap U.ι) (B'.comap U.ι ^ ε) hmem with h1 | h2
    · exact hnA h1
    · exact hnB (support_pow_subset (B'.comap U.ι) ε h2)
  rw [orderAt_comap_of_isOpenImmersion U.ι D' (⟨x, hxU⟩ : ↥U)] at hDy
  exact (orderAt_eq_zero_iff_not_mem_support D' x).1 hDy hx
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
private theorem exceptionalDivisor_eq_exceptionalIdeal (s : MarkedSequenceOfBlowups p N μ E) (i : ℕ) :
    s.exceptionalDivisor i = Blowup.exceptionalIdeal (s.transitionMapSucc i) (s.center i) := by
  rw [MarkedSequenceOfBlowups.exceptionalDivisor_eq, Blowup.exceptionalIdeal_eq_comap]
private theorem isLocallyGeneratedByNonZeroDivisor_exceptionalDivisor (s : MarkedSequenceOfBlowups p N μ E) (i : ℕ)
    (hi : i < s.length) : Blowup.IsLocallyGeneratedByNonZeroDivisor (s.exceptionalDivisor i) := by
  rw [exceptionalDivisor_eq_exceptionalIdeal]
  exact isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal (s.isBlowupAlongIdealSheaf_blowupMorphism i hi)
private theorem subset_orderAtLeastLocus_of_eq_mul {Y : Scheme.{u}} (Mi Ni Ci : Y.IdealSheafData)
    (h : Ci = Mi * Ni) (m : ℕ) (S : Set ↥Y) (hS : S ⊆ orderAtLeastLocus Ni m) :
    S ⊆ orderAtLeastLocus Ci m := by
  intro x hx
  have h1 : (m : ℕ∞) ≤ orderAt Ni x := (mem_orderAtLeastLocus_iff _ _ _).1 (hS hx)
  have h2 := add_orderAt_le_orderAt_mul Mi Ni x
  rw [← h] at h2
  exact (mem_orderAtLeastLocus_iff _ _ _).2 (le_trans h1 (le_trans le_add_self h2))
private theorem exceptionalDivisor_pow_mul_comap_mul_eq_comap (s : MarkedSequenceOfBlowups p N μ E) (m : ℕ) (hm : m ≤ μ)
    (i : ℕ) (hi : i < s.length) (Ci Mi : (s.schemeAt i).IdealSheafData)
    (h : Ci = Mi * s.ideal i) :
    s.exceptionalDivisor i ^ m *
        (Mi.comap (s.transitionMapSucc i) * s.exceptionalDivisor i ^ (μ - m) * s.ideal (i + 1))
      = Ci.comap (s.transitionMapSucc i) := by
  have hid : s.exceptionalDivisor i ^ μ * s.ideal (i + 1) = (s.ideal i).comap (s.transitionMapSucc i) := by
    rw [exceptionalDivisor_eq_exceptionalIdeal]
    exact s.ideal_succ i hi
  have hF : s.exceptionalDivisor i ^ m * s.exceptionalDivisor i ^ (μ - m) = s.exceptionalDivisor i ^ μ := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc s.exceptionalDivisor i ^ m *
          (Mi.comap (s.transitionMapSucc i) * s.exceptionalDivisor i ^ (μ - m) * s.ideal (i + 1))
      = Mi.comap (s.transitionMapSucc i) *
          ((s.exceptionalDivisor i ^ m * s.exceptionalDivisor i ^ (μ - m)) * s.ideal (i + 1)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = Mi.comap (s.transitionMapSucc i) * ((s.ideal i).comap (s.transitionMapSucc i)) := by rw [hF, hid]
    _ = Ci.comap (s.transitionMapSucc i) := by rw [h, Scheme.IdealSheafData.comap_mul]
private theorem controlledTransform_eq_sequenceData (s : MarkedSequenceOfBlowups p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    MarkedSequenceOfBlowups.controlledTransform s I m i
      = ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledTransform I m i := by
  induction i with
  | zero =>
      exact (BlowupSequenceData.controlledTransform_zero ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData) I m).symm
  | succ n ih =>
      have h2 := BlowupSequenceData.controlledTransform_succ ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun J : (s.schemeAt n).IdealSheafData =>
          residualByPow (J.comap (s.transitionMapSucc n)) (s.exceptionalDivisor n) m) ih
private theorem comap_controlledTransform_eq_comap_sequenceData (s : MarkedSequenceOfBlowups p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    (MarkedSequenceOfBlowups.controlledTransform s I m i).comap (s.transitionMapSucc i)
      = (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledTransform I m i).comap
          (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).map i) :=
  congrArg (fun J : (s.schemeAt i).IdealSheafData => J.comap (s.transitionMapSucc i))
    (controlledTransform_eq_sequenceData s I m i)
private theorem exceptionalDivisor_pow_mul_controlledTransform_succ (s : MarkedSequenceOfBlowups p N μ E)
    (I : X.IdealSheafData) (m i : ℕ)
    (h : ∃ Bd, s.exceptionalDivisor i ^ m * Bd
        = (MarkedSequenceOfBlowups.controlledTransform s I m i).comap (s.transitionMapSucc i)) :
    s.exceptionalDivisor i ^ m * MarkedSequenceOfBlowups.controlledTransform s I m (i + 1)
      = (MarkedSequenceOfBlowups.controlledTransform s I m i).comap (s.transitionMapSucc i) := by
  obtain ⟨Bd, hBd⟩ := h
  have hd := BlowupSequenceData.pow_exceptionalIdeal_mul_controlledTransform_succ ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData)
    I m i ⟨Bd, hBd.trans (comap_controlledTransform_eq_comap_sequenceData s I m i)⟩
  exact (congrArg (fun J : (s.schemeAt (i + 1)).IdealSheafData => s.exceptionalDivisor i ^ m * J)
      (controlledTransform_eq_sequenceData s I m (i + 1))).trans
    (hd.trans (comap_controlledTransform_eq_comap_sequenceData s I m i).symm)
private theorem orderAt_eq_of_mem_center_support (s : MarkedSequenceOfBlowups p N μ E)
    (hord : ∀ i ≤ s.length, ∀ x : ↥(s.schemeAt i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i < s.length) (x : ↥(s.schemeAt i)) (hx : x ∈ (s.center i).support) :
    orderAt (s.ideal i) x = (μ : ℕ∞) :=
  le_antisymm (hord i (le_of_lt hi) x) ((mem_orderAtLeastLocus_iff _ _ _).1 (s.center_order i hi hx))
end
section
end
section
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
theorem _root_.solution (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissible)
    {M N : T.scheme.IdealSheafData} (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedSequenceOfBlowups T.structMap N μ T.boundary)
    (hord : ∀ i ≤ s.length, ∀ x : ↥(s.schemeAt i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i ≤ s.length) :
    IsMonomialSplitting (s.boundary i) (MarkedSequenceOfBlowups.controlledTransform s T.ideal T.mult i)
        (MarkedSequenceOfBlowups.monomialFactor s M T.mult i) (s.ideal i) ∧
      (i < s.length →
        (∀ x ∈ (s.center i).support, orderAt (s.ideal i) x = (μ : ℕ∞)) ∧
        (↑(s.center i).support : Set ↥(s.schemeAt i)) ⊆
          orderAtLeastLocus (MarkedSequenceOfBlowups.controlledTransform s T.ideal T.mult i) T.mult ∧
        ∃ Bd : (s.schemeAt (i + 1)).IdealSheafData,
          s.exceptionalDivisor i ^ T.mult * Bd =
            (MarkedSequenceOfBlowups.controlledTransform s T.ideal T.mult i).comap (s.transitionMapSucc i)) := by
  have hECNC : EffectiveCartierSupportContainsNoComponent.{u} := effectiveCartierSupportContainsNoComponent
  have hadm : (T.withIdealAndMult N μ).IsAdmissible := hT.withIdealAndMult hsplit hμ
  have hsplit_all : ∀ j, j ≤ s.length →
      IsMonomialSplitting (s.boundary j) (MarkedSequenceOfBlowups.controlledTransform s T.ideal T.mult j)
        (MarkedSequenceOfBlowups.monomialFactor s M T.mult j) (s.ideal j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [s.boundary_zero, s.ideal_zero]
        exact hsplit.comap_iso s.isoZero
    | succ n ih =>
        intro hn
        have hn' : n < s.length := hn
        have hsp := ih (le_of_lt hn')
        have hdiv : s.exceptionalDivisor n ^ T.mult *
            ((MarkedSequenceOfBlowups.monomialFactor s M T.mult n).comap (s.transitionMapSucc n)
              * s.exceptionalDivisor n ^ (μ - T.mult) * s.ideal (n + 1))
            = (MarkedSequenceOfBlowups.controlledTransform s T.ideal T.mult n).comap (s.transitionMapSucc n) :=
          exceptionalDivisor_pow_mul_comap_mul_eq_comap s T.mult hμ n hn' _ _ hsp.eq_mul
        have htw := exceptionalDivisor_pow_mul_controlledTransform_succ s T.ideal T.mult n ⟨_, hdiv⟩
        have heq : MarkedSequenceOfBlowups.controlledTransform s T.ideal T.mult (n + 1)
            = MarkedSequenceOfBlowups.monomialFactor s M T.mult (n + 1) * s.ideal (n + 1) := by
          refine eq_of_isLocallyGeneratedByNonZeroDivisor_pow_mul_eq_mul (isLocallyGeneratedByNonZeroDivisor_exceptionalDivisor s n hn')
            T.mult ?_
          rw [htw, ← hdiv]
          simp only [MarkedSequenceOfBlowups.monomialFactor_succ, mul_comm, mul_left_comm]
        have hTn := MarkedIdealWithBoundary.IsAdmissible.transformAt hECNC hadm s n (le_of_lt hn')
        have hsm : AlgebraicGeometry.Smooth ((s.center n).subschemeι ≫ s.projectionToSpec n) := by
          rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
          exact s.center_smooth n hn'
        have hsnc : HasStrictNormalCrossingsWith (s.projectionToSpec n) (s.center n) (s.boundary n) := by
          rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
          exact s.center_snc n hn'
        have hbl : Blowup.IsBlowupAlongIdealSheaf (s.transitionMapSucc n) (s.center n) := s.isBlowupAlongIdealSheaf_blowupMorphism n hn'
        have hbnd : s.boundary (n + 1) =
            List.map (Blowup.strictTransform (s.transitionMapSucc n) (s.center n)) (s.boundary n) ++
              [Blowup.exceptionalIdeal (s.transitionMapSucc n) (s.center n)] := s.boundary_succ n hn'
        have hExcMem : Blowup.exceptionalIdeal (s.transitionMapSucc n) (s.center n) ∈ s.boundary (n + 1) := by
          rw [hbnd]
          simp
        have hExcMem' : s.exceptionalDivisor n ∈ s.boundary (n + 1) := by
          rw [exceptionalDivisor_eq_exceptionalIdeal]
          exact hExcMem
        have hSTmem : ∀ D₀ ∈ s.boundary n,
            Blowup.strictTransform (s.transitionMapSucc n) (s.center n) D₀ ∈ s.boundary (n + 1) := by
          intro D₀ hD₀
          rw [hbnd]
          exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, hD₀, rfl⟩)
        have hfac : ∀ D₀ ∈ s.boundary n, ∀ x' : ↥(s.schemeAt (n + 1)),
            ∃ (U : (s.schemeAt (n + 1)).Opens) (ε : ℕ), x' ∈ U ∧
              (D₀.comap (s.transitionMapSucc n)).comap U.ι =
                (Blowup.strictTransform (s.transitionMapSucc n) (s.center n) D₀).comap U.ι *
                  (Blowup.exceptionalIdeal (s.transitionMapSucc n) (s.center n)).comap U.ι ^ ε := by
          intro D₀ hD₀ x'
          obtain ⟨U, ε, hxU, _, _, hEq⟩ :=
            hG.monomialInputs.blowup_total_transform _ hTn (s.center n) hsm hsnc _
              (s.transitionMapSucc n) hbl D₀ hD₀ x'
          exact ⟨U, ε, hxU, hEq⟩
        have hmonD : ∀ D₀ ∈ s.boundary n,
            IsMonomialIn (s.boundary (n + 1)) (D₀.comap (s.transitionMapSucc n)) := by
          intro D₀ hD₀
          exact isMonomialIn_of_locally_eq_mul_pow _ _ _ _ (hSTmem D₀ hD₀) hExcMem (hfac D₀ hD₀)
        have hmonM : IsMonomialIn (s.boundary (n + 1))
            ((MarkedSequenceOfBlowups.monomialFactor s M T.mult n).comap (s.transitionMapSucc n)) := by
          refine isMonomialIn_of_forall_mem ?_ (hsp.monomial.comap (s.transitionMapSucc n))
          intro D hD
          obtain ⟨D₀, hD₀, rfl⟩ := List.mem_map.1 hD
          exact hmonD D₀ hD₀
        refine ⟨heq, ?_, ?_, ?_⟩
        · intro x hx
          rw [MarkedSequenceOfBlowups.monomialFactor_succ] at hx
          rcases support_mul_subset _ _ hx with hx1 | hx2
          · rw [support_comap_coe] at hx1
            obtain ⟨D₀, hD₀, hxD⟩ := Set.mem_iUnion₂.1 (hsp.monomial_support hx1)
            have hx' : x ∈ (↑((D₀.comap (s.transitionMapSucc n))).support : Set ↥(s.schemeAt (n + 1))) := by
              rw [support_comap_coe]
              exact hxD
            rcases support_subset_union_of_locally_eq_mul_pow _ _ _ (hfac D₀ hD₀) hx' with h1 | h2
            · exact Set.mem_iUnion₂.2 ⟨_, hSTmem D₀ hD₀, h1⟩
            · exact Set.mem_iUnion₂.2 ⟨_, hExcMem, h2⟩
          · exact Set.mem_iUnion₂.2 ⟨_, hExcMem', support_pow_subset _ _ hx2⟩
        · rw [MarkedSequenceOfBlowups.monomialFactor_succ]
          exact isMonomialIn_mul _ hmonM (isMonomialIn_pow _ (isMonomialIn_of_mem hExcMem') _)
        · intro D hD C hCirr hCsubD hCmax hCsub
          rw [hbnd] at hD
          rcases List.mem_append.1 hD with hD' | hD'
          · obtain ⟨D₀, hD₀, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨η', C0, hCeq, _, hC0comp, _, hC0eq⟩ :=
              hG.strictTransform_components _ hTn (s.center n) hsm hsnc _ (s.transitionMapSucc n) hbl
                D₀ hD₀ C (isIrreducibleComponentOf_of_maximal hCirr hCsubD hCmax)
            obtain ⟨hc1, hc2, hc3⟩ := isIrreducible_subset_maximal_of_isIrreducibleComponentOf hC0comp
            have hηC : η' ∈ C := by
              rw [hCeq]
              exact subset_closure (Set.mem_singleton η')
            have h2 : η' ∈
                (↑((s.ideal n).comap (s.transitionMapSucc n)).support : Set ↥(s.schemeAt (n + 1))) := by
              rw [← s.ideal_succ n hn']
              exact support_subset_support_mul_right _ _ (hCsub hηC)
            rw [support_comap_coe] at h2
            have hsub0 : C0 ⊆ (↑(s.ideal n).support : Set ↥(s.schemeAt n)) := by
              rw [hC0eq]
              exact closure_minimal (Set.singleton_subset_iff.2 h2) (s.ideal n).support.2
            exact hsp.transversal D₀ hD₀ C0 hc1 hc2 hc3 hsub0
          · rw [List.mem_singleton] at hD'
            subst hD'
            exact hG.exceptional_components_not_subset _ hTn (s.center n) hsm hsnc _
              (s.transitionMapSucc n) hbl (s.ideal n) μ (orderAt_eq_of_mem_center_support s hord n hn')
              (s.ideal (n + 1)) (s.ideal_succ n hn') C (isIrreducibleComponentOf_of_maximal hCirr hCsubD hCmax) hCsub
  refine ⟨hsplit_all i hi, ?_⟩
  intro hilt
  refine ⟨fun x hx => orderAt_eq_of_mem_center_support s hord i hilt x hx, ?_, ?_⟩
  · refine subset_orderAtLeastLocus_of_eq_mul _ _ _ (hsplit_all i hi).eq_mul T.mult _ ?_
    intro x hx
    exact orderAtLeastLocus_subset_of_le (s.ideal i) hμ (s.center_order i hilt hx)
  · exact ⟨_, exceptionalDivisor_pow_mul_comap_mul_eq_comap s T.mult hμ i hilt _ _ (hsplit_all i hi).eq_mul⟩
end FunctorialResolution.EmbeddedResolution
