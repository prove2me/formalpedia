-- Prove2me | solution 1 for QEC.Coding.BDL26RZFiniteBlockTransport.two_run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T11:56:49.386325+00:00
-- url     : https://prove2.me/submissions/3f23c52b-ee3f-44ed-9abc-d0afb760bd74

import Definitions.hex_ed.hex_95.Def_QEC_Coding_FiniteAlternatingConstruction_RZErrorPullback
import Definitions.hex_79.hex_de.Def_QEC_Coding_FiniteAlternatingConstruction_RZFiniteBlockTransport
import Theorems.hex_20.hex_42.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_Coordinates_input_subset_star
import Theorems.hex_40.hex_12.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_Coordinates_parity_support
import Theorems.hex_0f.hex_58.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_Coordinates_lower_syndrome_support
import Theorems.hex_4f.hex_3a.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_Coordinates_map1_support
import Theorems.hex_b5.hex_db.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_Coordinates_supported_filling
import Theorems.hex_29.hex_c3.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_zBlock_eq_correctionRegion
import Theorems.hex_cb.hex_51.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_lowerError_coordinates
import Theorems.hex_0d.hex_45.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_delta0_coordinates
import Theorems.hex_37.hex_88.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_delta1_coordinates
import Theorems.hex_4b.hex_51.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_map1_coordinates
import Theorems.hex_07.hex_41.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_lowerError_delta
import Theorems.hex_23.hex_10.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_correction_difference_support
import Theorems.hex_f5.hex_72.Thm_QEC_Coding_BDL26RZFiniteBlockTransport_map2_coordinates
import Theorems.hex_da.hex_52.Thm_QEC_Coding_BDL26DecodingGraph_correctionRegion_mem
import Theorems.hex_d0.hex_84.Thm_QEC_Coding_BDL26DecodingGraph_syndromeRegion_mem
import Theorems.hex_e5.hex_66.Thm_QEC_Coding_BDL26FiniteAlternatingCore_alternatingCarrier_zero
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_source_val
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_target_val
import Theorems.hex_46.hex_0c.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_source_val
import Theorems.hex_ce.hex_63.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_target_val
import Theorems.hex_1c.hex_ec.Thm_QEC_Coding_BDL26FiniteCohomology_finiteH1Equiv_zero
import Theorems.hex_1c.hex_f8.Thm_QEC_Coding_BDL26FiniteCohomology_generator_value
import Theorems.hex_88.hex_1f.Thm_QEC_Coding_BDL26FiniteCohomology_prefixCocycle_value
import Theorems.hex_cf.hex_8f.Thm_QEC_Coding_BDL26FiniteCohomology_prefixCocycle_zero
import Theorems.hex_98.hex_91.Thm_QEC_Coding_BDL26FiniteTannerSquare_doubleCylinderEndInclusion_apply
import Theorems.hex_2c.hex_8f.Thm_QEC_Coding_BDL26RXCohomology_equiv_mk
import Theorems.hex_f6.hex_bb.Thm_QEC_Coding_BDL26RXDecoderAdapter_presentationOutput_coarse
import Theorems.hex_27.hex_50.Thm_QEC_Coding_BDL26RXDecoderAdapter_presentationOutput_components
import Theorems.hex_9c.hex_2a.Thm_QEC_Coding_BDL26RXDecoderAdapter_presentationOutput_correction
import Theorems.hex_31.hex_22.Thm_QEC_Coding_BDL26RXDecoderAdapter_qCorrectionEquiv_val
import Theorems.hex_52.hex_29.Thm_QEC_Coding_BDL26RXDecoderAdapter_qRepresentative_value
import Theorems.hex_99.hex_cf.Thm_QEC_Coding_BDL26RXDecoderAdapter_qSyndromeEquiv_val
import Theorems.hex_b9.hex_14.Thm_QEC_Coding_BDL26RXDecoderAdapter_regionExtension_apply
import Theorems.hex_54.hex_6a.Thm_QEC_Coding_BDL26RXDecoderAdapter_transpose_wordEquiv_symm
import Theorems.hex_59.hex_97.Thm_QEC_Coding_BDL26RXDecoderAdapter_xCorrectionEquiv_val
import Theorems.hex_c6.hex_7a.Thm_QEC_Coding_BDL26RXDecoderAdapter_xLift_other
import Theorems.hex_ed.hex_5d.Thm_QEC_Coding_BDL26RXDecoderAdapter_xLift_same
import Theorems.hex_ad.hex_3b.Thm_QEC_Coding_BDL26RXDecoderAdapter_xSyndromeEquiv_val
import Theorems.hex_21.hex_50.Thm_QEC_Coding_BDL26RXDecoderAdapter_zPairEquiv_val
import Theorems.hex_d4.hex_d6.Thm_QEC_Coding_BDL26RXDecoderAdapter_zSyndromeEquiv_val
import Theorems.hex_99.hex_4c.Thm_QEC_Coding_BDL26RXLocalReplacement_xLocalWordPush_single
import Theorems.hex_cd.hex_1c.Thm_QEC_Coding_BDL26RZCohomology_backward_mk
import Theorems.hex_1d.hex_41.Thm_QEC_Coding_BDL26RZCohomology_equiv_mk
import Theorems.hex_e9.hex_5a.Thm_QEC_Coding_BDL26RZCohomology_equiv_symm_mk
import Theorems.hex_f8.hex_4f.Thm_QEC_Coding_BDL26RZCohomology_forward_mk
import Theorems.hex_ae.hex_55.Thm_QEC_Coding_BDL26RZDecoderAdapter_presentationOutput_coarse
import Theorems.hex_67.hex_4b.Thm_QEC_Coding_BDL26RZDecoderAdapter_presentationOutput_components
import Theorems.hex_97.hex_58.Thm_QEC_Coding_BDL26RZDecoderAdapter_presentationOutput_correction
import Theorems.hex_2c.hex_5b.Thm_QEC_Coding_BDL26RZErrorPullback_potential_cocycle
import Theorems.hex_bb.hex_75.Thm_QEC_Coding_BDL26RZErrorPullback_updated_delta
import Theorems.hex_8e.hex_d6.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzFace_card
import Theorems.hex_80.hex_88.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzQ_card
import Theorems.hex_59.hex_75.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzX_card
import Theorems.hex_51.hex_18.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzZ_card
import Theorems.hex_f3.hex_8f.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_map2Coord_canonicalBasis
import Theorems.hex_63.hex_2a.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary0_canonicalBasis_apply
import Theorems.hex_14.hex_b2.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary1_canonicalBasis_apply
import Theorems.hex_70.hex_f7.Thm_QEC_Coding_BDL26ReplacementSupport_fiberPart_apply
import Theorems.hex_81.hex_17.Thm_QEC_Coding_BDL26ReplacementSupport_rxQOutgoing_nonincident
import Theorems.hex_d3.hex_9a.Thm_QEC_Coding_BDL26SeedCohomology_equivalence_classOf
import Theorems.hex_fb.hex_8b.Thm_QEC_Coding_BDL26SeedCohomology_equivalence_symm_apply
import Theorems.hex_80.hex_19.Thm_QEC_Coding_BDL26SeedCohomology_stateZeroEquivalence_classOf
import Theorems.hex_04.hex_bd.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0DoubleCylinderEdge_card
import Theorems.hex_53.hex_62.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0DoubleCylinderVertex_card
import Theorems.hex_64.hex_79.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0StarEdge_card
import Theorems.hex_42.hex_69.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0StarVertex_card
import Theorems.hex_3c.hex_79.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0SubdivisionEdge_card
import Theorems.hex_82.hex_ec.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0SubdivisionVertex_card
import Theorems.hex_81.hex_58.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4DoubleCylinderEdge_card
import Theorems.hex_24.hex_3c.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4DoubleCylinderVertex_card
import Theorems.hex_e7.hex_d3.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4StarEdge_card
import Theorems.hex_e5.hex_44.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4StarVertex_card
import Theorems.hex_78.hex_3a.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4SubdivisionEdge_card
import Theorems.hex_43.hex_cb.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4SubdivisionVertex_card
import Theorems.hex_c9.hex_c0.Thm_QEC_Coding_BDL26TannerLocalRegularity_qDoubleCylinderEndRestriction_apply
import Theorems.hex_48.hex_16.Thm_QEC_Coding_BDL26TopOwnerIsolation_markedAdjacent_iff
import Theorems.hex_31.hex_d6.Thm_QEC_Coding_BDL26XLocalConnectingWeight_copiedQ_image_copy
import Theorems.hex_b9.hex_34.Thm_QEC_Coding_BDL26XLocalConnectingWeight_copiedQ_image_vertical
import Theorems.hex_10.hex_dc.Thm_QEC_Coding_BDL26XLocalConnectingWeight_verticalZ_image_copy
import Theorems.hex_8a.hex_d5.Thm_QEC_Coding_BDL26XLocalConnectingWeight_verticalZ_image_vertical
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_b8.hex_6c.Thm_QEC_Coding_ClassicalWeightReduction_boundary_single
import Theorems.hex_17.hex_8d.Thm_QEC_Coding_ClassicalWeightReduction_linearMapOfBasisImages_single
import Theorems.hex_19.hex_ca.Thm_QEC_Coding_ClassicalWeightReduction_originalBoundary_single
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_e8.hex_f3.Thm_QEC_Coding_MultiscaleDecoder_AuditedLeafAdapters_rzOutput_correction
import Theorems.hex_57.hex_91.Thm_QEC_Coding_MultiscaleDecoder_RZCoarseGraining_coarseSyndrome_coe
import Theorems.hex_1f.hex_72.Thm_QEC_Coding_MultiscaleDecoder_RZCoarseGraining_localCorrectionComponent_supported
import Theorems.hex_cc.hex_7c.Thm_QEC_Coding_MultiscaleDecoder_historicalZeroSyndromeInput_supportFitsRadiusTwo
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_4a.hex_89.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorOperator_adjoint_eq_self
import Theorems.hex_1e.hex_6a.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorSupport_eq_support
import Theorems.hex_fd.hex_82.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_term_adjoint_eq_self
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm
import Theorems.hex_35.hex_29.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridCellQubits_iff
import Theorems.hex_96.hex_14.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridOccupiedCells_iff
import Theorems.hex_27.hex_68.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_qubitsInRectangle_iff
import Theorems.hex_78.hex_fd.Thm_QEC_Locality_centeredRectangleClippedGrowthRadius_zero
import Theorems.hex_43.hex_40.Thm_QEC_Locality_mem_centeredRectangleQubits_iff
import Theorems.hex_b8.hex_cf.Thm_QEC_Locality_mem_longInteractionEndpointQubits_iff
import Theorems.hex_7a.hex_45.Thm_QEC_Locality_mem_longNeighborsOf_iff
import Theorems.hex_3d.hex_e8.Thm_QEC_Locality_mem_squareQubits_iff
import Theorems.hex_c9.hex_3a.Thm_QEC_Locality_squareGrowthRadius_succ_sub
import Theorems.hex_11.hex_7e.Thm_QEC_Locality_squareGrowthRadius_zero
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_6f.hex_d0.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inl
import Theorems.hex_56.hex_1b.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inr
import Theorems.hex_60.hex_55.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inl
import Theorems.hex_d6.hex_a3.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inr
import Theorems.hex_de.hex_26.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_eq_checkSupport
import Theorems.hex_5f.hex_32.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inl
import Theorems.hex_e8.hex_fb.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inr
import Theorems.hex_65.hex_ff.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inl
import Theorems.hex_60.hex_4a.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inr
import Theorems.hex_3e.hex_35.Thm_QEC_QLDPC_mem_chainComplexCSSRowChecks
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.BDL26DecodingGraph.correctionRegion_mem
attribute [local simp] QEC.Coding.BDL26DecodingGraph.syndromeRegion_mem
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.alternatingCarrier_zero
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_target_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_target_val
attribute [local simp] QEC.Coding.BDL26FiniteCohomology.finiteH1Equiv_zero
attribute [local simp] QEC.Coding.BDL26FiniteCohomology.generator_value
attribute [local simp] QEC.Coding.BDL26FiniteCohomology.prefixCocycle_value
attribute [local simp] QEC.Coding.BDL26FiniteCohomology.prefixCocycle_zero
attribute [local simp] QEC.Coding.BDL26FiniteTannerSquare.doubleCylinderEndInclusion_apply
attribute [local simp] QEC.Coding.BDL26RXCohomology.equiv_mk
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.presentationOutput_coarse
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.presentationOutput_components
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.presentationOutput_correction
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.qCorrectionEquiv_val
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.qRepresentative_value
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.qSyndromeEquiv_val
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.regionExtension_apply
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.transpose_wordEquiv_symm
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.xCorrectionEquiv_val
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.xLift_other
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.xLift_same
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.xSyndromeEquiv_val
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.zPairEquiv_val
attribute [local simp] QEC.Coding.BDL26RXDecoderAdapter.zSyndromeEquiv_val
attribute [local simp] QEC.Coding.BDL26RXLocalReplacement.xLocalWordPush_single
attribute [local simp] QEC.Coding.BDL26RZCohomology.backward_mk
attribute [local simp] QEC.Coding.BDL26RZCohomology.equiv_mk
attribute [local simp] QEC.Coding.BDL26RZCohomology.equiv_symm_mk
attribute [local simp] QEC.Coding.BDL26RZCohomology.forward_mk
attribute [local simp] QEC.Coding.BDL26RZDecoderAdapter.presentationOutput_coarse
attribute [local simp] QEC.Coding.BDL26RZDecoderAdapter.presentationOutput_components
attribute [local simp] QEC.Coding.BDL26RZDecoderAdapter.presentationOutput_correction
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzFace_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzQ_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzX_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzZ_card
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.map2Coord_canonicalBasis
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary0_canonicalBasis_apply
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary1_canonicalBasis_apply
attribute [local simp] QEC.Coding.BDL26ReplacementSupport.fiberPart_apply
attribute [local simp] QEC.Coding.BDL26ReplacementSupport.rxQOutgoing_nonincident
attribute [local simp] QEC.Coding.BDL26SeedCohomology.equivalence_classOf
attribute [local simp] QEC.Coding.BDL26SeedCohomology.equivalence_symm_apply
attribute [local simp] QEC.Coding.BDL26SeedCohomology.stateZeroEquivalence_classOf
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.qDoubleCylinderEndRestriction_apply
attribute [local simp] QEC.Coding.BDL26TopOwnerIsolation.markedAdjacent_iff
attribute [local simp] QEC.Coding.BDL26XLocalConnectingWeight.copiedQ_image_copy
attribute [local simp] QEC.Coding.BDL26XLocalConnectingWeight.copiedQ_image_vertical
attribute [local simp] QEC.Coding.BDL26XLocalConnectingWeight.verticalZ_image_copy
attribute [local simp] QEC.Coding.BDL26XLocalConnectingWeight.verticalZ_image_vertical
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.ClassicalWeightReduction.boundary_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.linearMapOfBasisImages_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.originalBoundary_single
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.MultiscaleDecoder.RZCoarseGraining.coarseSyndrome_coe
attribute [local simp] QEC.Coding.MultiscaleDecoder.historicalZeroSyndromeInput_supportFitsRadiusTwo
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorOperator_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorSupport_eq_support
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.term_adjoint_eq_self
attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2
attribute [local simp] QEC.Locality.MarkedSeparatorSpine.exposedSide_stop
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridCellQubits_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridOccupiedCells_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_qubitsInRectangle_iff
attribute [local simp] QEC.Locality.centeredRectangleClippedGrowthRadius_zero
attribute [local simp] QEC.Locality.mem_centeredRectangleQubits_iff
attribute [local simp] QEC.Locality.mem_longInteractionEndpointQubits_iff
attribute [local simp] QEC.Locality.mem_longNeighborsOf_iff
attribute [local simp] QEC.Locality.mem_squareQubits_iff
attribute [local simp] QEC.Locality.squareGrowthRadius_succ_sub
attribute [local simp] QEC.Locality.squareGrowthRadius_zero
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inr
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_eq_checkSupport
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inr
attribute [local simp] QEC.QLDPC.mem_chainComplexCSSRowChecks
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


section
noncomputable section
namespace QEC.Coding.BDL26RZFiniteBlockTransport
open BDL26FiniteAlternatingCore
open Classical BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge BDL26ReplacementSupport
open BDL26ReplacementCochainMaps BDL26LevelTwoDistance BDL26IndexedDecoder
open MultiscaleDecoder RZCoarseGraining RZCoarseGrainingData
open scoped BigOperators Classical
private theorem twice {α : Type*} (w : Word (ZMod 2) α) : w+w=0 := by
  funext x
  exact CharTwo.add_self_eq_zero _
private theorem zero_off {α : Type*} [Fintype α]
    (w : Word (ZMod 2) α) (Y : Finset α) (h : hammingSupport w ⊆ Y)
    (x : α) (hx : x ∉ Y) : w x=0 := by
  by_contra hn
  exact hx (h (by simpa [hammingSupport] using hn))
private theorem supported {α : Type*} [Fintype α]
    (w : Word (ZMod 2) α) (Y : Finset α) (h : ∀ x, x ∉ Y → w x=0) :
    hammingSupport w ⊆ Y := by
  intro x hx
  by_contra hn
  exact (show w x≠0 by simpa [hammingSupport] using hx) (h x hn)
private theorem add_supported {α : Type*} [Fintype α]
    (a b : Word (ZMod 2) α) (Y : Finset α)
    (ha : hammingSupport a ⊆ Y) (hb : hammingSupport b ⊆ Y) :
    hammingSupport (a+b) ⊆ Y := by
  apply supported
  intro x hx
  simp only [Pi.add_apply,zero_off a Y ha x hx,zero_off b Y hb x hx,zero_add]
namespace Coordinates
variable (P : TannerSquarePresentation) (S : OddScale)
end Coordinates
open BDL26RZDecoderAdapter BDL26RZErrorPullback
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (odd : ¬i.val % 2=0)
private theorem read_support {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (f : Word BDL26FiniteTannerSquare.Field α → Word BDL26FiniteTannerSquare.Field β)
    (hf : ∀ w x, f w x=w (e.symm x)) (w : Word BDL26FiniteTannerSquare.Field α) (Y : Finset β) :
    hammingSupport (f w) ⊆ Y ↔
      hammingSupport w ⊆ Finset.univ.filter (fun x => e x ∈ Y) := by
  constructor
  · intro h x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,h ?_⟩
    simpa [hammingSupport,hf] using hx
  · intro h x hx
    have hh := h (show e.symm x ∈ hammingSupport w by simpa [hammingSupport,hf] using hx)
    simpa using (Finset.mem_filter.mp hh).2
private theorem read_input_support (Q0 : Finset (Old S depth i).Q)
    (Z0 : Finset (Old S depth i).Z) (w : Upper S depth i) :
    hammingSupport (read1 S depth i odd w) ⊆ Coordinates.inputBlocks (Old S depth i) S Q0 Z0 ↔
      hammingSupport w ⊆ inputBlocks S depth i odd Q0 Z0 := by
  rw [read_support _ _ (read1_apply S depth i odd)]
  have hset : (Finset.univ.filter fun p => coord1 S depth i odd p ∈
      Coordinates.inputBlocks (Old S depth i) S Q0 Z0)=inputBlocks S depth i odd Q0 Z0 := by
    ext p
    simp [inputBlocks,qBlocks,zBlocks,Coordinates.inputBlocks]
  rw [hset]
private theorem read_star_support (Q0 : Finset (Old S depth i).Q)
    (Z0 : Finset (Old S depth i).Z) (w : Upper S depth i) :
    hammingSupport (read1 S depth i odd w) ⊆ Coordinates.star (Old S depth i) S Q0 Z0 ↔
      hammingSupport w ⊆ star S depth i odd Q0 Z0 :=
  read_input_support S depth i odd Q0 _ w
private theorem run_components (a : Upper S depth i) :
    (run S depth i odd a).correction=∑ z,
      localCorrectionComponent (rzData S depth i odd) (rzData_localTopCohomology S depth i odd)
        z (errorSyndrome S depth i a).val := by
  exact AuditedLeafAdapters.rzOutput_correction
    (rzData S depth i odd) (rzData_localTopCohomology S depth i odd)
    (rzData_inducedCoboundaryCompatibility S depth i odd)
    (by change (i.val+1)%2=0; omega) (errorSyndrome S depth i a)
private theorem correction_parity_zero (a : Upper S depth i) :
    rzQParity (Old S depth i) S (read1 S depth i odd (run S depth i odd a).correction)=0 := by
  rw [run_components,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro z _
  funext q
  apply Finset.sum_eq_zero
  intro v _
  rw [read1_apply]
  apply localCorrectionComponent_supported
  intro hp
  rw [← zBlock_eq_correctionRegion] at hp
  simp [zBlocks,Coordinates.zBlocks] at hp
private theorem selected_map2_support (Z0 : Finset (Old S depth i).Z)
    (w : (indexedFamily S depth).Cochain2 i.castSucc) (hw : hammingSupport w ⊆ Z0) :
    hammingSupport (((indexedDecoderData S depth).selectedMap i).map2 w) ⊆
      syndromeBlocks S depth i odd Z0 := by
  apply (read_support (coord2 S depth i odd) (read2 S depth i odd)
    (read2_apply S depth i odd) _ _).mp
  rw [map2_coordinates]
  apply supported
  rintro ⟨z,v⟩ hz
  have hz' : z ∉ Z0 := by simpa [Coordinates.syndromeBlocks] using hz
  rw [map2Coord,wordPushforward_apply]
  apply Finset.sum_eq_zero
  intro z' _
  by_cases hh : (⟨z,v⟩ : RZZ (Old S depth i) S)=⟨z',rzMap1ZRoot (Old S depth i) (state S i.val).admissible z' S⟩
  · rw [if_pos hh]
    have hzz : z=z' := congrArg Sigma.fst hh
    exact zero_off w Z0 hw z' (fun hm => hz' (hzz.symm ▸ hm))
  · exact if_neg hh
section TopHistory
open BDL26OwnerIncidenceMasks BDL26CanonicalHistoryMarks
end TopHistory
section ConstructorWitness
end ConstructorWitness
end QEC.Coding.BDL26RZFiniteBlockTransport
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RZFiniteBlockTransport
open BDL26FiniteAlternatingCore
open Classical BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge BDL26ReplacementSupport
open BDL26ReplacementCochainMaps BDL26LevelTwoDistance BDL26IndexedDecoder
open MultiscaleDecoder RZCoarseGraining RZCoarseGrainingData
open scoped BigOperators Classical
open BDL26RZDecoderAdapter BDL26RZErrorPullback
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (odd : ¬i.val % 2=0)
namespace QEC.Coding.BDL26RZFiniteBlockTransport
theorem _root_.solution (_above : 2 ≤ i.val) (Q0 : Finset (Old S depth i).Q)
    (Z0 : Finset (Old S depth i).Z) (a b : Upper S depth i)
    (he : hammingSupport (a+b) ⊆ inputBlocks S depth i odd Q0 Z0) :
    ∃ p : Potential S depth i, Pullback S depth i odd Q0 Z0 a b p := by
  let P := Old S depth i
  let l := lowerError S depth i odd a b
  let E := updated S depth i odd a b
  let M := (indexedDecoderData S depth).selectedMap i
  have hl : hammingSupport l ⊆ Q0 := by
    change hammingSupport (lowerError S depth i odd a b) ⊆ Q0
    rw [lowerError_coordinates]
    exact Coordinates.parity_support P S Q0 Z0 _
      ((read_input_support S depth i odd Q0 Z0 _).mpr he)
  have hls := lowerError_delta S depth i odd a b
  have hlz : hammingSupport ((indexedFamily S depth).coboundary1 i.castSucc l) ⊆
      Coordinates.neighborZ P Q0 := by
    rw [indexedFamily_coboundary1]
    exact Coordinates.lower_syndrome_support P Q0 l hl
  have hinput : hammingSupport (a+b) ⊆ star S depth i odd Q0 Z0 :=
    (read_star_support S depth i odd Q0 Z0 _).mp
      (((read_input_support S depth i odd Q0 Z0 _).mpr he).trans
        (Coordinates.input_subset_star P S Q0 Z0))
  have hf := correction_difference_support S depth i odd Q0 Z0 a b he
  have hE : hammingSupport E ⊆ star S depth i odd Q0 Z0 := by
    have heq : E=(a+b)+((run S depth i odd a).correction+(run S depth i odd b).correction) := by
      dsimp only [E,updated]
      abel
    rw [heq]
    exact add_supported _ _ _ hinput (hf.trans Finset.subset_union_right)
  have hmap : hammingSupport (M.map1 l) ⊆ star S depth i odd Q0 Z0 := by
    dsimp only [M]
    apply (read_star_support S depth i odd Q0 Z0 _).mp
    rw [map1_coordinates]
    exact Coordinates.map1_support P S (state S i.val).admissible Q0 Z0 l hl
  let r := M.map1 l+E
  have hrs : hammingSupport r ⊆ star S depth i odd Q0 Z0 := add_supported _ _ _ hmap hE
  have hrc : (indexedFamily S depth).coboundary1 i.succ r=0 := by
    have hm := LinearMap.congr_fun M.commutes_coboundary1 l
    change (indexedFamily S depth).coboundary1 i.succ (M.map1 l)=
      M.map2 ((indexedFamily S depth).coboundary1 i.castSucc l) at hm
    have hdelta : (indexedFamily S depth).coboundary1 i.succ E=
        M.map2 ((run S depth i odd a).coarse.val+(run S depth i odd b).coarse.val) :=
      updated_delta S depth i odd a b
    have hls' : (indexedFamily S depth).coboundary1 i.castSucc l=
        (run S depth i odd a).coarse.val+(run S depth i odd b).coarse.val := hls
    dsimp only [r]
    rw [map_add,hm,hls',hdelta,twice]
  have hpc : rzQParity P S (read1 S depth i odd r)=0 := by
    let parity : Upper S depth i →ₗ[BDL26FiniteTannerSquare.Field]
        Word BDL26FiniteTannerSquare.Field P.Q :=
      (rzQParity P S).comp (read1 S depth i odd).toLinearMap
    have ha : parity (run S depth i odd a).correction=0 :=
      correction_parity_zero S depth i odd a
    have hb : parity (run S depth i odd b).correction=0 :=
      correction_parity_zero S depth i odd b
    have hEpar : parity E=l := by
      change parity ((a+b)+(run S depth i odd a).correction+(run S depth i odd b).correction)=l
      rw [map_add,map_add,ha,hb,add_zero,add_zero]
      exact (lowerError_coordinates S depth i odd a b).symm
    have hmpar : parity (M.map1 l)=l := by
      change rzQParity P S (read1 S depth i odd
        (((indexedDecoderData S depth).selectedMap i).map1 l))=l
      rw [map1_coordinates,rzQParity_map1Coord]
    change parity (M.map1 l+E)=0
    rw [map_add,hmpar,hEpar,twice]
  have hrc' : rzCoboundary1 P (state S i.val).admissible S (read1 S depth i odd r)=0 := by
    rw [← delta1_coordinates,hrc,map_zero]
  obtain ⟨pc,hpcob,hps⟩ := Coordinates.supported_filling P S (state S i.val).admissible
    (state S i.val).regular Q0 Z0 (read1 S depth i odd r) hrc' hpc
      ((read_star_support S depth i odd Q0 Z0 r).mpr hrs)
  let p := (read0 S depth i odd).symm pc
  have hp : (indexedFamily S depth).coboundary0 i.succ p=r := by
    apply (read1 S depth i odd).injective
    rw [delta0_coordinates]
    dsimp only [p]
    rw [LinearEquiv.apply_symm_apply,hpcob]
  have hpstar : hammingSupport p ⊆ potentialStar S depth i odd Q0 Z0 := by
    apply (read_support (coord0 S depth i odd) (read0 S depth i odd)
      (read0_apply S depth i odd) _ _).mp
    dsimp only [p]
    rw [LinearEquiv.apply_symm_apply]
    exact hps
  refine ⟨p,?_,hls,(updated_delta S depth i odd a b).symm,
    potential_cocycle S depth i p,hl,hlz,hE,hmap,hpstar,?_,?_⟩
  · rw [hp]
    dsimp only [r]
    symm
    calc
      _ = (E+E)+M.map1 l := by abel
      _ = _ := by rw [twice,zero_add]
  · rw [hp]
    exact hrs
  · rw [← hls]
    exact selected_map2_support S depth i odd _ _ hlz
end QEC.Coding.BDL26RZFiniteBlockTransport
