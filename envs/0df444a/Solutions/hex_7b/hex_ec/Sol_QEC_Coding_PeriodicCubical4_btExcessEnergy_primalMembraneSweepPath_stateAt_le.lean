-- Prove2me | solution 1 for QEC.Coding.PeriodicCubical4.btExcessEnergy_primalMembraneSweepPath_stateAt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:06:50.69252+00:00
-- url     : https://prove2.me/submissions/a03ea702-e649-4490-afd5-01a60e3dbf06

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_da.hex_8d.Def_QEC_Coding_Stabilizer_TwoDimensional_StripLogicalPath
import Definitions.hex_ed.hex_6e.Def_QEC_Coding_FourDimensionalToricCode_MembraneSweep
import Theorems.hex_1b.hex_af.Thm_QEC_Coding_PeriodicCubical4_btExcessEnergy_primalSweepPrefix_le
import Theorems.hex_4b.hex_af.Thm_QEC_Coding_PeriodicCubical4_primalMembraneSweepPath_endpoint
import Theorems.hex_70.hex_73.Thm_QEC_Coding_PeriodicCubical4_dualMembraneSweepPath_endpoint
import Theorems.hex_0e.hex_1a.Thm_QEC_Coding_PeriodicCubical4_primalMembraneSweepPath_stateAt_vector
import Theorems.hex_47.hex_56.Thm_QEC_Coding_PeriodicCubical4_length_primalMembraneSweepPath_increments
import Theorems.hex_8a.hex_e7.Thm_QEC_Coding_PeriodicCubical4_length_dualMembraneSweepPath_increments
import Theorems.hex_93.hex_b9.Thm_QEC_Coding_PeriodicCubical4_primalMembraneSweepPath_stateAt_vector_of_membrane_complete
import Theorems.hex_73.hex_f6.Thm_QEC_Coding_PeriodicCubical4_primalLoopLength_primalXYMembrane
import Theorems.hex_3c.hex_9d.Thm_QEC_Coding_PeriodicCubical4_dualLoopLength_dualXYMembrane
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_54.hex_a4.Thm_QEC_Coding_PauliErrorPath_accumulate_nil
import Theorems.hex_35.hex_69.Thm_QEC_Coding_PauliErrorPath_accumulate_singleton
import Theorems.hex_86.hex_3a.Thm_QEC_Coding_PauliErrorPath_append_increments
import Theorems.hex_e6.hex_b5.Thm_QEC_Coding_PauliErrorPath_endpoint_empty
import Theorems.hex_a5.hex_61.Thm_QEC_Coding_PauliErrorPath_endpoint_reverse
import Theorems.hex_7e.hex_e9.Thm_QEC_Coding_PauliErrorPath_endpoint_singleton
import Theorems.hex_8c.hex_20.Thm_QEC_Coding_PauliErrorPath_endpoint_take
import Theorems.hex_c4.hex_4b.Thm_QEC_Coding_PauliErrorPath_reverse_increments
import Theorems.hex_13.hex_39.Thm_QEC_Coding_PauliErrorPath_stateAt_length
import Theorems.hex_14.hex_dd.Thm_QEC_Coding_PauliErrorPath_stateAt_zero
import Theorems.hex_78.hex_b4.Thm_QEC_Coding_PauliErrorPath_states_getLast_eq_some
import Theorems.hex_dd.hex_f3.Thm_QEC_Coding_PauliErrorPath_states_head_eq_some
import Theorems.hex_0f.hex_eb.Thm_QEC_Coding_PauliErrorPath_states_length
import Theorems.hex_c4.hex_7f.Thm_QEC_Coding_PauliErrorPath_take_increments
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_89.hex_21.Thm_QEC_Coding_PeriodicCubical4_btExcessEnergy_primalMembrane
import Theorems.hex_9e.hex_20.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_code
import Theorems.hex_c8.hex_d4.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_generators
import Theorems.hex_56.hex_42.Thm_QEC_Coding_PeriodicCubical4_toricHamiltonian_term
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_ce.hex_b5.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_firstParity_cons_cons
import Theorems.hex_c7.hex_22.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_firstParity_nil
import Theorems.hex_7e.hex_3c.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_firstParity_singleton
import Theorems.hex_92.hex_93.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_length_rowMajorExactPath_increments
import Theorems.hex_9f.hex_3d.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_movingFrontier_iff
import Theorems.hex_fe.hex_e3.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_openHorizontalInterval_iff
import Theorems.hex_58.hex_e3.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_openVerticalInterval_iff
import Theorems.hex_29.hex_02.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_periodicHorizontalInterval_iff
import Theorems.hex_61.hex_b4.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_periodicVerticalInterval_iff
import Theorems.hex_cc.hex_75.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_rowMajorPrefix_iff
import Theorems.hex_5f.hex_ba.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_mem_seamFrontier_iff
import Theorems.hex_05.hex_4e.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_rowMajorExactPath_endpoint
import Theorems.hex_86.hex_5f.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_secondParity_cons_cons
import Theorems.hex_8e.hex_29.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_secondParity_nil
import Theorems.hex_7d.hex_13.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_secondParity_singleton
import Theorems.hex_a7.hex_21.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_binaryDagger
import Theorems.hex_a3.hex_dd.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_binaryOne
import Theorems.hex_30.hex_90.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_eq_of_vector_eq
import Theorems.hex_4a.hex_89.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorOperator_adjoint_eq_self
import Theorems.hex_1e.hex_6a.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorSupport_eq_support
import Theorems.hex_8b.hex_6c.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_length_alternatingWidths
import Theorems.hex_c7.hex_28.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_mem_regionUnion_iff
import Theorems.hex_d9.hex_af.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_mem_syndromeSupport
import Theorems.hex_6b.hex_f8.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_mem_violatedGenerators
import Theorems.hex_d7.hex_3f.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_pathHeight_empty
import Theorems.hex_fa.hex_d8.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_sum_alternatingWidths
import Theorems.hex_cf.hex_ec.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_syndromeSupport_binaryOne
import Theorems.hex_b3.hex_84.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_syndromeWeight_binaryOne
import Theorems.hex_fd.hex_82.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_term_adjoint_eq_self
import Theorems.hex_28.hex_57.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_unitDefectEnergy_binaryOne
import Theorems.hex_3c.hex_2b.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_violatedGenerators_binaryDagger
import Theorems.hex_6f.hex_76.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_violatedGenerators_binaryOne
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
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
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.PauliErrorPath.accumulate_nil
attribute [local simp] QEC.Coding.PauliErrorPath.accumulate_singleton
attribute [local simp] QEC.Coding.PauliErrorPath.append_increments
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_empty
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_reverse
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_singleton
attribute [local simp] QEC.Coding.PauliErrorPath.endpoint_take
attribute [local simp] QEC.Coding.PauliErrorPath.reverse_increments
attribute [local simp] QEC.Coding.PauliErrorPath.stateAt_length
attribute [local simp] QEC.Coding.PauliErrorPath.stateAt_zero
attribute [local simp] QEC.Coding.PauliErrorPath.states_getLast_eq_some
attribute [local simp] QEC.Coding.PauliErrorPath.states_head_eq_some
attribute [local simp] QEC.Coding.PauliErrorPath.states_length
attribute [local simp] QEC.Coding.PauliErrorPath.take_increments
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_code
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_generators
attribute [local simp] QEC.Coding.PeriodicCubical4.toricHamiltonian_term
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.firstParity_cons_cons
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.firstParity_nil
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.firstParity_singleton
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.length_rowMajorExactPath_increments
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_movingFrontier_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_openHorizontalInterval_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_openVerticalInterval_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_periodicHorizontalInterval_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_periodicVerticalInterval_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_rowMajorPrefix_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.mem_seamFrontier_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.rowMajorExactPath_endpoint
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.secondParity_cons_cons
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.secondParity_nil
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.secondParity_singleton
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_binaryDagger
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorOperator_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorSupport_eq_support
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.length_alternatingWidths
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.mem_regionUnion_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.mem_syndromeSupport
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.mem_violatedGenerators
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.pathHeight_empty
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.sum_alternatingWidths
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.syndromeSupport_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.syndromeWeight_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.term_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.unitDefectEnergy_binaryOne
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.violatedGenerators_binaryDagger
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.violatedGenerators_binaryOne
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


attribute [local simp] QEC.Coding.PeriodicCubical4.primalMembraneSweepPath_endpoint
attribute [local simp] QEC.Coding.PeriodicCubical4.dualMembraneSweepPath_endpoint
attribute [local simp] QEC.Coding.PeriodicCubical4.length_primalMembraneSweepPath_increments
attribute [local simp] QEC.Coding.PeriodicCubical4.length_dualMembraneSweepPath_increments
attribute [local simp] QEC.Coding.PeriodicCubical4.primalLoopLength_primalXYMembrane
attribute [local simp] QEC.Coding.PeriodicCubical4.dualLoopLength_dualXYMembrane

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic StabilizerCode.LocalStabilizerHamiltonian
variable {L : Nat} [NeZero L] [Fact (1 < L)]
namespace QEC.Coding.PeriodicCubical4
theorem _root_.solution
    (z w : ZMod L) (n : Nat)
    (hn : n ≤ (primalMembraneSweepPath z w).increments.length) :
    (toricHamiltonian (L := L)).btExcessEnergy
        ((primalMembraneSweepPath z w).stateAt n) ≤ 64 * L := by
  by_cases hcore : n ≤ (primalSweepOrder z w).length
  · by_cases hgeom : n ≤ L * L
    · calc
        (toricHamiltonian (L := L)).btExcessEnergy
            ((primalMembraneSweepPath z w).stateAt n) =
            (toricHamiltonian (L := L)).btExcessEnergy
              (primalMembraneError (primalSweepPrefix z w n)) :=
          (toricHamiltonian (L := L)).btExcessEnergy_eq_of_vector_eq _ _
            (primalMembraneSweepPath_stateAt_vector z w n hgeom)
        _ ≤ 64 * L := btExcessEnergy_primalSweepPrefix_le z w n hgeom
    · have hmembrane : L * L ≤ n := by omega
      calc
        (toricHamiltonian (L := L)).btExcessEnergy
            ((primalMembraneSweepPath z w).stateAt n) =
            (toricHamiltonian (L := L)).btExcessEnergy
              (primalMembraneError (primalXYMembrane z w)) :=
          (toricHamiltonian (L := L)).btExcessEnergy_eq_of_vector_eq _ _
            (primalMembraneSweepPath_stateAt_vector_of_membrane_complete
              z w n hmembrane hcore)
        _ = 0 := by rw [btExcessEnergy_primalMembrane]; simp
        _ ≤ 64 * L := Nat.zero_le _
  · have hnEnd :
        n = (primalMembraneSweepPath z w).increments.length := by
      rw [length_primalMembraneSweepPath_increments] at hn ⊢
      omega
    subst n
    rw [PauliErrorPath.stateAt_length, primalMembraneSweepPath_endpoint,
      btExcessEnergy_primalMembrane]
    simp
end QEC.Coding.PeriodicCubical4
