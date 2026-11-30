-- Prove2me | solution 1 for QEC.Distillation.Why24ConstantOverhead.why24_constant_overhead_distillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T10:37:39.538932+00:00
-- url     : https://prove2.me/submissions/22c95118-3053-4c03-b14f-38dfe57e6652

import Mathlib.Data.Nat.Choose.Bounds
import Definitions.hex_1e.hex_af.Def_QEC_Distillation_Universality_AdaptiveIdealClifford
import Definitions.hex_6b.hex_af.Def_QEC_Distillation_Triorthogonal_Concatenation
import Definitions.hex_e8.hex_e6.Def_QEC_Distillation_ConstantOverheadProtocol_OneRound
import Definitions.hex_57.hex_ea.Def_QEC_Distillation_ConstantOverheadProtocol_ResourceConversions
import Definitions.hex_ae.hex_b3.Def_QEC_Results_Distillation_ConstantOverhead
import Theorems.hex_bb.hex_48.Thm_QEC_Distillation_Why24ConstantOverhead_why24GeometricErrorEnvelope_tendsto_zero
import Theorems.hex_09.hex_ac.Thm_QEC_Distillation_Why24ConstantOverhead_why24InputOutputRatio_le_overhead
import Theorems.hex_c9.hex_7e.Thm_QEC_Distillation_Why24ConstantOverhead_why24ConvertedTInputOutputRatio_le_overhead
import Theorems.hex_a4.hex_77.Thm_QEC_Distillation_Why24ConstantOverhead_why24CatalystSeedCost_pos
import Theorems.hex_cd.hex_35.Thm_QEC_Distillation_Why24ConstantOverhead_why24CatalystSeedCost_perFreshOutput_tendsto_zero
import Theorems.hex_63.hex_ef.Thm_Ideal_Factors_quotientResidueEquiv_mk
import Theorems.hex_c7.hex_db.Thm_QEC_Coding_AlgebraicGeometry_Differential_coe_rationalAdicPolynomialDifferential
import Theorems.hex_d1.hex_7e.Thm_QEC_Coding_AlgebraicGeometry_DirectFactorResidueTransport_directFactorResidueEquiv_algebraMap
import Theorems.hex_5b.hex_f8.Thm_QEC_Coding_AlgebraicGeometry_DirectFactorSmithTraceResidue_directBaseResidueRationalAdicEquiv_quotientResidueEquiv
import Theorems.hex_27.hex_fe.Thm_QEC_Coding_AlgebraicGeometry_Divisor_degree_zero
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
import Theorems.hex_4c.hex_c6.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_rationalAdicPolynomialToValuationRing
import Theorems.hex_4b.hex_7d.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_globalAdeleSmulIntoDifferentialSpace_coe
import Theorems.hex_dd.hex_aa.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_polarDivisor_zero
import Theorems.hex_7f.hex_1a.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalAdicIdealResidueEquiv_mk
import Theorems.hex_7c.hex_64.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalAdicResidueEquiv_mk
import Theorems.hex_ed.hex_92.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalPlaceEquiv_apply_none
import Theorems.hex_dc.hex_b9.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalPlaceEquiv_apply_some
import Theorems.hex_21.hex_16.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackageEquiv_order
import Theorems.hex_d9.hex_8c.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackageEquiv_valuation
import Theorems.hex_5a.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackage_valuation
import Theorems.hex_93.hex_93.Thm_QEC_Coding_AlgebraicGeometry_InverseFibreDirectFactor_infinityFibreEquivDirectFactors_apply_asIdeal
import Theorems.hex_63.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_apply
import Theorems.hex_a6.hex_dd.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_symm_apply
import Theorems.hex_2c.hex_34.Thm_QEC_Coding_AlgebraicGeometry_agEvaluationLinearMap_apply
import Theorems.hex_a6.hex_33.Thm_QEC_Coding_AlgebraicGeometry_agWordStar_apply
import Theorems.hex_cc.hex_d2.Thm_QEC_Coding_AlgebraicGeometry_entrywiseMatrixDerivation_add
import Theorems.hex_2e.hex_45.Thm_QEC_Coding_AlgebraicGeometry_entrywiseMatrixDerivation_apply
import Theorems.hex_18.hex_ae.Thm_QEC_Coding_AlgebraicGeometry_entrywiseMatrixDerivation_one
import Theorems.hex_91.hex_3e.Thm_QEC_Coding_AlgebraicGeometry_entrywisePolynomialDerivative_apply
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_5b.hex_97.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_xCode
import Theorems.hex_37.hex_e1.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_zCode
import Theorems.hex_db.hex_59.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary1
import Theorems.hex_6d.hex_91.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary2
import Theorems.hex_b9.hex_da.Thm_QEC_Coding_HypergraphProduct_mem_firstCode_iff
import Theorems.hex_de.hex_06.Thm_QEC_Coding_HypergraphProduct_mem_firstTransposeCode_iff
import Theorems.hex_a4.hex_d7.Thm_QEC_Coding_HypergraphProduct_mem_secondCode_iff
import Theorems.hex_dc.hex_46.Thm_QEC_Coding_HypergraphProduct_mem_secondTransposeCode_iff
import Theorems.hex_9f.hex_cd.Thm_QEC_Coding_PauliSymplectic_jointStabilizerConditionalDensity_toOperator
import Theorems.hex_f0.hex_b1.Thm_QEC_Coding_PauliSymplectic_jointStabilizerInstrument_kraus
import Theorems.hex_78.hex_f2.Thm_QEC_Coding_PauliSymplectic_jointStabilizerInstrument_observe
import Theorems.hex_16.hex_89.Thm_QEC_Coding_PauliSymplectic_stabilizerConditionalDensity_toOperator
import Theorems.hex_9a.hex_91.Thm_QEC_Coding_PauliSymplectic_stabilizerInstrument_kraus
import Theorems.hex_49.hex_58.Thm_QEC_Coding_PauliSymplectic_stabilizerInstrument_observe
import Theorems.hex_fe.hex_e4.Thm_QEC_Coding_PauliSymplectic_toHermitianQubitOperator_apply
import Theorems.hex_02.hex_ff.Thm_QEC_Coding_PauliSymplectic_toHermitianQubitOperator_binaryOne
import Theorems.hex_7e.hex_c7.Thm_QEC_Coding_Why24BooleanANF_evaluate_generator
import Theorems.hex_c2.hex_38.Thm_QEC_Coding_Why24BooleanANF_generator_mul_self
import Theorems.hex_cf.hex_59.Thm_QEC_Coding_why24QuditZ_apply
import Theorems.hex_b1.hex_35.Thm_QEC_Coding_why24U_apply
import Theorems.hex_1e.hex_ef.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_TerminalBranch_bind_history
import Theorems.hex_a4.hex_82.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_TerminalBranch_bind_ledger
import Theorems.hex_24.hex_38.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_TerminalBranch_bind_weight
import Theorems.hex_ab.hex_34.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_TerminalBranch_postprocess_history
import Theorems.hex_33.hex_d2.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_TerminalBranch_postprocess_ledger
import Theorems.hex_d5.hex_0d.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_TerminalBranch_postprocess_weight
import Theorems.hex_9f.hex_70.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_eval_coin
import Theorems.hex_9d.hex_dd.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_eval_coin_totalWeight
import Theorems.hex_04.hex_9a.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_eval_deterministic
import Theorems.hex_6e.hex_a7.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_eval_deterministic_totalWeight
import Theorems.hex_59.hex_45.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_eval_measure
import Theorems.hex_d3.hex_76.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_eval_terminal
import Theorems.hex_f9.hex_e0.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_eval_terminal_totalWeight
import Theorems.hex_e4.hex_c9.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_totalWeight_map_prependCoin
import Theorems.hex_d1.hex_45.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_totalWeight_map_prependDeterministic
import Theorems.hex_2d.hex_02.Thm_QEC_Distillation_AdaptiveIdealClifford_AdaptiveProgram_totalWeight_map_prependSyndrome
import Theorems.hex_66.hex_d1.Thm_QEC_Distillation_AdaptiveIdealClifford_DeterministicStep_ledger_resource
import Theorems.hex_89.hex_df.Thm_QEC_Distillation_AdaptiveIdealClifford_DeterministicStep_run_clifford
import Theorems.hex_1c.hex_c0.Thm_QEC_Distillation_AdaptiveIdealClifford_DeterministicStep_run_discard
import Theorems.hex_69.hex_d0.Thm_QEC_Distillation_AdaptiveIdealClifford_DeterministicStep_run_resource
import Theorems.hex_37.hex_88.Thm_QEC_Distillation_AdaptiveIdealClifford_DeterministicStep_run_zeroPreparation
import Theorems.hex_98.hex_b2.Thm_QEC_Distillation_AdaptiveIdealClifford_JointMeasurement_branch_operator
import Theorems.hex_d5.hex_f6.Thm_QEC_Distillation_AdaptiveIdealClifford_JointMeasurement_branch_weight
import Theorems.hex_a7.hex_45.Thm_QEC_Distillation_AdaptiveIdealClifford_JointMeasurement_conditionalDensity_toOperator
import Theorems.hex_fa.hex_ad.Thm_QEC_Distillation_AdaptiveIdealClifford_ZeroPreparationAdapter_run_toOperator
import Theorems.hex_f8.hex_bf.Thm_QEC_Distillation_DependentBatch_transposeRouting_apply
import Theorems.hex_a4.hex_96.Thm_QEC_Distillation_DependentBatch_transposeRouting_childInputSlot
import Theorems.hex_3d.hex_25.Thm_QEC_Distillation_DistillationRun_postprocess_conditionalOutput
import Theorems.hex_7a.hex_ed.Thm_QEC_Distillation_DistillationRun_postprocess_successProbability
import Theorems.hex_7a.hex_6d.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_one
import Theorems.hex_0d.hex_ec.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_apply
import Theorems.hex_11.hex_36.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_symm_apply
import Theorems.hex_c6.hex_d9.Thm_QEC_Distillation_OneQubitMagic_phaseShiftTransport_apply
import Theorems.hex_bd.hex_69.Thm_QEC_Distillation_OneQubitMagic_phase_conj_one
import Theorems.hex_08.hex_f9.Thm_QEC_Distillation_Triorthogonal_BH12Concatenation_bh12PathSchedule_cofinalActualOutputError
import Theorems.hex_3b.hex_4e.Thm_QEC_Distillation_Triorthogonal_BH12Concatenation_bh12PathSchedule_physicalPolylogarithmicExpectedYieldOverhead
import Theorems.hex_f4.hex_d3.Thm_QEC_Distillation_Triorthogonal_BH12EvenFamily_coe_extensionCoefficientLinearEquiv_apply
import Theorems.hex_be.hex_27.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_bitstringWordEquiv_reducedLogicalBits
import Theorems.hex_6c.hex_01.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_correctedAllSiteT_apply
import Theorems.hex_f0.hex_06.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encodedCode_code
import Theorems.hex_d0.hex_ec.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encodedCode_encoding
import Theorems.hex_76.hex_69.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_logicalComputationalState_apply
import Theorems.hex_ab.hex_d6.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_logicalMagicState_apply
import Theorems.hex_9d.hex_6f.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_logicalPlusState_apply
import Theorems.hex_87.hex_f4.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_oddWordLinearEquivLogicalQuotient_apply
import Theorems.hex_31.hex_c2.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_physicalCliffordCorrection_apply
import Theorems.hex_c2.hex_a8.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_rowCoefficientMap_reducedCombination
import Theorems.hex_c5.hex_f6.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_wordListXor_reducedWordList
import Theorems.hex_75.hex_33.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_wordTriplePairing_zero_left
import Theorems.hex_e7.hex_a3.Thm_QEC_Distillation_Triorthogonal_CliffordCorrectionAtom_realized_apply
import Theorems.hex_44.hex_7c.Thm_QEC_Distillation_Triorthogonal_atomAngleSum_append
import Theorems.hex_10.hex_9b.Thm_QEC_Distillation_Triorthogonal_cliffordCorrection_apply
import Theorems.hex_70.hex_52.Thm_QEC_Distillation_TwoQubit_xorTransport_apply_basis
import Theorems.hex_53.hex_b8.Thm_QEC_Distillation_TwoQubit_xorTransport_involutive
import Theorems.hex_d9.hex_ee.Thm_QEC_Distillation_TwoQubit_xorTransport_symm_apply
import Theorems.hex_19.hex_b2.Thm_QEC_Distillation_TwoQubit_xorTransport_tensor_basis
import Theorems.hex_e1.hex_b4.Thm_QEC_Distillation_TwoQubit_zzEvenBranchDensity_toOperator
import Theorems.hex_94.hex_b9.Thm_QEC_Distillation_TwoQubit_zzEvenProjector_apply_basis
import Theorems.hex_66.hex_92.Thm_QEC_Distillation_TwoQubit_zzEvenProjector_branchState
import Theorems.hex_22.hex_8e.Thm_QEC_Distillation_TwoQubit_zzOddBranchDensity_toOperator
import Theorems.hex_75.hex_4e.Thm_QEC_Distillation_TwoQubit_zzOddProjector_apply_basis
import Theorems.hex_da.hex_a9.Thm_QEC_Distillation_TwoQubit_zzOddProjector_branchState
import Theorems.hex_9e.hex_3a.Thm_QEC_Distillation_TwoQubit_zzOperator_apply
import Theorems.hex_96.hex_62.Thm_QEC_Distillation_TwoQubit_zzOperator_apply_basis
import Theorems.hex_5f.hex_a3.Thm_QEC_Distillation_Why24AGFamily_f1024Why24OddLength_bounds
import Theorems.hex_17.hex_5b.Thm_QEC_Distillation_Why24ConstantOverhead_why24CCZCatalyticTBatch_run
import Theorems.hex_03.hex_fa.Thm_QEC_Distillation_Why24ConstantOverhead_why24FourTToCCZBatch_run
import Theorems.hex_fe.hex_af.Thm_QEC_Distillation_Why24OneRoundProtocol_why24_one_round_physical_protocol
import Theorems.hex_35.hex_69.Thm_QEC_Distillation_assembleTagged_extractBlock
import Theorems.hex_23.hex_33.Thm_QEC_Distillation_extractBlock_assembleTagged
import Theorems.hex_03.hex_5f.Thm_QEC_Distillation_mem_coordinateSupport
import Theorems.hex_cf.hex_a1.Thm_QEC_Distillation_taggedCczLinearEquiv_apply
import Theorems.hex_67.hex_d8.Thm_QEC_Distillation_taggedCczLinearEquiv_symm_apply
import Theorems.hex_19.hex_81.Thm_QEC_Distillation_taggedCczTransport_apply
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
import Theorems.hex_fc.hex_90.Thm_QEC_Semantics_DensityOperator_convexCombination_toOperator
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_fd.hex_ef.Thm_QEC_Semantics_FiniteInstrument_binaryDistillationRun_successProbability
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
import Theorems.hex_32.hex_2f.Thm_QEC_Semantics_FiniteInstrument_fixedDensityReplacementSwap_apply_tmul
import Theorems.hex_4b.hex_6e.Thm_QEC_Semantics_FiniteInstrument_leftMarginal_tensorDensity
import Theorems.hex_0d.hex_a6.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerAcceptedIndices
import Theorems.hex_14.hex_c8.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerObservedAcceptedIndices
import Theorems.hex_b0.hex_2e.Thm_QEC_Semantics_FiniteInstrument_partialTraceRightRaw_mapDensity_tensorDensity
import Theorems.hex_96.hex_99.Thm_QEC_Semantics_FiniteInstrument_rawBranchOperator_apply
import Theorems.hex_72.hex_3e.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_succ_apply
import Theorems.hex_af.hex_96.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_zero_apply
import Theorems.hex_55.hex_52.Thm_QEC_Semantics_FiniteInstrument_tensorPowerInputMarginal_productInput
import Theorems.hex_1a.hex_d4.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitBitstringEquiv_apply
import Theorems.hex_e6.hex_69.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitBitstringEquiv_symm_at
import Theorems.hex_16.hex_91.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitRegisterTransport_apply_basis
import Theorems.hex_f7.hex_9d.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitRegisterTransport_symm_apply_basis
import Theorems.hex_16.hex_6a.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedComplementBitstring_equiv_symm
import Theorems.hex_ef.hex_57.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedHistoryBitstringEquiv_apply_fst
import Theorems.hex_59.hex_c9.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedHistoryBitstringEquiv_apply_snd
import Theorems.hex_2d.hex_53.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedOutputBitstring_equiv_symm
import Theorems.hex_7f.hex_d5.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedPartialTraceChannel_apply
import Theorems.hex_ba.hex_68.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedRegisterReindex_apply_basis
import Theorems.hex_74.hex_6e.Thm_QEC_Semantics_FiniteMatrixEntropy_log2Matrix_apply
import Theorems.hex_90.hex_7a.Thm_QEC_Semantics_FiniteMatrixEntropy_logMatrix_apply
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
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
attribute [local simp] Ideal.Factors.quotientResidueEquiv_mk
attribute [local simp] QEC.Coding.AlgebraicGeometry.Differential.coe_rationalAdicPolynomialDifferential
attribute [local simp] QEC.Coding.AlgebraicGeometry.DirectFactorResidueTransport.directFactorResidueEquiv_algebraMap
attribute [local simp] QEC.Coding.AlgebraicGeometry.DirectFactorSmithTraceResidue.directBaseResidueRationalAdicEquiv_quotientResidueEquiv
attribute [local simp] QEC.Coding.AlgebraicGeometry.Divisor.degree_zero
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_constantsToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_rationalAdicPolynomialToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleSmulIntoDifferentialSpace_coe
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.polarDivisor_zero
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalAdicIdealResidueEquiv_mk
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalAdicResidueEquiv_mk
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalPlaceEquiv_apply_none
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalPlaceEquiv_apply_some
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackageEquiv_order
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackageEquiv_valuation
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackage_valuation
attribute [local simp] QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor.infinityFibreEquivDirectFactors_apply_asIdeal
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_symm_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.agEvaluationLinearMap_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.agWordStar_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.entrywiseMatrixDerivation_add
attribute [local simp] QEC.Coding.AlgebraicGeometry.entrywiseMatrixDerivation_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.entrywiseMatrixDerivation_one
attribute [local simp] QEC.Coding.AlgebraicGeometry.entrywisePolynomialDerivative_apply
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.HypergraphProduct.binaryCSSCode_xCode
attribute [local simp] QEC.Coding.HypergraphProduct.binaryCSSCode_zCode
attribute [local simp] QEC.Coding.HypergraphProduct.chainComplex_boundary1
attribute [local simp] QEC.Coding.HypergraphProduct.chainComplex_boundary2
attribute [local simp] QEC.Coding.HypergraphProduct.mem_firstCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_firstTransposeCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_secondCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_secondTransposeCode_iff
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerConditionalDensity_toOperator
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerInstrument_kraus
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerInstrument_observe
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerConditionalDensity_toOperator
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerInstrument_kraus
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerInstrument_observe
attribute [local simp] QEC.Coding.PauliSymplectic.toHermitianQubitOperator_apply
attribute [local simp] QEC.Coding.PauliSymplectic.toHermitianQubitOperator_binaryOne
attribute [local simp] QEC.Coding.Why24BooleanANF.evaluate_generator
attribute [local simp] QEC.Coding.Why24BooleanANF.generator_mul_self
attribute [local simp] QEC.Coding.why24QuditZ_apply
attribute [local simp] QEC.Coding.why24U_apply
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.TerminalBranch.bind_history
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.TerminalBranch.bind_ledger
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.TerminalBranch.bind_weight
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.TerminalBranch.postprocess_history
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.TerminalBranch.postprocess_ledger
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.TerminalBranch.postprocess_weight
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.eval_coin
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.eval_coin_totalWeight
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.eval_deterministic
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.eval_deterministic_totalWeight
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.eval_measure
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.eval_terminal
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.eval_terminal_totalWeight
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.totalWeight_map_prependCoin
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.totalWeight_map_prependDeterministic
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.AdaptiveProgram.totalWeight_map_prependSyndrome
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.DeterministicStep.ledger_resource
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.DeterministicStep.run_clifford
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.DeterministicStep.run_discard
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.DeterministicStep.run_resource
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.DeterministicStep.run_zeroPreparation
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.JointMeasurement.branch_operator
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.JointMeasurement.branch_weight
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.JointMeasurement.conditionalDensity_toOperator
attribute [local simp] QEC.Distillation.AdaptiveIdealClifford.ZeroPreparationAdapter.run_toOperator
attribute [local simp] QEC.Distillation.DependentBatch.transposeRouting_apply
attribute [local simp] QEC.Distillation.DependentBatch.transposeRouting_childInputSlot
attribute [local simp] QEC.Distillation.DistillationRun.postprocess_conditionalOutput
attribute [local simp] QEC.Distillation.DistillationRun.postprocess_successProbability
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamard_conj_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_symm_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftTransport_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phase_conj_one
attribute [local simp] QEC.Distillation.Triorthogonal.BH12EvenFamily.coe_extensionCoefficientLinearEquiv_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.bitstringWordEquiv_reducedLogicalBits
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.correctedAllSiteT_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.encodedCode_code
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.encodedCode_encoding
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.logicalComputationalState_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.logicalMagicState_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.logicalPlusState_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.oddWordLinearEquivLogicalQuotient_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.physicalCliffordCorrection_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.rowCoefficientMap_reducedCombination
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.wordListXor_reducedWordList
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.wordTriplePairing_zero_left
attribute [local simp] QEC.Distillation.Triorthogonal.CliffordCorrectionAtom.realized_apply
attribute [local simp] QEC.Distillation.Triorthogonal.atomAngleSum_append
attribute [local simp] QEC.Distillation.Triorthogonal.cliffordCorrection_apply
attribute [local simp] QEC.Distillation.TwoQubit.xorTransport_apply_basis
attribute [local simp] QEC.Distillation.TwoQubit.xorTransport_involutive
attribute [local simp] QEC.Distillation.TwoQubit.xorTransport_symm_apply
attribute [local simp] QEC.Distillation.TwoQubit.xorTransport_tensor_basis
attribute [local simp] QEC.Distillation.TwoQubit.zzEvenBranchDensity_toOperator
attribute [local simp] QEC.Distillation.TwoQubit.zzEvenProjector_apply_basis
attribute [local simp] QEC.Distillation.TwoQubit.zzEvenProjector_branchState
attribute [local simp] QEC.Distillation.TwoQubit.zzOddBranchDensity_toOperator
attribute [local simp] QEC.Distillation.TwoQubit.zzOddProjector_apply_basis
attribute [local simp] QEC.Distillation.TwoQubit.zzOddProjector_branchState
attribute [local simp] QEC.Distillation.TwoQubit.zzOperator_apply
attribute [local simp] QEC.Distillation.TwoQubit.zzOperator_apply_basis
attribute [local simp] QEC.Distillation.assembleTagged_extractBlock
attribute [local simp] QEC.Distillation.extractBlock_assembleTagged
attribute [local simp] QEC.Distillation.mem_coordinateSupport
attribute [local simp] QEC.Distillation.taggedCczLinearEquiv_apply
attribute [local simp] QEC.Distillation.taggedCczLinearEquiv_symm_apply
attribute [local simp] QEC.Distillation.taggedCczTransport_apply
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
attribute [local simp] QEC.Semantics.DensityOperator.convexCombination_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.binaryDistillationRun_successProbability
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.fixedDensityReplacementSwap_apply_tmul
attribute [local simp] QEC.Semantics.FiniteInstrument.leftMarginal_tensorDensity
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerObservedAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.partialTraceRightRaw_mapDensity_tensorDensity
attribute [local simp] QEC.Semantics.FiniteInstrument.rawBranchOperator_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_succ_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_zero_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerInputMarginal_productInput
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitBitstringEquiv_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitBitstringEquiv_symm_at
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitRegisterTransport_apply_basis
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitRegisterTransport_symm_apply_basis
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedComplementBitstring_equiv_symm
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedHistoryBitstringEquiv_apply_fst
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedHistoryBitstringEquiv_apply_snd
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedOutputBitstring_equiv_symm
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedPartialTraceChannel_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedRegisterReindex_apply_basis
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.log2Matrix_apply
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.logMatrix_apply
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
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.traceNorm_neg


section
noncomputable section
namespace QEC.Distillation.Why24ConstantOverhead
open Filter Topology
open Semantics
open Why24AGFamily Why24OneRoundProtocol
open QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
open Triorthogonal.BH12Concatenation
open Triorthogonal.BH12EvenFamily
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12Protocol
private theorem why24OddGenus_subtrahend_le (index : Nat) :
    34 * 32 ^ (index + 1) <= 33 * 32 ^ (2 * index + 2) := by
  let q := 32 ^ (index + 1)
  have hpower : 32 <= q := by
    dsimp only [q]
    have h := pow_le_pow_right₀ (by norm_num : (1 : Nat) <= 32)
      (by omega : 1 <= index + 1)
    norm_num at h ⊢
    exact h
  have hbig : 32 ^ (2 * index + 2) = q * q := by
    dsimp only [q]
    rw [show 2 * index + 2 = (index + 1) + (index + 1) by omega, pow_add]
  change 34 * q <= 33 * 32 ^ (2 * index + 2)
  rw [hbig]
  have hmul : q * 32 <= q * q := Nat.mul_le_mul_left q hpower
  nlinarith
private theorem why24OddGenus_cast (index : Nat) :
    (oddGenus index : Int) =
      33 * (32 : Int) ^ (2 * index + 2) -
        34 * (32 : Int) ^ (index + 1) + 1 := by
  rw [oddGenus, Nat.cast_add,
    Nat.cast_sub (why24OddGenus_subtrahend_le index)]
  norm_num
private theorem why24OddGenus_lower_bound (index : Nat) :
    32705 <= oddGenus index := by
  let q : Int := (32 : Int) ^ (index + 1)
  have hqNat : 32 <= 32 ^ (index + 1) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : Nat) <= 32)
      (by omega : 1 <= index + 1)
    norm_num at h ⊢
    exact h
  have hq : (32 : Int) <= q := by
    dsimp only [q]
    exact_mod_cast hqNat
  have hpower : (32 : Int) ^ (2 * index + 2) = q * q := by
    dsimp only [q]
    rw [show 2 * index + 2 = (index + 1) + (index + 1) by omega, pow_add]
  have hcast := why24OddGenus_cast index
  have hbound : (32705 : Int) <= (oddGenus index : Int) := by
    rw [hcast, hpower]
    nlinarith
  exact_mod_cast hbound
private theorem why24OddLength_le_twoForty_mul_radius (index : Nat) :
    f1024Why24OddLength index <= 240 * f1024Why24OddDecodingRadius index := by
  have hlarge := why24OddGenus_lower_bound index
  have hupper := (f1024Why24OddLength_bounds index).2
  simp only [f1024Why24OddDecodingRadius, selectedDecodingRadius,
    selectedPhysicalLengthUpperBound] at hupper ⊢
  omega
private theorem why24FiniteBinomialBound_le_geometric (index : Nat)
    (preparation : Why24LocalStochasticPreparation
      (Fin (why24OneRoundInputCount index))
      (why24IdealCCZRegisterDensity (why24OneRoundInputCount index)))
    (hthreshold : preparation.rate < why24ThresholdRate) :
    (Nat.choose (f1024Why24OddLength index)
        (f1024Why24OddDecodingRadius index + 1) : Real) *
        (70 * preparation.rate) ^
          (f1024Why24OddDecodingRadius index + 1) <=
      why24GeometricErrorEnvelope index := by
  let n := f1024Why24OddLength index
  let t := f1024Why24OddDecodingRadius index
  have hn : n <= 240 * (t + 1) := by
    dsimp only [n, t]
    have h := why24OddLength_le_twoForty_mul_radius index
    omega
  have hchoose : (Nat.choose n (t + 1) : Real) <= (2 : Real) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n (t + 1)
  have htwoPow : (2 : Real) ^ n <= (2 : Real) ^ (240 * (t + 1)) :=
    pow_le_pow_right₀ (by norm_num) hn
  have hrateNonneg : 0 <= 70 * preparation.rate :=
    mul_nonneg (by norm_num) preparation.rate_nonneg
  have hbaseNonneg : 0 <= (2 : Real) ^ 240 * (70 * preparation.rate) :=
    mul_nonneg (pow_nonneg (by norm_num) _) hrateNonneg
  have hbaseLt : (2 : Real) ^ 240 * (70 * preparation.rate) < 1 / 2 := by
    calc
      (2 : Real) ^ 240 * (70 * preparation.rate) =
          ((2 : Real) ^ 240 * 70) * preparation.rate := by ring
      _ < ((2 : Real) ^ 240 * 70) * why24ThresholdRate :=
        mul_lt_mul_of_pos_left hthreshold (by positivity)
      _ = 1 / 2 := by norm_num [why24ThresholdRate]
  change (Nat.choose n (t + 1) : Real) * (70 * preparation.rate) ^ (t + 1) <= _
  calc
    (Nat.choose n (t + 1) : Real) * (70 * preparation.rate) ^ (t + 1) <=
        (2 : Real) ^ n * (70 * preparation.rate) ^ (t + 1) :=
      mul_le_mul_of_nonneg_right hchoose (pow_nonneg hrateNonneg _)
    _ <= (2 : Real) ^ (240 * (t + 1)) *
        (70 * preparation.rate) ^ (t + 1) :=
      mul_le_mul_of_nonneg_right htwoPow (pow_nonneg hrateNonneg _)
    _ = ((2 : Real) ^ 240 * (70 * preparation.rate)) ^ (t + 1) := by
      rw [pow_mul, mul_pow, mul_pow]
      ring
    _ <= (1 / 2 : Real) ^ (t + 1) :=
      pow_le_pow_left₀ hbaseNonneg hbaseLt.le _
    _ = why24GeometricErrorEnvelope index := rfl
private theorem why24CatalystSeedParameter_pos :
    0 < why24CatalystSeedParameter.rate := by
  norm_num [why24CatalystSeedParameter]
private theorem why24CatalystSeedPhysicalOverhead :
    DependentBatch.physicalPolylogarithmicExpectedYieldOverhead
      (bh12PathScheduleInputSlots 1) (bh12PathScheduleOutputSlots 1)
      (bh12PathScheduleTargetError 1 why24CatalystSeedParameter)
      (fun schedule =>
        (bh12PathParameter 1 why24CatalystSeedParameter
          schedule.depth schedule.path).rate)
      (bh12PathScheduleTypedYieldFactor 1 why24CatalystSeedParameter
        why24CatalystSeedParameter_small why24CatalystSeedParameter_le_half
        why24CatalystSeedParameter_strong)
      (bh12BlockExponent 1)
      (bh12QuadraticEnvelopeCostCoefficient 1 why24CatalystSeedParameter) :=
  bh12PathSchedule_physicalPolylogarithmicExpectedYieldOverhead 1
    why24CatalystSeedParameter why24CatalystSeedParameter_small
    why24CatalystSeedParameter_le_half why24CatalystSeedParameter_strong
    why24CatalystSeedParameter_pos (by norm_num)
private theorem why24CatalystSeed_cofinalActualOutputError
    (epsilon : Real) (hepsilon : 0 < epsilon) :
    exists depth : Nat, forall path : depthOutputPath 1 depth,
      0 < rawSuccessMass 1
          (bh12PathParameter 1 why24CatalystSeedParameter depth path) ∧
        0 < (bh12PathRun 1 why24CatalystSeedParameter depth path).successProbability ∧
          (forall port : OddRow 1,
            bh12PathSelectedPortTransportedDensity 1 why24CatalystSeedParameter
                depth path port =
              OneQubit.diagonalAResource
                (bh12TotalNextParameter 1
                  (bh12PathParameter 1 why24CatalystSeedParameter depth path)
                  port)) ∧
            (bh12PathParameter 1 why24CatalystSeedParameter depth path).rate <=
              epsilon :=
  bh12PathSchedule_cofinalActualOutputError 1 why24CatalystSeedParameter
    why24CatalystSeedParameter_small why24CatalystSeedParameter_le_half
    why24CatalystSeedParameter_strong epsilon hepsilon
end QEC.Distillation.Why24ConstantOverhead
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Why24ConstantOverhead
open Filter Topology
open Semantics
open Why24AGFamily Why24OneRoundProtocol
open QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
open Triorthogonal.BH12Concatenation
open Triorthogonal.BH12EvenFamily
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12Protocol
namespace QEC.Distillation.Why24ConstantOverhead
theorem _root_.solution :
    exists threshold Omega : Real,
      0 < threshold ∧
      0 < Omega ∧
      (forall epsilon : Real, 0 < epsilon ->
        forall physicalRate : Real, 0 <= physicalRate ->
          physicalRate < threshold ->
            exists firstIndex : Nat,
              forall index : Nat, firstIndex <= index ->
                forall preparation : Why24LocalStochasticPreparation
                    (Fin (why24OneRoundInputCount index))
                    (why24IdealCCZRegisterDensity
                      (why24OneRoundInputCount index)),
                  preparation.rate <= physicalRate ->
                    let protocol :=
                      why24OneRoundMagicStateDistillationProtocol index preparation
                    protocol.run = why24OneRoundRun index preparation ∧
                      protocol.inputErrorModel = InputErrorModel.localStochastic
                        (why24LocalStochasticInputErrorModel preparation) ∧
                      protocol.behavior = .activeCorrection (QuantumChannel.id _) ∧
                      protocol.run.resourceCount = 70 * f1024Why24OddLength index ∧
                      why24OneRoundOutputCount index =
                        f1024Why24OddDimension index ∧
                      protocol.run.successProbability = 1 ∧
                      protocol.successfulOutputError <=
                        why24GeometricErrorEnvelope index ∧
                      protocol.successfulOutputError <= epsilon ∧
                      (why24OneRoundInputCount index : Real) /
                        why24OneRoundOutputCount index <= Omega) ∧
      (forall index batch : Nat, 0 < batch ->
        ((4 * batch * why24OneRoundInputCount index : Nat) : Real) /
            (2 * batch * why24OneRoundOutputCount index) <= 3360) ∧
      (forall batch : Nat,
        why24RunConversionProgram (why24FourTToCCZBatch batch)
            { tCount := 4 * batch
              cczCount := 0 } =
            some
              { tCount := 0
                cczCount := batch } ∧
          why24RunConversionProgram (why24CCZCatalyticTBatch batch)
            { tCount := 1
              cczCount := batch } =
            some
              { tCount := 2 * batch + 1
                cczCount := 0 }) ∧
      0 < why24CatalystSeedCost ∧
      (exists seedParameter : ErrorParameter,
        seedParameter.rate = 1 / 200 ∧
        exists hsmall :
            (bh12InputCount 1 : Real) * seedParameter.rate <= 1 / 4,
          exists hhalf : seedParameter.rate <= 1 / 2,
            exists hstrong :
                quadraticCoefficient 1 * seedParameter.rate <= 1 / 2,
              exists schedule : BH12PathScheduleIndex 1,
                why24CatalystSeedCost =
                    bh12PathScheduleTypedSuccessfulOutputCost 1 seedParameter
                      hsmall hhalf hstrong schedule ∧
                  DependentBatch.physicalPolylogarithmicExpectedYieldOverhead
                    (bh12PathScheduleInputSlots 1) (bh12PathScheduleOutputSlots 1)
                    (bh12PathScheduleTargetError 1 seedParameter)
                    (fun schedule =>
                      (bh12PathParameter 1 seedParameter
                        schedule.depth schedule.path).rate)
                    (bh12PathScheduleTypedYieldFactor 1 seedParameter
                      hsmall hhalf hstrong)
                    (bh12BlockExponent 1)
                    (bh12QuadraticEnvelopeCostCoefficient 1 seedParameter) ∧
                  (forall seedEpsilon : Real, 0 < seedEpsilon ->
                    exists depth : Nat, forall path : depthOutputPath 1 depth,
                      0 < rawSuccessMass 1
                          (bh12PathParameter 1 seedParameter depth path) ∧
                        0 < (bh12PathRun 1 seedParameter depth path).successProbability ∧
                          (forall port : OddRow 1,
                            bh12PathSelectedPortTransportedDensity 1 seedParameter
                                depth path port =
                              OneQubit.diagonalAResource
                                (bh12TotalNextParameter 1
                                  (bh12PathParameter 1 seedParameter depth path)
                                  port)) ∧
                            (bh12PathParameter 1 seedParameter depth path).rate <=
                              seedEpsilon)) ∧
      Tendsto why24CatalystSeedCostPerFreshOutput atTop (nhds 0) := by
  refine ⟨why24ThresholdRate, why24OverheadConstant,
    by norm_num [why24ThresholdRate], by norm_num [why24OverheadConstant],
    ?_, ?_, ?_, why24CatalystSeedCost_pos, ?_,
    why24CatalystSeedCost_perFreshOutput_tendsto_zero⟩
  · intro epsilon hepsilon physicalRate hphysicalRateNonneg hphysicalRateLt
    obtain ⟨firstIndex, hfirstIndex⟩ :=
      (Metric.tendsto_atTop.1 why24GeometricErrorEnvelope_tendsto_zero)
        epsilon hepsilon
    refine ⟨firstIndex, ?_⟩
    intro index hindex preparation hpreparation
    obtain ⟨hrun, hinputModel, hbehavior, hresourceCount, houtputCount,
      hsuccess, hfiniteError⟩ :=
      why24_one_round_physical_protocol index preparation
    have hpreparationThreshold : preparation.rate < why24ThresholdRate :=
      lt_of_le_of_lt hpreparation hphysicalRateLt
    have hgeometric := why24FiniteBinomialBound_le_geometric index preparation
      hpreparationThreshold
    have hsuccessfulGeometric := hfiniteError.trans hgeometric
    have hgeometricNonneg : 0 <= why24GeometricErrorEnvelope index := by
      unfold why24GeometricErrorEnvelope
      positivity
    have hgeometricLt : why24GeometricErrorEnvelope index < epsilon := by
      have hdist := hfirstIndex index hindex
      simpa only [Real.dist_eq, sub_zero,
        abs_of_nonneg hgeometricNonneg] using hdist
    dsimp only
    exact ⟨hrun, hinputModel, hbehavior, hresourceCount, houtputCount,
      hsuccess, hsuccessfulGeometric, hsuccessfulGeometric.trans hgeometricLt.le,
      why24InputOutputRatio_le_overhead index⟩
  · intro index batch hbatch
    exact why24ConvertedTInputOutputRatio_le_overhead index batch hbatch
  · intro batch
    exact ⟨why24FourTToCCZBatch_run batch, why24CCZCatalyticTBatch_run batch⟩
  · refine ⟨why24CatalystSeedParameter, rfl,
      why24CatalystSeedParameter_small, why24CatalystSeedParameter_le_half,
      why24CatalystSeedParameter_strong, why24CatalystSeedScheduleIndex, rfl,
      why24CatalystSeedPhysicalOverhead, ?_⟩
    intro seedEpsilon hseedEpsilon
    exact why24CatalystSeed_cofinalActualOutputError seedEpsilon hseedEpsilon
end QEC.Distillation.Why24ConstantOverhead
