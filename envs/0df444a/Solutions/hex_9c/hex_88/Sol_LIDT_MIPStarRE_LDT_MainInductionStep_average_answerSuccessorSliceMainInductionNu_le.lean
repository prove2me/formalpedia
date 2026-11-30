-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.MainInductionStep.average_answerSuccessorSliceMainInductionNu_le
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T14:30:53.542921+00:00
-- url     : https://prove2.me/submissions/186d8983-c85b-439d-98f3-4a39aff8e7c6

-- Generated proof for MIPStarRE.LDT.MainInductionStep.average_answerSuccessorSliceMainInductionNu_le.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_5c.hex_d2.Def_LIDT_MIPStarRE_LDT_Basic_DistributionPMF
import Definitions.hex_6a.hex_59.Def_LIDT_MIPStarRE_LDT_Basic_DistributionUniformSums
import Definitions.hex_aa.hex_44.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomialEmbedding
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_1c.hex_cc.Def_LIDT_MIPStarRE_LDT_Basic_MeasurementLift
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_eb.hex_96.Def_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_0a.hex_11.Def_LIDT_MIPStarRE_LDT_Basic_PMFAverages
import Definitions.hex_9b.hex_cc.Def_LIDT_MIPStarRE_LDT_Basic_PMFUniformAverages
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_c2.hex_e3.Def_LIDT_MIPStarRE_LDT_Basic_SqrtBounds
import Definitions.hex_ea.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_ed.hex_07.Def_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_d1.hex_86.Def_LIDT_MIPStarRE_LDT_Basic_TensorPlacement
import Definitions.hex_fb.hex_39.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Approximation
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_ef.hex_38.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_SharedHelpers_SharedLine
import Definitions.hex_69.hex_59.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Core
import Definitions.hex_49.hex_44.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Normalization
import Definitions.hex_c3.hex_27.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Stability
import Definitions.hex_11.hex_e4.Def_LIDT_MIPStarRE_LDT_Commutativity_EvaluatedSliceBounds_PhaseOneThree
import Definitions.hex_bf.hex_96.Def_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_First
import Definitions.hex_ae.hex_40.Def_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_RawSecond
import Definitions.hex_5e.hex_c2.Def_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_HEvalTransport
import Definitions.hex_d3.hex_ea.Def_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_ScalarMarginalization
import Definitions.hex_0a.hex_2c.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Core
import Definitions.hex_57.hex_f3.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Products
import Definitions.hex_03.hex_26.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_Core
import Definitions.hex_e5.hex_6c.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_PaperChainPhaseFive
import Definitions.hex_f4.hex_17.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_MainChain
import Definitions.hex_24.hex_76.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_PhaseTwo
import Definitions.hex_46.hex_e3.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Averages
import Definitions.hex_49.hex_9f.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Core
import Definitions.hex_ca.hex_a2.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Y
import Definitions.hex_c4.hex_92.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Normalization
import Definitions.hex_d8.hex_a0.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_Pullback
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_03.hex_6e.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Fourier
import Definitions.hex_11.hex_d5.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_MatrixRealization_Core
import Definitions.hex_a1.hex_41.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_MatrixRealization_TraceForms
import Definitions.hex_6f.hex_16.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Foundations
import Definitions.hex_a6.hex_fa.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Matrix
import Definitions.hex_41.hex_8d.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Results
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_0d.hex_e9.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Families
import Definitions.hex_e7.hex_51.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Operators
import Definitions.hex_4f.hex_23.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_AlgebraicIdentity
import Definitions.hex_bc.hex_2f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_Averaging
import Definitions.hex_8a.hex_6c.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_CollisionExpansion
import Definitions.hex_25.hex_96.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_MainTheorems
import Definitions.hex_ce.hex_a0.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_PolynomialSumBounds
import Definitions.hex_7f.hex_f7.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_SelfConsistencyTransportSum
import Definitions.hex_75.hex_4f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_SelfConsistencyTransport_Point
import Definitions.hex_0a.hex_91.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_SelfConsistencyTransport_PointLine
import Definitions.hex_ba.hex_c7.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_SelfConsistencyTransport_Utilities
import Definitions.hex_c2.hex_b9.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_Statements
import Definitions.hex_b9.hex_38.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_TransportChain_Core
import Definitions.hex_28.hex_62.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_TransportChain_SumForm
import Definitions.hex_17.hex_b4.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Defs
import Definitions.hex_0b.hex_b1.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Statements
import Definitions.hex_9e.hex_06.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_AvgSliceErrors_Core
import Definitions.hex_22.hex_ab.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_InductionParameterBounds_Averaging
import Definitions.hex_40.hex_ce.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_InductionParameterBounds_MainError
import Definitions.hex_71.hex_ef.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_InductionParameterBounds_Preliminaries
import Definitions.hex_b2.hex_80.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_AnswerValued
import Definitions.hex_42.hex_a4.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Axis
import Definitions.hex_5c.hex_a8.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Base
import Definitions.hex_5c.hex_c2.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Diagonal
import Definitions.hex_96.hex_2f.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_SelfImprovementAssembly_AnswerSlice
import Definitions.hex_22.hex_0e.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_SelfImprovementAssembly_Core
import Definitions.hex_77.hex_e3.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_StageDataConstructors
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_23.hex_ec.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_LocalityPreservingRepair
import Definitions.hex_bb.hex_87.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_NaimarkCore
import Definitions.hex_61.hex_b2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization
import Definitions.hex_16.hex_f5.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization_Completion
import Definitions.hex_04.hex_11.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization_ErrorBounds
import Definitions.hex_1d.hex_ec.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization_RestrictSome
import Definitions.hex_70.hex_3f.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Projectivization
import Definitions.hex_da.hex_d8.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_ProjectivizationChain_Basic
import Definitions.hex_93.hex_b9.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_LayerAlgebra
import Definitions.hex_46.hex_a2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_PositiveGram_Completion
import Definitions.hex_59.hex_aa.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_PositiveGram_Rows
import Definitions.hex_e9.hex_4d.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_PositiveGram_Sigma
import Definitions.hex_87.hex_48.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_ProjectorApprox
import Definitions.hex_91.hex_c9.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_AlmostProjective
import Definitions.hex_7a.hex_2e.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_Core
import Definitions.hex_3b.hex_c4.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_QCompleteness
import Definitions.hex_18.hex_71.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_RankReduction_LowRank
import Definitions.hex_e6.hex_91.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_RankReduction_Sigma
import Definitions.hex_2b.hex_c3.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_TruncationCombinatorics
import Definitions.hex_a4.hex_48.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_SpectralTruncation_Conversion
import Definitions.hex_fa.hex_11.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_SpectralTruncation_ProjectiveNonMeasurement
import Definitions.hex_1f.hex_95.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Statements
import Definitions.hex_42.hex_f1.Def_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_Chain_FinalMove
import Definitions.hex_4e.hex_29.Def_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_Chain_HalfSandwich
import Definitions.hex_72.hex_d9.Def_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_StageA0M1
import Definitions.hex_1a.hex_0a.Def_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_Core_BernoulliTail
import Definitions.hex_b5.hex_48.Def_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_Core_FactBundles
import Definitions.hex_07.hex_28.Def_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_MoveLemmas_Basic
import Definitions.hex_20.hex_2b.Def_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_PaperBounds
import Definitions.hex_db.hex_f2.Def_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_Scalar
import Definitions.hex_2b.hex_8a.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_BackChain
import Definitions.hex_4f.hex_fe.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Base
import Definitions.hex_31.hex_c3.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Chain
import Definitions.hex_07.hex_08.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_FlatChain
import Definitions.hex_d1.hex_8f.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Lifting
import Definitions.hex_2b.hex_16.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_Setup_Definitions
import Definitions.hex_76.hex_26.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_CSSetup
import Definitions.hex_dd.hex_60.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_Endpoint
import Definitions.hex_06.hex_c2.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_EndpointEquivs
import Definitions.hex_8f.hex_f5.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_PrefixMoved
import Definitions.hex_eb.hex_fc.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_BadLine
import Definitions.hex_d8.hex_ac.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_BadMass
import Definitions.hex_88.hex_73.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_Core
import Definitions.hex_4a.hex_b0.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_OverAllOutcomes_NonglobalDecomposition
import Definitions.hex_4d.hex_69.Def_LIDT_MIPStarRE_LDT_Pasting_Core_LdGbcon
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_d1.hex_c8.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Tuples
import Definitions.hex_34.hex_bf.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_GHatSandwich
import Definitions.hex_55.hex_91.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_PastedFamilies
import Definitions.hex_a5.hex_68.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_Switcheroo
import Definitions.hex_2c.hex_b4.Def_LIDT_MIPStarRE_LDT_Pasting_Statements
import Definitions.hex_21.hex_b8.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_ScalarTerms
import Definitions.hex_06.hex_35.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_Split
import Definitions.hex_9f.hex_99.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Centers
import Definitions.hex_fb.hex_65.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Terms
import Definitions.hex_a8.hex_86.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Completion
import Definitions.hex_63.hex_90.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_3a.hex_a8.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Local
import Definitions.hex_c1.hex_04.Def_LIDT_MIPStarRE_LDT_Preliminaries_CauchySchwarz
import Definitions.hex_42.hex_ac.Def_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_95.hex_7c.Def_LIDT_MIPStarRE_LDT_Preliminaries_Completion
import Definitions.hex_c7.hex_b2.Def_LIDT_MIPStarRE_LDT_Preliminaries_CompletionTransfer
import Definitions.hex_17.hex_74.Def_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_bd.hex_d1.Def_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_55.hex_3e.Def_LIDT_MIPStarRE_LDT_Preliminaries_PolynomialAgreement
import Definitions.hex_f5.hex_c1.Def_LIDT_MIPStarRE_LDT_Preliminaries_Polynomials
import Definitions.hex_0a.hex_8d.Def_LIDT_MIPStarRE_LDT_Preliminaries_SelfConsistency_DataProcessing
import Definitions.hex_6b.hex_95.Def_LIDT_MIPStarRE_LDT_Preliminaries_SelfConsistency_Extensions
import Definitions.hex_fc.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_b3.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_ApproxDelta
import Definitions.hex_ad.hex_e7.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_Core
import Definitions.hex_21.hex_d5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_f7.hex_27.Def_LIDT_MIPStarRE_LDT_Preliminaries_Triangles_Core
import Definitions.hex_c3.hex_97.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Defs
import Definitions.hex_01.hex_e7.Def_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Base
import Definitions.hex_61.hex_e8.Def_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical
import Definitions.hex_83.hex_b5.Def_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_CanonicalPrimal
import Definitions.hex_87.hex_02.Def_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_Saturated
import Definitions.hex_ff.hex_7c.Def_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_StrongDuality_Basic
import Definitions.hex_15.hex_00.Def_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_StrongDuality_Separation
import Definitions.hex_b6.hex_9b.Def_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_Witness
import Definitions.hex_be.hex_4a.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_AddInUFullStatement
import Definitions.hex_fa.hex_d3.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_Residual
import Definitions.hex_92.hex_cd.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_ScalarChain
import Definitions.hex_76.hex_be.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_Selection
import Definitions.hex_6c.hex_5f.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUPointConsistency
import Definitions.hex_a3.hex_74.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Algebra
import Definitions.hex_c8.hex_41.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Raw
import Definitions.hex_5b.hex_eb.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Selected
import Definitions.hex_cf.hex_21.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Factored
import Definitions.hex_5f.hex_ae.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Selected
import Definitions.hex_8b.hex_44.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Transfer
import Definitions.hex_c2.hex_14.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Variance
import Definitions.hex_2c.hex_99.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_BoundednessTransport_BoundednessGap
import Definitions.hex_fe.hex_a2.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_BoundednessTransport_Decomposition
import Definitions.hex_22.hex_a4.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_BoundednessTransport_PointConsistency
import Definitions.hex_ca.hex_e6.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_BoundednessTransport_PointConsistencyLiteral
import Definitions.hex_d0.hex_23.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_CommonHelpers
import Definitions.hex_f7.hex_75.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_Bracketed
import Definitions.hex_68.hex_85.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_FiberBounds
import Definitions.hex_a1.hex_9d.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_InputSdp
import Definitions.hex_ed.hex_8b.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_Linearized
import Definitions.hex_60.hex_9a.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperSSC_Assembly
import Definitions.hex_c0.hex_da.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperSSC_Core
import Definitions.hex_3c.hex_97.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperSSC_PostDeleteA
import Definitions.hex_8c.hex_48.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SdpMatrixBridge
import Definitions.hex_a7.hex_97.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SelfImprovementTop_Completeness
import Definitions.hex_99.hex_fc.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SelfImprovementTop_Core
import Definitions.hex_60.hex_6b.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SelfImprovementTop_FinalFields
import Definitions.hex_51.hex_22.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SelfImprovementTop_SelfCloseness
import Definitions.hex_13.hex_fa.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Statements
import Definitions.hex_b5.hex_9f.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Thresholds_Final
import Definitions.hex_2b.hex_7e.Def_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Thresholds_Helper
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_41.hex_6b.Def_LIDT_MIPStarRE_LDT_Tactic_LdtSimp
import Definitions.hex_52.hex_00.Def_LIDT_MIPStarRE_LDT_Tactic_LdtSimpAttr
import Definitions.hex_37.hex_a2.Def_LIDT_MIPStarRE_LDT_Tactic_QuantumNonneg
import Definitions.hex_cc.hex_12.Def_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_35.hex_58.Def_LIDT_MIPStarRE_LDT_Test_StrategyFailures
import Definitions.hex_5d.hex_4e.Def_LIDT_MIPStarRE_LDT_Test_StrategyPolynomialFamilies
import Definitions.hex_94.hex_1c.Def_LIDT_MIPStarRE_LDT_Test_StrategyRole_Algebra
import Definitions.hex_d0.hex_76.Def_LIDT_MIPStarRE_LDT_Test_StrategyRole_Core
import Definitions.hex_ac.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteConicDuality
import Definitions.hex_f2.hex_9f.Def_LIDT_MIPStarRE_Quantum_FiniteHilbert
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_a0.hex_ba.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_39.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_fb.hex_ce.Def_LIDT_MIPStarRE_Quantum_ProjectorONB
import Lean.Elab.Tactic
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Attr.Register
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Matrix

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.LDT.Commutativity
end LIDT.MIPStarRE.LDT.Commutativity
namespace LIDT.MIPStarRE.LDT.Commutativity.GCommStability.Scalar
end LIDT.MIPStarRE.LDT.Commutativity.GCommStability.Scalar
namespace LIDT.MIPStarRE.LDT.CommutativityPoints
end LIDT.MIPStarRE.LDT.CommutativityPoints
namespace LIDT.MIPStarRE.LDT.MainInductionStep
end LIDT.MIPStarRE.LDT.MainInductionStep
namespace LIDT.MIPStarRE.LDT.MakingMeasurementsProjective
end LIDT.MIPStarRE.LDT.MakingMeasurementsProjective
namespace LIDT.MIPStarRE.LDT.Pasting
end LIDT.MIPStarRE.LDT.Pasting
namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries

namespace LIDT

/- Source helpers from MIPStarRE/LDT/Test/StrategyFailures.lean. -/
/-!
# Symmetrized-strategy failure probabilities and test bounds

Failure-probability surrogates and basic low-individual-degree test bounds for
the split strategy interface.
-/

@[expose] public section

namespace MIPStarRE.LDT

open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

/-! ### Symmetrized strategies and tested-branch bounds -/

namespace SymStrat









end SymStrat









/-! ### Answer-valued symmetric strategies -/

/-- The answer-valued diagonal-line failure surrogate is nonnegative. -/
theorem answer_diagonalFailureProbability_nonneg
    (params : Parameters) [FieldModel params.q]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strategy : AnswerSymStrat params ι) :
    0 ≤ strategy.diagonalFailureProbability := by
  unfold AnswerSymStrat.diagonalFailureProbability
  refine mul_nonneg ?_ ?_
  · positivity
  · refine Finset.sum_nonneg ?_
    intro j _
    exact bipartiteConsError_nonneg strategy.state
      (uniformDistribution (RestrictedDiagonalSample params j))
      (AnswerSymStrat.diagonalPointAnswerFamily strategy j)
      (AnswerSymStrat.diagonalLineAnswerFamily strategy j)

/-- A good answer-valued symmetric strategy has a nonnegative axis-parallel
error parameter `ε`. -/
theorem answer_eps_nonneg_of_isGood
    (params : Parameters)
    [FieldModel params.q]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strategy : AnswerSymStrat params ι)
    {eps delta gamma : Error}
    (hgood : strategy.IsGood eps delta gamma) :
    0 ≤ eps := by
  exact le_trans
    (bipartiteConsError_nonneg strategy.state
      (uniformDistribution (AxisParallelTestSample params))
      (AnswerSymStrat.axisParallelPointAnswerFamily strategy)
      (AnswerSymStrat.axisParallelLineAnswerFamily strategy))
    hgood.axisParallelTest

/-- A good answer-valued symmetric strategy has a nonnegative self-consistency
error parameter `δ`. -/
theorem answer_delta_nonneg_of_isGood
    (params : Parameters)
    [FieldModel params.q]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strategy : AnswerSymStrat params ι)
    {eps delta gamma : Error}
    (hgood : strategy.IsGood eps delta gamma) :
    0 ≤ delta := by
  exact le_trans
    (bipartiteSSCError_nonneg strategy.state
      (uniformDistribution (Point params))
      (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement))
    hgood.selfConsistencyTest

/-- A good answer-valued symmetric strategy has a nonnegative diagonal-lines
error parameter `γ`. -/
theorem answer_gamma_nonneg_of_isGood
    (params : Parameters)
    [FieldModel params.q]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (strategy : AnswerSymStrat params ι)
    {eps delta gamma : Error}
    (hgood : strategy.IsGood eps delta gamma) :
    0 ≤ gamma := by
  exact le_trans (answer_diagonalFailureProbability_nonneg params strategy)
    hgood.diagonalLineTest



end MIPStarRE.LDT

end

/- Source helpers from MIPStarRE/LDT/MainInductionStep/Theorems/AvgSliceErrors/Core.lean. -/
/-!
# Section 6 — Averaged Slice Error Bounds: Core Estimates

This module contains the Jensen and averaging estimates for ordinary and
answer-valued restricted slice errors.
-/

@[expose] public section

namespace MIPStarRE.LDT.MainInductionStep

open MIPStarRE.LDT
open scoped MatrixOrder

universe uι uF

variable {ι : Type uι} [Fintype ι] [DecidableEq ι]











private lemma answerSuccessor_restricted_axis_nonneg
    (params : Parameters)
    [FieldModel params.q]
    {strategy : AnswerSymStrat params.next ι}
    (profile : AnswerSuccessorRestrictedFailureProfile params strategy) :
    ∀ x, 0 ≤ profile.axisParallel x := by
  intro x
  exact answer_eps_nonneg_of_isGood params
    (xRestrictedAnswerSymStratOfAnswer params strategy x)
    (profile.restrictedGood x)

private lemma answerSuccessor_restricted_self_nonneg
    (params : Parameters)
    [FieldModel params.q]
    {strategy : AnswerSymStrat params.next ι}
    (profile : AnswerSuccessorRestrictedFailureProfile params strategy) :
    ∀ x, 0 ≤ profile.selfConsistency x := by
  intro x
  exact answer_delta_nonneg_of_isGood params
    (xRestrictedAnswerSymStratOfAnswer params strategy x)
    (profile.restrictedGood x)

private lemma answerSuccessor_restricted_diag_nonneg
    (params : Parameters)
    [FieldModel params.q]
    {strategy : AnswerSymStrat params.next ι}
    (profile : AnswerSuccessorRestrictedFailureProfile params strategy) :
    ∀ x, 0 ≤ profile.diagonal x := by
  intro x
  exact answer_gamma_nonneg_of_isGood params
    (xRestrictedAnswerSymStratOfAnswer params strategy x)
    (profile.restrictedGood x)














end MIPStarRE.LDT.MainInductionStep

end

end LIDT

open LIDT
/-!
# Section 6 — Averaged Slice Error Bounds: Core Estimates

This module contains the Jensen and averaging estimates for ordinary and
answer-valued restricted slice errors.
-/

@[expose] public section

open LIDT.MIPStarRE.LDT.MainInductionStep

open MIPStarRE.LDT
open scoped MatrixOrder

universe uι uF

variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

theorem solution
    (params : _root_.LIDT.MIPStarRE.LDT.Parameters)
    [_root_.LIDT.MIPStarRE.LDT.FieldModel params.q]
    (strategy : _root_.LIDT.MIPStarRE.LDT.AnswerSymStrat params.next ι)
    (eps delta gamma : _root_.LIDT.MIPStarRE.LDT.Error)
    (k : ℕ)
    (hgood : strategy.IsGood eps delta gamma)
    (profile : _root_.LIDT.MIPStarRE.LDT.MainInductionStep.AnswerSuccessorRestrictedFailureProfile params strategy)
    (haxis :
      _root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedAxisParallelError params profile ≤
        _root_.LIDT.MIPStarRE.LDT.MainInductionStep.sliceConditioningLoss params * eps)
    (hself :
      _root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedSelfConsistencyError params profile ≤ delta)
    (hdiag :
      _root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedDiagonalError params profile ≤
        _root_.LIDT.MIPStarRE.LDT.MainInductionStep.sliceConditioningLoss params * gamma) :
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.LIDT.MIPStarRE.LDT.Fq params))
        (fun x =>
          _root_.LIDT.MIPStarRE.LDT.MainInductionStep.mainInductionNu params k
            (profile.axisParallel x)
            (profile.selfConsistency x)
            (profile.diagonal x)) ≤
      _root_.LIDT.MIPStarRE.LDT.MainInductionStep.mainInductionNu params.next k eps delta gamma := by
  let 𝒟 := _root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.LIDT.MIPStarRE.LDT.Fq params)
  have heps_nonneg := _root_.LIDT.MIPStarRE.LDT.answer_eps_nonneg_of_isGood params.next strategy hgood
  have hdelta_nonneg := _root_.LIDT.MIPStarRE.LDT.answer_delta_nonneg_of_isGood params.next strategy hgood
  have hgamma_nonneg := _root_.LIDT.MIPStarRE.LDT.answer_gamma_nonneg_of_isGood params.next strategy hgood
  have hratio_nonneg : 0 ≤ ((params.d : _root_.LIDT.MIPStarRE.LDT.Error) / (params.q : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    positivity
  have haxis_avg :
      _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x => Real.rpow (profile.axisParallel x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) ≤
        Real.rpow
          (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedAxisParallelError params profile)
          (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    simpa [_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedAxisParallelError, 𝒟] using
      avgOver_uniform_fq_rpow_le_rpow_avg params
        profile.axisParallel 1024 (by norm_num)
        (answerSuccessor_restricted_axis_nonneg params profile)
  have hself_avg :
      _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x => Real.rpow (profile.selfConsistency x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) ≤
        Real.rpow
          (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedSelfConsistencyError params profile)
          (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    simpa [_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedSelfConsistencyError, 𝒟] using
      avgOver_uniform_fq_rpow_le_rpow_avg params
        profile.selfConsistency 1024 (by norm_num)
        (answerSuccessor_restricted_self_nonneg params profile)
  have hdiag_avg :
      _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x => Real.rpow (profile.diagonal x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) ≤
        Real.rpow
          (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedDiagonalError params profile)
          (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    simpa [_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedDiagonalError, 𝒟] using
      avgOver_uniform_fq_rpow_le_rpow_avg params
        profile.diagonal 1024 (by norm_num)
        (answerSuccessor_restricted_diag_nonneg params profile)
  have hm_sq_le_next_sq : ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) ≤
      ((params.next.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) := by
    have hm_le_next : (params.m : _root_.LIDT.MIPStarRE.LDT.Error) ≤ (params.next.m : _root_.LIDT.MIPStarRE.LDT.Error) := by
      exact_mod_cast Nat.le_succ params.m
    nlinarith
  have haxis_nonneg :
      0 ≤ _root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedAxisParallelError params profile := by
    simpa [_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedAxisParallelError, 𝒟] using
      avgOver_uniform_fq_nonneg params profile.axisParallel
        (answerSuccessor_restricted_axis_nonneg params profile)
  have hself_nonneg :
      0 ≤ _root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedSelfConsistencyError params profile := by
    simpa [_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedSelfConsistencyError, 𝒟] using
      avgOver_uniform_fq_nonneg params profile.selfConsistency
        (answerSuccessor_restricted_self_nonneg params profile)
  have hdiag_nonneg :
      0 ≤ _root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedDiagonalError params profile := by
    simpa [_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedDiagonalError, 𝒟] using
      avgOver_uniform_fq_nonneg params profile.diagonal
        (answerSuccessor_restricted_diag_nonneg params profile)
  have haxis_rpow_le :
      Real.rpow
          (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedAxisParallelError params profile)
          (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) ≤
        Real.rpow (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.sliceConditioningLoss params * eps) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    exact Real.rpow_le_rpow haxis_nonneg haxis (by positivity)
  have hself_rpow_le :
      Real.rpow
          (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedSelfConsistencyError params profile)
          (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) ≤
        Real.rpow delta (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    exact Real.rpow_le_rpow hself_nonneg hself (by positivity)
  have hdiag_rpow_le :
      Real.rpow
          (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.averageAnswerSuccessorRestrictedDiagonalError params profile)
          (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) ≤
        Real.rpow (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.sliceConditioningLoss params * gamma) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    exact Real.rpow_le_rpow hdiag_nonneg hdiag (by positivity)
  have haxis_term :
      ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x => Real.rpow (profile.axisParallel x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) ≤
        ((params.next.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) * Real.rpow eps (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    have htmp := mul_le_mul_of_nonneg_left (le_trans haxis_avg haxis_rpow_le)
      (by positivity : 0 ≤ ((params.m : Error) ^ (2 : ℕ)))
    exact le_trans htmp
      (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.m_sq_mul_sliceConditioningLoss_rpow_le_next_sq_mul_rpow params heps_nonneg (by positivity)
        (by norm_num : (1 / (1024 : Error)) ≤ 1))
  have hself_term :
      ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x =>
            Real.rpow (profile.selfConsistency x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) ≤
        ((params.next.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) * Real.rpow delta (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    have htmp :
        ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
            _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x =>
              Real.rpow (profile.selfConsistency x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) ≤
          ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) * Real.rpow delta (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
      exact mul_le_mul_of_nonneg_left (le_trans hself_avg hself_rpow_le) (by positivity)
    exact le_trans htmp <|
      mul_le_mul_of_nonneg_right hm_sq_le_next_sq (Real.rpow_nonneg hdelta_nonneg _)
  have hdiag_term :
      ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x => Real.rpow (profile.diagonal x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) ≤
        ((params.next.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) * Real.rpow gamma (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    have htmp := mul_le_mul_of_nonneg_left (le_trans hdiag_avg hdiag_rpow_le)
      (by positivity : 0 ≤ ((params.m : Error) ^ (2 : ℕ)))
    exact le_trans htmp
      (_root_.LIDT.MIPStarRE.LDT.MainInductionStep.m_sq_mul_sliceConditioningLoss_rpow_le_next_sq_mul_rpow params hgamma_nonneg (by positivity)
        (by norm_num : (1 / (1024 : Error)) ≤ 1))
  have hratio_term :
      ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          Real.rpow (((params.d : _root_.LIDT.MIPStarRE.LDT.Error) / (params.q : _root_.LIDT.MIPStarRE.LDT.Error))) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) ≤
        ((params.next.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          Real.rpow (((params.d : _root_.LIDT.MIPStarRE.LDT.Error) / (params.q : _root_.LIDT.MIPStarRE.LDT.Error))) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) := by
    exact mul_le_mul_of_nonneg_right hm_sq_le_next_sq (Real.rpow_nonneg hratio_nonneg _)
  have hinner :
      ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          (_root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x => Real.rpow (profile.axisParallel x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) +
            _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟
              (fun x => Real.rpow (profile.selfConsistency x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) +
            _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟
              (fun x => Real.rpow (profile.diagonal x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) +
            Real.rpow (((params.d : _root_.LIDT.MIPStarRE.LDT.Error) / (params.q : _root_.LIDT.MIPStarRE.LDT.Error))) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) ≤
        ((params.next.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          (Real.rpow eps (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) +
            Real.rpow delta (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) +
            Real.rpow gamma (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) +
            Real.rpow (((params.d : _root_.LIDT.MIPStarRE.LDT.Error) / (params.q : _root_.LIDT.MIPStarRE.LDT.Error))) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) := by
    nlinarith [haxis_term, hself_term, hdiag_term, hratio_term]
  have hinner' := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 1000
      * ((k : Error) ^ (2 : ℕ)))
  calc
    _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x =>
        _root_.LIDT.MIPStarRE.LDT.MainInductionStep.mainInductionNu params k
          (profile.axisParallel x)
          (profile.selfConsistency x)
          (profile.diagonal x))
      = 1000 * ((k : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) * ((params.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          (_root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun x => Real.rpow (profile.axisParallel x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) +
            _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟
              (fun x => Real.rpow (profile.selfConsistency x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) +
            _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟
              (fun x => Real.rpow (profile.diagonal x) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) +
            Real.rpow (((params.d : _root_.LIDT.MIPStarRE.LDT.Error) / (params.q : _root_.LIDT.MIPStarRE.LDT.Error))) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) := by
          simp [_root_.LIDT.MIPStarRE.LDT.MainInductionStep.mainInductionNu, _root_.LIDT.MIPStarRE.LDT.avgOver_add, _root_.LIDT.MIPStarRE.LDT.avgOver_const_mul, _root_.LIDT.MIPStarRE.LDT.avgOver_uniform_const, 𝒟]
    _ ≤ 1000 * ((k : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) * ((params.next.m : _root_.LIDT.MIPStarRE.LDT.Error) ^ (2 : ℕ)) *
          (Real.rpow eps (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) +
            Real.rpow delta (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) +
            Real.rpow gamma (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error)) +
            Real.rpow (((params.d : _root_.LIDT.MIPStarRE.LDT.Error) / (params.q : _root_.LIDT.MIPStarRE.LDT.Error))) (1 / (1024 : _root_.LIDT.MIPStarRE.LDT.Error))) := by
          simpa [mul_assoc] using hinner'
    _ = _root_.LIDT.MIPStarRE.LDT.MainInductionStep.mainInductionNu params.next k eps delta gamma := by
          simp [_root_.LIDT.MIPStarRE.LDT.MainInductionStep.mainInductionNu]
