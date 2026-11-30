-- Prove2me | solution 1 for CountingMatroid.Analysis.SuccessfulPrefixRecordedTraceSubkernel.successful_prefix_recorded_trace_subkernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T16:38:24.097332+00:00
-- url     : https://prove2.me/submissions/ffbf81e0-8916-4317-b419-a2a3d59ed7eb

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_ce.hex_ee.Def_CountingMatroidSupport_MarkovChains_Chains_Metropolis
import Definitions.hex_c9.hex_80.Def_CountingMatroidSupport_MarkovChains_Techniques_Dirichlet
import Definitions.hex_a2.hex_52.Def_CountingMatroidSupport_MarkovChains_Techniques_HittingTime
import Definitions.hex_21.hex_46.Def_CountingMatroidSupport_MarkovChains_Techniques_PotentialDecay
import Definitions.hex_15.hex_52.Def_CountingMatroidSupport_MarkovChains_Techniques_SpectralGap
import Definitions.hex_89.hex_55.Def_CountingMatroidSupport_Probability_Bilinear
import Definitions.hex_72.hex_4d.Def_CountingMatroidSupport_Probability_FinDist
import Definitions.hex_97.hex_b0.Def_CountingMatroidSupport_Probability_FinDistFunctional
import Definitions.hex_94.hex_bb.Def_CountingMatroid_Analysis_AnnealingPartitionDrift
import Definitions.hex_cf.hex_66.Def_CountingMatroid_Analysis_BalancedCliqueFlow
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_a6.hex_70.Def_CountingMatroid_Analysis_BoundedRunPhaseWork
import Definitions.hex_71.hex_b7.Def_CountingMatroid_Analysis_BoundedUniformAbortMass
import Definitions.hex_00.hex_ef.Def_CountingMatroid_Analysis_BoundedUniformReplay
import Definitions.hex_de.hex_25.Def_CountingMatroid_Analysis_CappedRestartFinalTraceDomination
import Definitions.hex_4a.hex_42.Def_CountingMatroid_Analysis_CappedTraceIterationSubkernel
import Definitions.hex_75.hex_c1.Def_CountingMatroid_Analysis_CappedTraceReturnSubkernel
import Definitions.hex_9b.hex_73.Def_CountingMatroid_Analysis_ChainDrawSiteReplay
import Definitions.hex_17.hex_cf.Def_CountingMatroid_Analysis_ChainStepIntervalReplay
import Definitions.hex_b6.hex_b6.Def_CountingMatroid_Analysis_ConditionalDefectCoefficients
import Definitions.hex_0e.hex_95.Def_CountingMatroid_Analysis_ConditionalDefectExtractionCoefficients
import Definitions.hex_d9.hex_f2.Def_CountingMatroid_Analysis_ConditionalDefectQuadratics
import Definitions.hex_81.hex_f0.Def_CountingMatroid_Analysis_ConditionalSelectedStateSum
import Definitions.hex_7b.hex_1b.Def_CountingMatroid_Analysis_ConditionalTransversalSlots
import Definitions.hex_c6.hex_e0.Def_CountingMatroid_Analysis_ConditionalTransversalSplitTransport
import Definitions.hex_3d.hex_2e.Def_CountingMatroid_Analysis_ConditionalVarianceTree
import Definitions.hex_e1.hex_1f.Def_CountingMatroid_Analysis_CoveredChainIndexedSubkernel
import Definitions.hex_19.hex_ab.Def_CountingMatroid_Analysis_CoveredChainStepSubkernel
import Definitions.hex_b8.hex_d3.Def_CountingMatroid_Analysis_CubicTensorContraction
import Definitions.hex_fe.hex_73.Def_CountingMatroid_Analysis_DefectPartitionPositive
import Definitions.hex_d0.hex_d4.Def_CountingMatroid_Analysis_DefectPartitionQuadraticConstruction
import Definitions.hex_40.hex_28.Def_CountingMatroid_Analysis_DefectSlotConservation
import Definitions.hex_2e.hex_79.Def_CountingMatroid_Analysis_DefectSlotSplitSignature
import Definitions.hex_66.hex_41.Def_CountingMatroid_Analysis_DisjointFlowSum
import Definitions.hex_9b.hex_1b.Def_CountingMatroid_Analysis_EmbeddedFlow
import Definitions.hex_5e.hex_97.Def_CountingMatroid_Analysis_EmpiricalPhaseCertificate
import Definitions.hex_e9.hex_97.Def_CountingMatroid_Analysis_EstimateMedianResource
import Definitions.hex_af.hex_09.Def_CountingMatroid_Analysis_ExchangeFlowEnergy
import Definitions.hex_da.hex_a5.Def_CountingMatroid_Analysis_FinishPhaseEmpiricalUpdate
import Definitions.hex_6b.hex_08.Def_CountingMatroid_Analysis_FinishPhaseWork
import Definitions.hex_2c.hex_78.Def_CountingMatroid_Analysis_FiniteStoppedFiberMass
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_e5.hex_43.Def_CountingMatroid_Analysis_IdealExchangeChain
import Definitions.hex_b3.hex_06.Def_CountingMatroid_Analysis_InitialMultipliersGood
import Definitions.hex_ff.hex_0f.Def_CountingMatroid_Analysis_LeafCliqueFlow
import Definitions.hex_87.hex_3b.Def_CountingMatroid_Analysis_LorentzianDirectionalSignature
import Definitions.hex_eb.hex_88.Def_CountingMatroid_Analysis_ObservableProjection
import Definitions.hex_40.hex_f0.Def_CountingMatroid_Analysis_ObservableVarianceDecomposition
import Definitions.hex_95.hex_a7.Def_CountingMatroid_Analysis_ObservePhaseWork
import Definitions.hex_71.hex_c2.Def_CountingMatroid_Analysis_OmittedRankWeightPolynomial
import Definitions.hex_36.hex_8e.Def_CountingMatroid_Analysis_OmittedSlotCoefficientFormula
import Definitions.hex_dd.hex_c2.Def_CountingMatroid_Analysis_OmittedSlotQuadratic
import Definitions.hex_11.hex_8d.Def_CountingMatroid_Analysis_OmittedTutteNormalization
import Definitions.hex_17.hex_53.Def_CountingMatroid_Analysis_PhaseChainWork
import Definitions.hex_47.hex_42.Def_CountingMatroid_Analysis_PhaseMeanCertificate
import Definitions.hex_07.hex_d1.Def_CountingMatroid_Analysis_PhaseObservationBitCoverage
import Definitions.hex_b9.hex_cb.Def_CountingMatroid_Analysis_PhaseObservationExperiment
import Definitions.hex_b9.hex_5e.Def_CountingMatroid_Analysis_PhaseResourcePrimitives
import Definitions.hex_71.hex_0a.Def_CountingMatroid_Analysis_PositiveTimeTraceChain
import Definitions.hex_07.hex_81.Def_CountingMatroid_Analysis_PositiveTimeTraceHarmonic
import Definitions.hex_47.hex_61.Def_CountingMatroid_Analysis_PositiveTimeTraceKernel
import Definitions.hex_99.hex_a6.Def_CountingMatroid_Analysis_ProgramExchangeAcceptanceSubkernel
import Definitions.hex_99.hex_5e.Def_CountingMatroid_Analysis_QuadraticNonpositiveHyperplane
import Definitions.hex_69.hex_fb.Def_CountingMatroid_Analysis_RankWeightQuadraticSignature
import Definitions.hex_9a.hex_a9.Def_CountingMatroid_Analysis_RankWeightSupportExchange
import Definitions.hex_2b.hex_5f.Def_CountingMatroid_Analysis_RationalAcceptanceSubkernel
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_0a.hex_60.Def_CountingMatroid_Analysis_RecordedObservationTrajectory
import Definitions.hex_80.hex_6e.Def_CountingMatroid_Analysis_RecordedTraceContinuationBound
import Definitions.hex_c6.hex_51.Def_CountingMatroid_Analysis_RelativeObservationBounds
import Definitions.hex_f2.hex_76.Def_CountingMatroid_Analysis_RestartPhaseBitCoverage
import Definitions.hex_82.hex_83.Def_CountingMatroid_Analysis_RestartSuffixMassDefinition
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_04.hex_d8.Def_CountingMatroid_Analysis_ScheduleDrawTrialsBridge
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_69.hex_3a.Def_CountingMatroid_Analysis_SelectedMetropolisKernel
import Definitions.hex_e3.hex_28.Def_CountingMatroid_Analysis_SelectedPairedBijection
import Definitions.hex_7f.hex_8f.Def_CountingMatroid_Analysis_SlotBlockSignature
import Definitions.hex_d5.hex_78.Def_CountingMatroid_Analysis_SlotDemandPairing
import Definitions.hex_51.hex_56.Def_CountingMatroid_Analysis_SlotDemandRecursion
import Definitions.hex_6c.hex_0f.Def_CountingMatroid_Analysis_SlotTransportFlow
import Definitions.hex_f5.hex_ec.Def_CountingMatroid_Analysis_SquarefreeCoordinateHessian
import Definitions.hex_62.hex_59.Def_CountingMatroid_Analysis_StationaryMeanIdentities
import Definitions.hex_61.hex_2b.Def_CountingMatroid_Analysis_StationaryMeanLowerBound
import Definitions.hex_e9.hex_37.Def_CountingMatroid_Analysis_StationaryObservableMSE
import Definitions.hex_f4.hex_4b.Def_CountingMatroid_Analysis_StationaryPathMoment
import Definitions.hex_e3.hex_0e.Def_CountingMatroid_Analysis_SuccessfulPrefixRecordedTraceSubkernel
import Definitions.hex_c6.hex_3c.Def_CountingMatroid_Analysis_ThreePairSignatureSchur
import Definitions.hex_5a.hex_16.Def_CountingMatroid_Analysis_TransversalClassPartition
import Definitions.hex_4e.hex_0d.Def_CountingMatroid_Analysis_TransversalEventMean
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_fe.hex_21.Def_CountingMatroid_Analysis_TransversalTraceSpectralGap
import Definitions.hex_15.hex_be.Def_CountingMatroid_Analysis_TwoPairSignatureBound
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.BitVec
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Theorems.hex_b1.hex_8d.Thm_CountingMatroid_Analysis_CoveredChainStepSubkernel_covered_chain_step_subkernel
import Theorems.hex_32.hex_11.Thm_CountingMatroid_Analysis_PhaseObservationBitCoverage_phase_observation_cursor_le_block
import Theorems.hex_82.hex_66.Thm_CountingMatroid_Analysis_RecordedObservationTrajectory_recorded_trace_projection
import Theorems.hex_71.hex_c5.Thm_CountingMatroid_Analysis_RestartPhaseIntervalReplay_restartPhase_success_interval
import Theorems.hex_e6.hex_34.Thm_CountingMatroid_Analysis_RestartPhaseTransversal_restartPhase_transversal
import Theorems.hex_4b.hex_b0.Thm_CountingMatroid_Analysis_StoppedRecordedTraceSubkernel_stopped_recorded_trace_subkernel
import Theorems.hex_cb.hex_f3.Thm_CountingMatroid_Analysis_SuccessfulPrefixAbortBound_successful_prefix_has_good_cursor
import Theorems.hex_16.hex_99.Thm_CountingMatroid_Analysis_SuccessfulPrefixRecordedTraceSubkernel_capped_recorded_trace_mass_restart_fibers
import Theorems.hex_df.hex_aa.Thm_CountingMatroid_Analysis_SuccessfulPrefixRecordedTraceSubkernel_restart_recorded_mass_restart_fibers

namespace CountingMatroid.Analysis.RestartPhaseIntervalReplay
end CountingMatroid.Analysis.RestartPhaseIntervalReplay
namespace CountingMatroid.Analysis.InitialRestartLaw
end CountingMatroid.Analysis.InitialRestartLaw
namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
namespace CountingMatroid.Analysis.TraceReturnIntervalReplay
end CountingMatroid.Analysis.TraceReturnIntervalReplay
namespace CountingMatroid.Analysis.SuccessfulPrefixAbortBound
end CountingMatroid.Analysis.SuccessfulPrefixAbortBound
namespace CountingMatroid.Analysis.BoundedRunResourceEnvelope
end CountingMatroid.Analysis.BoundedRunResourceEnvelope
namespace CountingMatroid.Analysis.BoundedRunOtherSteps
end CountingMatroid.Analysis.BoundedRunOtherSteps
namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
namespace CountingMatroid.Analysis.LeastHalvingsCost
end CountingMatroid.Analysis.LeastHalvingsCost
namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
namespace CountingMatroid.Analysis.RestartPhaseWork
end CountingMatroid.Analysis.RestartPhaseWork
namespace CountingMatroid.Analysis.BoundedRunPhase
end CountingMatroid.Analysis.BoundedRunPhase
namespace CountingMatroid.Analysis.FinishPhaseWeightsSize
end CountingMatroid.Analysis.FinishPhaseWeightsSize
namespace CountingMatroid.Analysis.BoundedRunOracleCalls
end CountingMatroid.Analysis.BoundedRunOracleCalls
namespace CountingMatroid.Analysis.ResourceBound
end CountingMatroid.Analysis.ResourceBound
namespace CountingMatroid.Analysis.StoppedRecordedTraceSubkernel
end CountingMatroid.Analysis.StoppedRecordedTraceSubkernel
namespace CountingMatroid.Analysis.ChainStepNoninvalid
end CountingMatroid.Analysis.ChainStepNoninvalid
namespace CountingMatroid.Analysis.IdealChainNonnegDefinite
end CountingMatroid.Analysis.IdealChainNonnegDefinite
namespace CountingMatroid.Analysis.ExchangeProposalGeometry
end CountingMatroid.Analysis.ExchangeProposalGeometry
namespace CountingMatroid.Analysis.ObservableEnergyDual
end CountingMatroid.Analysis.ObservableEnergyDual
namespace CountingMatroid.Analysis.TypeMassLowerBounds
end CountingMatroid.Analysis.TypeMassLowerBounds
namespace CountingMatroid.Analysis.StationaryCovarianceSum
end CountingMatroid.Analysis.StationaryCovarianceSum
namespace CountingMatroid.Analysis.FinitePhaseEstimationBound
end CountingMatroid.Analysis.FinitePhaseEstimationBound
namespace CountingMatroid.Analysis.FiniteObservationMarkov
end CountingMatroid.Analysis.FiniteObservationMarkov
namespace CountingMatroid.Analysis.FiniteTapePrefixBound
end CountingMatroid.Analysis.FiniteTapePrefixBound
namespace CountingMatroid.Analysis.ObservablePoincare
end CountingMatroid.Analysis.ObservablePoincare
namespace CountingMatroid.Analysis.DefectMeanExchangeFlow
end CountingMatroid.Analysis.DefectMeanExchangeFlow
namespace CountingMatroid.Analysis.DefectTransportRaw
end CountingMatroid.Analysis.DefectTransportRaw
namespace CountingMatroid.Analysis.DefectLeafClassifier
end CountingMatroid.Analysis.DefectLeafClassifier
namespace CountingMatroid.Analysis.DefectSlotRoot
end CountingMatroid.Analysis.DefectSlotRoot
namespace CountingMatroid.Analysis.ConditionalLeafClassifier
end CountingMatroid.Analysis.ConditionalLeafClassifier
namespace CountingMatroid.Analysis.SlotOmissionPatternCharacterization
end CountingMatroid.Analysis.SlotOmissionPatternCharacterization
namespace CountingMatroid.Analysis.TwoLabelDerivativeNilpotence
end CountingMatroid.Analysis.TwoLabelDerivativeNilpotence
namespace CountingMatroid.Analysis.MixedDirectionalRankWeightSignature
end CountingMatroid.Analysis.MixedDirectionalRankWeightSignature
namespace CountingMatroid.Analysis.RankWeightCoordinateLorentzian
end CountingMatroid.Analysis.RankWeightCoordinateLorentzian
namespace CountingMatroid.Analysis.RankWeightCoordinateSignature
end CountingMatroid.Analysis.RankWeightCoordinateSignature
namespace CountingMatroid.Analysis.RankWeightResidualSignature
end CountingMatroid.Analysis.RankWeightResidualSignature
namespace CountingMatroid.Analysis.RankWeightClosurePair
end CountingMatroid.Analysis.RankWeightClosurePair
namespace CountingMatroid.Analysis.ClosureClassQuadraticBound
end CountingMatroid.Analysis.ClosureClassQuadraticBound
namespace CountingMatroid.Analysis.SquarefreeFullDerivative
end CountingMatroid.Analysis.SquarefreeFullDerivative
namespace CountingMatroid.Analysis.BinaryRankWeightSignature
end CountingMatroid.Analysis.BinaryRankWeightSignature
namespace CountingMatroid.Analysis.CubicDirectionalSignature
end CountingMatroid.Analysis.CubicDirectionalSignature
namespace CountingMatroid.Analysis.CubicTensorRayleighContraction
end CountingMatroid.Analysis.CubicTensorRayleighContraction
namespace CountingMatroid.Analysis.NonnegativeContractionLimit
end CountingMatroid.Analysis.NonnegativeContractionLimit
namespace CountingMatroid.Analysis.QuadraticHyperplanePointwiseLimit
end CountingMatroid.Analysis.QuadraticHyperplanePointwiseLimit
namespace CountingMatroid.Analysis.ConnectedRayleighHyperplane
end CountingMatroid.Analysis.ConnectedRayleighHyperplane
namespace CountingMatroid.Analysis.ConnectedNormalizedRayleigh
end CountingMatroid.Analysis.ConnectedNormalizedRayleigh
namespace CountingMatroid.Analysis.ConnectedLaplacianKernel
end CountingMatroid.Analysis.ConnectedLaplacianKernel
namespace CountingMatroid.Analysis.RayleighFixedKernel
end CountingMatroid.Analysis.RayleighFixedKernel
namespace CountingMatroid.Analysis.QuadraticSignatureHyperplane
end CountingMatroid.Analysis.QuadraticSignatureHyperplane
namespace CountingMatroid.Analysis.CubicExchangeCut
end CountingMatroid.Analysis.CubicExchangeCut
namespace CountingMatroid.Analysis.CubicThirdDerivativeSupport
end CountingMatroid.Analysis.CubicThirdDerivativeSupport
namespace CountingMatroid.Analysis.NonnegativeDirectionalMConvexSupport
end CountingMatroid.Analysis.NonnegativeDirectionalMConvexSupport
namespace CountingMatroid.Analysis.LinearSubstitutionHessian
end CountingMatroid.Analysis.LinearSubstitutionHessian
namespace CountingMatroid.Analysis.LinearPolynomialChainRule
end CountingMatroid.Analysis.LinearPolynomialChainRule
namespace CountingMatroid.Analysis.PairedRankValue
end CountingMatroid.Analysis.PairedRankValue
namespace CountingMatroid.Analysis.SignatureOrthogonalNonpositive
end CountingMatroid.Analysis.SignatureOrthogonalNonpositive
namespace CountingMatroid.Analysis.SlotLeafGeometry
end CountingMatroid.Analysis.SlotLeafGeometry
namespace CountingMatroid.Analysis.LeafExchangeProposal
end CountingMatroid.Analysis.LeafExchangeProposal
namespace CountingMatroid.Analysis.BalancedCliqueEnergy
end CountingMatroid.Analysis.BalancedCliqueEnergy
namespace CountingMatroid.Analysis.OnePairObservablePoincare
end CountingMatroid.Analysis.OnePairObservablePoincare
namespace CountingMatroid.Analysis.DefectSlotBudget
end CountingMatroid.Analysis.DefectSlotBudget
namespace CountingMatroid.Analysis.DefectSlotFutureBound
end CountingMatroid.Analysis.DefectSlotFutureBound
namespace CountingMatroid.Analysis.DefectTransportTwoPairs
end CountingMatroid.Analysis.DefectTransportTwoPairs
namespace CountingMatroid.Analysis.DefectPartitionTriangle
end CountingMatroid.Analysis.DefectPartitionTriangle
namespace CountingMatroid.Analysis.DefectPartitionQuadraticExtraction
end CountingMatroid.Analysis.DefectPartitionQuadraticExtraction
namespace CountingMatroid.Analysis.ConditionalOperationalCoefficients
end CountingMatroid.Analysis.ConditionalOperationalCoefficients
namespace CountingMatroid.Analysis.ConditionalOccupancyCoefficients
end CountingMatroid.Analysis.ConditionalOccupancyCoefficients
namespace CountingMatroid.Analysis.TransversalVarianceBound
end CountingMatroid.Analysis.TransversalVarianceBound
namespace CountingMatroid.Analysis.ConditionalDefectCoefficientBounds
end CountingMatroid.Analysis.ConditionalDefectCoefficientBounds
namespace CountingMatroid.Analysis.ObservePhaseIntervalReplay
end CountingMatroid.Analysis.ObservePhaseIntervalReplay
namespace CountingMatroid.Analysis.PhaseBitCursorBound
end CountingMatroid.Analysis.PhaseBitCursorBound
namespace CountingMatroid.Analysis.PhaseHistoryMultiplierLength
end CountingMatroid.Analysis.PhaseHistoryMultiplierLength
namespace CountingMatroid.Analysis.ChainStepBitBound
end CountingMatroid.Analysis.ChainStepBitBound
namespace CountingMatroid.Analysis.ScheduleResourceEnvelope
end CountingMatroid.Analysis.ScheduleResourceEnvelope
namespace CountingMatroid.Analysis.ScheduleCostEnvelope
end CountingMatroid.Analysis.ScheduleCostEnvelope
namespace CountingMatroid.Analysis.ScheduleValueEnvelope
end CountingMatroid.Analysis.ScheduleValueEnvelope
namespace CountingMatroid.Analysis.ObservationRoundDrawSites
end CountingMatroid.Analysis.ObservationRoundDrawSites
namespace CountingMatroid.Analysis.ClassifiedStateSelection
end CountingMatroid.Analysis.ClassifiedStateSelection
namespace CountingMatroid.Analysis.BoundedUniformSubkernel
end CountingMatroid.Analysis.BoundedUniformSubkernel
namespace CountingMatroid.Analysis.BoundedUniformSuccessWords
end CountingMatroid.Analysis.BoundedUniformSuccessWords
namespace CountingMatroid.Analysis.SuccessfulPrefixRestartEndpointMass
end CountingMatroid.Analysis.SuccessfulPrefixRestartEndpointMass
namespace CountingMatroid.Analysis.RestartPhaseTransversal
end CountingMatroid.Analysis.RestartPhaseTransversal
namespace CountingMatroid.Analysis.FiniteStoppedKernelBind
end CountingMatroid.Analysis.FiniteStoppedKernelBind
namespace Arlib.MarkovChains
end Arlib.MarkovChains
namespace Arlib.MarkovChains.FinChain
end Arlib.MarkovChains.FinChain
namespace Arlib.MarkovChains.FinKernel
end Arlib.MarkovChains.FinKernel
namespace Arlib.Probability
end Arlib.Probability
namespace Arlib.Probability.FinDist
end Arlib.Probability.FinDist
namespace Arlib.Probability.FinKernel
end Arlib.Probability.FinKernel
namespace CountingMatroid.Analysis.ScheduledTransversalTraceMixing
end CountingMatroid.Analysis.ScheduledTransversalTraceMixing
namespace CountingMatroid.Analysis.PositiveTimeTraceMixing
end CountingMatroid.Analysis.PositiveTimeTraceMixing
section


set_option autoImplicit false

/-!
Record the actual states visited by the operational observation loop. The trace
retains its rejection-draw aborts and uses the supplied tape and cursors. Its
observable sums agree exactly with the program's counters and numerator sum.
This deterministic construction supplies the sample space for a subsequent
comparison with the ideal path law; it does not assert that law comparison.
-/
namespace CountingMatroid.Analysis.RecordedObservationTrajectory

open CountingMatroid.Model CountingMatroid.Model.Operations CountingMatroid.Program
open CountingMatroid.Analysis.PhaseObservationExperiment
open CountingMatroid.Analysis.StationaryObservableMSE



















/-- INTERNAL: Projecting the recorded full phase gives the original
observePhase output, including its abort value.
TEXLINE: main.tex:1181-1187 -/
theorem recorded_trace_observePhase {n : ℕ} (r : ℕ)
    (o₁ o₂ : IndependenceOracle n) (tape : ℕ → Bool) (s : AnnealingSchedule)
    (q : ℚ) (weights : Multipliers n) (start : PairedSet n × ℕ) :
    (observePhaseTrace r o₁ o₂ tape s q weights start).map Prod.fst =
      (observePhase r o₁ o₂ tape s q weights start).val := by
  exact recorded_trace_projection r o₁ o₂ tape s q weights
    (List.range s.observations) _



end CountingMatroid.Analysis.RecordedObservationTrajectory

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* 2026-10-08 · proved · constructed the operational recorded trace, proved exact charged-fold projection and all accumulator sums, and recovered a state list and every empirical mean from each successful observation output.
-/

end

section


set_option autoImplicit false

/-!
The successful-path subkernel comparison for the actual finite suffix.
The reference path begins with the actual capped restart endpoint sublaw,
so this obligation does not require a warm restart estimate. Its proof must
retain adaptive consumption and rejection-cap failures. The covered one-step
comparison is isolated in CoveredChainStepSubkernel. Both restart-result
fiber identities and the aborted-restart case are proved. The parent composes
the deterministic finite-block coverage with the stopped-prefix composition
obligation in StoppedRecordedTraceSubkernel; the latter remains open.
-/
namespace CountingMatroid.Analysis.SuccessfulPrefixRecordedTraceSubkernel

open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.PhaseObservationExperiment
open CountingMatroid.Analysis.RecordedObservationTrajectory
open CountingMatroid.Analysis.SuccessfulPrefixRestartEndpointMass












/-- Keep finite regrouping and stopped-prefix composition generic so kernel
checking does not repeatedly unfold the concrete schedule and bit budget. -/
private theorem recorded_subkernel_of_coverage {n : ℕ} (r : ℕ)
    (o₁ o₂ : IndependenceOracle n) (s : AnnealingSchedule) (j : ℕ)
    (current : AnnealingCursor n) (pref : List Bool) (t : ℕ)
    (P : Arlib.MarkovChains.FinChain (PairedSet n))
    (hstep : ∀ (head : List Bool) (u : ℕ) (state next : PairedSet n),
      state.card = n → (classifyState state).val ≠ .invalid →
      CoveredChainStepSubkernel.coveredChainStepMass r o₁ o₂ s.drawTrials
        (s.ρ ^ j) current.currentWeights head u state next ≤ P state next)
    (hreplay : ChainStepIntervalReplay.SuccessReplay
      (fun tape => (restartPhase r o₁ o₂ tape s current.tables j current.bitCursor).val)
      Prod.snd pref.length)
    (htrans : ∀ tape result,
      (restartPhase r o₁ o₂ tape s current.tables j current.bitCursor).val = some result →
      (classifyState result.1).val = .transversal)
    (hcovered : ∀ (suffix : List.Vector Bool t) result observed recorded,
      (restartPhase r o₁ o₂ (fun i => ((pref ++ suffix.val)[i]?).getD false)
        s current.tables j current.bitCursor).val = some result →
      observePhaseTrace r o₁ o₂ (fun i => ((pref ++ suffix.val)[i]?).getD false)
        s (s.ρ ^ j) current.currentWeights result = some (observed, recorded) →
      observed.bitCursor ≤ pref.length + t)
    (states : List.Vector (PairedSet n) s.observations) :
    cappedRecordedTraceMass r o₁ o₂ s j current pref t states ≤
      restartRecordedMass r o₁ o₂ s j current pref t P states := by
  classical
  rw [capped_recorded_trace_mass_restart_fibers,
    restart_recorded_mass_restart_fibers]
  apply Finset.sum_le_sum
  intro outcome _
  cases outcome with
  | none =>
      simp only [Option.bind_none, Option.map_none, reduceCtorEq, exists_false,
        and_false, if_false, Finset.sum_const_zero, mul_zero]
      exact le_rfl
  | some start =>
    have hbound := StoppedRecordedTraceSubkernel.stopped_recorded_trace_subkernel
      r o₁ o₂ s (s.ρ ^ j) current.currentWeights pref t
      (fun tape => (restartPhase r o₁ o₂ tape s current.tables j current.bitCursor).val)
      hreplay htrans hcovered P hstep start states
    simpa only [Option.bind_some, Option.map_some, Option.some.injEq] using hbound




end CountingMatroid.Analysis.SuccessfulPrefixRecordedTraceSubkernel

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* 2026-10-09 · compiler maintenance · moved finite regrouping and stopped-prefix composition into a generic schedule/suffix helper. The public statement and stochastic obligations are unchanged; this avoids repeated concrete-schedule reduction during kernel checking.

* 2026-10-09 · reduced · proved deterministic full observation bit coverage in PhaseObservationBitCoverage; instantiated the generic stopped recorded-trace comparison with exact restart replay, transversal return, and original-history cursor extraction. The remaining positive-length stochastic composition is in StoppedRecordedTraceSubkernel; this moves, rather than closes, that proof obligation.

* 2026-10-09 · deferred handoff · fresh wave2 was deferred for the active TransversalVarianceBound writer in the producer build closure; statements and parent/child source checks are verified, but no child ownership has transferred. Preserve the decomposition for automatic settled-boundary revalidation.

* 2026-10-09 · proved reduction · both exact restart-result fiber identities check, and the aborted-restart fiber closes at zero. Direct hstep application to a successful restart fiber fails because the goal is a whole-trace joint bound; stopped-prefix disintegration and trace induction remain. Live child handoff wave1 was deferred for the active SuccessfulPrefixRestartEndpointMass writer; ownership retained.

* 2026-10-09 · decomposed · parent applies the covered one-step subkernel child through its continuation invariant; remaining parent proof is stopping-prefix disintegration and trace induction. Rechecked that observation draw coverage is proved; the earlier missing-object note no longer applies.

* 2026-10-08 · retained · live handoff recorded-path-domination-20261008-wave1 was mechanically rejected. An independent stdin probe of Finset.sum_le_sum failed to unify the suffix-indexed and ideal-path-indexed sums; direct atom comparison requires regrouping at stopping prefixes first.

* 2026-10-08 · decomposed · exposed the actual trace event and ideal path sum; identified the separate observation coverage theorem (its DrawSites object is currently absent). The remaining operational comparison requires successful adaptive value/cursor subkernels, independent of the warm endpoint bound.
-/

end
set_option autoImplicit false

/-!
The successful-path subkernel comparison for the actual finite suffix.
The reference path begins with the actual capped restart endpoint sublaw,
so this obligation does not require a warm restart estimate. Its proof must
retain adaptive consumption and rejection-cap failures. The covered one-step
comparison is isolated in CoveredChainStepSubkernel. Both restart-result
fiber identities and the aborted-restart case are proved. The parent composes
the deterministic finite-block coverage with the stopped-prefix composition
obligation in StoppedRecordedTraceSubkernel; the latter remains open.
-/
namespace CountingMatroid.Analysis.SuccessfulPrefixRecordedTraceSubkernel
end CountingMatroid.Analysis.SuccessfulPrefixRecordedTraceSubkernel
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.SuccessfulPrefixRecordedTraceSubkernel

open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.PhaseObservationExperiment
open CountingMatroid.Analysis.RecordedObservationTrajectory
open CountingMatroid.Analysis.SuccessfulPrefixRestartEndpointMass

/-- INTERNAL: The actual completed finite-suffix observation sublaw is
bounded by ideal transitions from the actual restart endpoint marginal.
This statement contains no warm-law hypothesis; that independent estimate
is used only by the parent after this comparison.
TEXLINE: main.tex:746-751,1181-1187,1207-1212,1392-1421 -/
theorem solution (n r : ℕ)
    (M₁ M₂ : Matroid (Fin n)) (o₁ o₂ : IndependenceOracle n)
    (p : InputParams) (hn : 0 < n) (hfull : FullGround M₁ M₂)
    (hr : CommonRank r M₁ M₂) (h₁ : ExactOracle M₁ o₁)
    (h₂ : ExactOracle M₂ o₂) (hpositive : 0 < commonBaseCount M₁ M₂)
    (j : ℕ) (hj : j < (CountingMatroid.Interface.Pseudocode.setup n p).L)
    (pref : List Bool) (hprefix : SuccessfulPhasePrefix n r o₁ o₂ p j pref)
    (current : AnnealingCursor n) (hw : ∀ a, 0 < current.currentWeights a)
    (hfixed : ∀ suffix : List.Vector Bool
        (CountingMatroid.Model.Run.blockLength n r p - pref.length),
      BoundedRunPhaseHistory.phaseHistory r o₁ o₂
        (fun i => ((pref ++ suffix.val)[i]?).getD false)
        (CountingMatroid.Interface.Pseudocode.setup n p) j = some current)
    (states : List.Vector (PairedSet n)
      (CountingMatroid.Interface.Pseudocode.setup n p).observations) :
    let s := CountingMatroid.Interface.Pseudocode.setup n p
    let t := CountingMatroid.Model.Run.blockLength n r p - pref.length
    let hq := pow_pos (AnnealingPartitionDrift.schedule_power_lower n p hn).1 j
    cappedRecordedTraceMass r o₁ o₂ s j current pref t states ≤
      restartRecordedMass r o₁ o₂ s j current pref t
        (IdealExchangeChain.idealChain r o₁ o₂ (s.ρ ^ j)
          current.currentWeights hn hq hw) states := by
  classical
  dsimp only
  let s := CountingMatroid.Interface.Pseudocode.setup n p
  let m := CountingMatroid.Model.Run.blockLength n r p
  let t := m - pref.length
  let initialRun := fun tape : ℕ → Bool =>
    (restartPhase r o₁ o₂ tape s current.tables j current.bitCursor).val
  obtain ⟨bits, original, hbits, _, horiginal, _, hpref, hprefLength⟩ :=
    SuccessfulPrefixAbortBound.successful_prefix_has_good_cursor
      n r o₁ o₂ p j hj pref hprefix
  have hp : pref <+: bits := hpref ▸ List.take_prefix _ _
  have hconcat : pref ++ bits.drop pref.length = bits :=
    (List.prefix_append_drop hp).symm
  let originalSuffix : List.Vector Bool t :=
    ⟨bits.drop pref.length, by simpa only [t, m, List.length_drop, hbits]⟩
  have hsame := hfixed originalSuffix
  change BoundedRunPhaseHistory.phaseHistory r o₁ o₂
    (fun i => ((pref ++ bits.drop pref.length)[i]?).getD false) s j = some current at hsame
  rw [hconcat, horiginal] at hsame
  have heq : original = current := Option.some.inj hsame
  have hstart : pref.length ≤ current.bitCursor := by
    rw [hprefLength, ← heq]
    exact Nat.min_le_left _ _
  have hlen : pref.length ≤ m := by
    rw [hprefLength]
    exact Nat.min_le_right _ _
  have hreplay : ChainStepIntervalReplay.SuccessReplay initialRun Prod.snd pref.length := by
    intro tape result hrun
    have hrp := RestartPhaseIntervalReplay.restartPhase_success_interval
      r o₁ o₂ s current.tables j current.bitCursor tape result hrun
    refine ⟨hstart.trans hrp.1, ?_⟩
    intro other hagree
    exact hrp.2 other (fun i hlo hhi => hagree i (hstart.trans hlo) hhi)
  have htrans : ∀ tape result, initialRun tape = some result →
      (classifyState result.1).val = .transversal := by
    intro tape result hrun
    exact RestartPhaseTransversal.restartPhase_transversal
      r o₁ o₂ tape s current.tables j current.bitCursor result hrun
  have hcovered : ∀ (suffix : List.Vector Bool t) result observed recorded,
      initialRun (fun i => ((pref ++ suffix.val)[i]?).getD false) = some result →
      observePhaseTrace r o₁ o₂ (fun i => ((pref ++ suffix.val)[i]?).getD false)
        s (s.ρ ^ j) current.currentWeights result = some (observed, recorded) →
      observed.bitCursor ≤ pref.length + t := by
    intro suffix result observed recorded hrestart htrace
    have hobserve := recorded_trace_observePhase r o₁ o₂
      (fun i => ((pref ++ suffix.val)[i]?).getD false) s
      (s.ρ ^ j) current.currentWeights result
    rw [htrace] at hobserve
    have hbound := PhaseObservationBitCoverage.phase_observation_cursor_le_block
      n r o₁ o₂ p hn (fun i => ((pref ++ suffix.val)[i]?).getD false)
      j hj current result observed (hfixed suffix) hrestart hobserve.symm
    simpa only [t, Nat.add_sub_of_le hlen] using hbound
  apply recorded_subkernel_of_coverage r o₁ o₂ s j current pref t
    (IdealExchangeChain.idealChain r o₁ o₂ (s.ρ ^ j) current.currentWeights
      hn (pow_pos (AnnealingPartitionDrift.schedule_power_lower n p hn).1 j) hw)
    ?_ hreplay htrans hcovered states
  intro head u state next hcard hvalid
  exact CoveredChainStepSubkernel.covered_chain_step_subkernel r o₁ o₂ s.drawTrials
    (s.ρ ^ j) current.currentWeights hn
    (pow_pos (AnnealingPartitionDrift.schedule_power_lower n p hn).1 j)
    hw head u state next hcard hvalid
