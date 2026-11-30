-- Prove2me | solution 1 for CountingMatroid.Analysis.ConditionalVarianceTree.conditional_moment_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T15:34:23.649566+00:00
-- url     : https://prove2.me/submissions/e9a2e9aa-3cfb-4da4-b896-118afb0d6b84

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
import Definitions.hex_89.hex_55.Def_CountingMatroidSupport_Probability_Bilinear
import Definitions.hex_72.hex_4d.Def_CountingMatroidSupport_Probability_FinDist
import Definitions.hex_97.hex_b0.Def_CountingMatroidSupport_Probability_FinDistFunctional
import Definitions.hex_94.hex_bb.Def_CountingMatroid_Analysis_AnnealingPartitionDrift
import Definitions.hex_cf.hex_66.Def_CountingMatroid_Analysis_BalancedCliqueFlow
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_a6.hex_70.Def_CountingMatroid_Analysis_BoundedRunPhaseWork
import Definitions.hex_b6.hex_b6.Def_CountingMatroid_Analysis_ConditionalDefectCoefficients
import Definitions.hex_0e.hex_95.Def_CountingMatroid_Analysis_ConditionalDefectExtractionCoefficients
import Definitions.hex_d9.hex_f2.Def_CountingMatroid_Analysis_ConditionalDefectQuadratics
import Definitions.hex_7b.hex_1b.Def_CountingMatroid_Analysis_ConditionalTransversalSlots
import Definitions.hex_c6.hex_e0.Def_CountingMatroid_Analysis_ConditionalTransversalSplitTransport
import Definitions.hex_3d.hex_2e.Def_CountingMatroid_Analysis_ConditionalVarianceTree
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
import Definitions.hex_b9.hex_5e.Def_CountingMatroid_Analysis_PhaseResourcePrimitives
import Definitions.hex_99.hex_5e.Def_CountingMatroid_Analysis_QuadraticNonpositiveHyperplane
import Definitions.hex_69.hex_fb.Def_CountingMatroid_Analysis_RankWeightQuadraticSignature
import Definitions.hex_9a.hex_a9.Def_CountingMatroid_Analysis_RankWeightSupportExchange
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_c6.hex_51.Def_CountingMatroid_Analysis_RelativeObservationBounds
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_7f.hex_8f.Def_CountingMatroid_Analysis_SlotBlockSignature
import Definitions.hex_d5.hex_78.Def_CountingMatroid_Analysis_SlotDemandPairing
import Definitions.hex_51.hex_56.Def_CountingMatroid_Analysis_SlotDemandRecursion
import Definitions.hex_6c.hex_0f.Def_CountingMatroid_Analysis_SlotTransportFlow
import Definitions.hex_f5.hex_ec.Def_CountingMatroid_Analysis_SquarefreeCoordinateHessian
import Definitions.hex_62.hex_59.Def_CountingMatroid_Analysis_StationaryMeanIdentities
import Definitions.hex_c6.hex_3c.Def_CountingMatroid_Analysis_ThreePairSignatureSchur
import Definitions.hex_5a.hex_16.Def_CountingMatroid_Analysis_TransversalClassPartition
import Definitions.hex_4e.hex_0d.Def_CountingMatroid_Analysis_TransversalEventMean
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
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
import Theorems.hex_6b.hex_01.Thm_CountingMatroid_Analysis_ConditionalDefectCoefficients_subset_respects_update
import Theorems.hex_3b.hex_c1.Thm_CountingMatroid_Analysis_ConditionalDefectCoefficients_transversal_total_pos
import Theorems.hex_37.hex_f9.Thm_CountingMatroid_Analysis_ConditionalVarianceTree_weighted_moment_expansion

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
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
namespace Arlib
end Arlib
namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.PairedRankValue
end CountingMatroid.Analysis.PairedRankValue
namespace CountingMatroid.Analysis.SignatureOrthogonalNonpositive
end CountingMatroid.Analysis.SignatureOrthogonalNonpositive
namespace CountingMatroid.Analysis.TypeMassLowerBounds
end CountingMatroid.Analysis.TypeMassLowerBounds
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
namespace CountingMatroid.Analysis.ExchangeProposalGeometry
end CountingMatroid.Analysis.ExchangeProposalGeometry
namespace CountingMatroid.Analysis.SlotLeafGeometry
end CountingMatroid.Analysis.SlotLeafGeometry
namespace CountingMatroid.Analysis.LeafExchangeProposal
end CountingMatroid.Analysis.LeafExchangeProposal
namespace CountingMatroid.Analysis.BalancedCliqueEnergy
end CountingMatroid.Analysis.BalancedCliqueEnergy
namespace CountingMatroid.Analysis.OnePairObservablePoincare
end CountingMatroid.Analysis.OnePairObservablePoincare
section


set_option autoImplicit false

/-!
Conditional transversal and defect totals for the operational rank weights.
The empty assignment recovers the existing partition sums. Positivity and
binary splitting below concern these finite sums; the quadratic signature
inequalities are separate mathematical obligations.
-/

namespace CountingMatroid.Analysis.ConditionalDefectCoefficients

open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.TransversalPartition





















/-- PAPER: main.tex:815-817
The two children at an unassigned pair partition the conditional
transversal total. -/
theorem transversal_total_split {n : ℕ} (r : ℕ)
    (o₁ o₂ : IndependenceOracle n) (q : ℚ) (σ : Assignment n)
    (k : Fin n) (hk : σ k = none) :
    transversalTotal r o₁ o₂ q (Function.update σ k (some false)) +
      transversalTotal r o₁ o₂ q (Function.update σ k (some true)) =
        transversalTotal r o₁ o₂ q σ := by
  classical
  unfold transversalTotal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  rw [subset_respects_update σ k hk false A, subset_respects_update σ k hk true A]
  by_cases hA : SubsetRespects σ A <;> by_cases hmem : k ∈ A <;> simp [hA, hmem]











end CountingMatroid.Analysis.ConditionalDefectCoefficients

end

section


set_option autoImplicit false

/-!
Finite binary variance-tree bookkeeping for partial transversal assignments.
The moment and energy identities are independent of coefficient extraction
and the slot-flow construction. They use the concrete conditional sums.
-/

namespace CountingMatroid.Analysis.ConditionalVarianceTree

open CountingMatroid.Model
open CountingMatroid.Analysis.ConditionalDefectCoefficients
open CountingMatroid.Analysis.ConditionalTransversalSplitTransport
open CountingMatroid.Analysis.TransversalPartition
open CountingMatroid.Analysis.ExchangeFlowEnergy



/-- INTERNAL: The real node weights sum to the already defined rational
conditional transversal total.
TEXLINE: main.tex:832-839 -/
theorem sum_node_weight {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (q : ℚ) (σ : Assignment n) :
    (∑ A, nodeWeight r o₁ o₂ q σ A) = (transversalTotal r o₁ o₂ q σ : ℝ) := by
  classical
  simp only [nodeWeight, transversalTotal, Rat.cast_sum, apply_ite, Rat.cast_zero]

/-- INTERNAL: Write the conditional mean as a weighted first moment.
TEXLINE: main.tex:832-839 -/
theorem conditional_mean_eq {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (q : ℚ) (σ : Assignment n) (H : PairedSet n → ℝ) :
    conditionalMean r o₁ o₂ q σ H =
      (∑ A, nodeWeight r o₁ o₂ q σ A * H (transversalState A)) /
        (transversalTotal r o₁ o₂ q σ : ℝ) := by
  classical
  unfold conditionalMean
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  dsimp only [nodeWeight]
  split_ifs <;> simp

/-- INTERNAL: Write the conditional moment using weights extended by zero.
TEXLINE: main.tex:832-839 -/
theorem conditional_moment_eq {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (q : ℚ) (σ : Assignment n) (H : PairedSet n → ℝ) :
    conditionalMoment r o₁ o₂ q σ H =
      ∑ A, nodeWeight r o₁ o₂ q σ A *
        (H (transversalState A) - conditionalMean r o₁ o₂ q σ H) ^ 2 := by
  classical
  unfold conditionalMoment
  apply Finset.sum_congr rfl
  intro A _
  dsimp only [nodeWeight]
  split_ifs <;> simp



/-- INTERNAL: The conditional second moment minus its squared first moment
is exactly the unnormalized variance at the node.
TEXLINE: main.tex:832-839 -/
theorem conditional_moment_expansion {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (q : ℚ) (hq : 0 < q) (σ : Assignment n) (H : PairedSet n → ℝ) :
    conditionalMoment r o₁ o₂ q σ H =
      (∑ A, nodeWeight r o₁ o₂ q σ A * H (transversalState A) ^ 2) -
        (∑ A, nodeWeight r o₁ o₂ q σ A * H (transversalState A)) ^ 2 /
          (transversalTotal r o₁ o₂ q σ : ℝ) := by
  rw [conditional_moment_eq, conditional_mean_eq]
  have hs : (0 : ℝ) < transversalTotal r o₁ o₂ q σ := by
    exact_mod_cast transversal_total_pos r o₁ o₂ q hq σ
  exact weighted_moment_expansion _ _ _ hs.ne' (sum_node_weight r o₁ o₂ q σ)

/-- INTERNAL: A node weight partitions pointwise over its two children.
TEXLINE: main.tex:832-839 -/
theorem node_weight_split {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (q : ℚ) (σ : Assignment n) (k : Fin n) (hk : σ k = none) (A : Finset (Fin n)) :
    nodeWeight r o₁ o₂ q (Function.update σ k (some false)) A +
      nodeWeight r o₁ o₂ q (Function.update σ k (some true)) A =
        nodeWeight r o₁ o₂ q σ A := by
  classical
  unfold nodeWeight
  rw [subset_respects_update σ k hk false A, subset_respects_update σ k hk true A]
  by_cases hA : SubsetRespects σ A <;> by_cases hmem : k ∈ A <;> simp [hA, hmem]

























end CountingMatroid.Analysis.ConditionalVarianceTree

end
set_option autoImplicit false

/-!
Finite binary variance-tree bookkeeping for partial transversal assignments.
The moment and energy identities are independent of coefficient extraction
and the slot-flow construction. They use the concrete conditional sums.
-/

namespace CountingMatroid.Analysis.ConditionalVarianceTree
end CountingMatroid.Analysis.ConditionalVarianceTree
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.ConditionalVarianceTree

open CountingMatroid.Model
open CountingMatroid.Analysis.ConditionalDefectCoefficients
open CountingMatroid.Analysis.ConditionalTransversalSplitTransport
open CountingMatroid.Analysis.TransversalPartition
open CountingMatroid.Analysis.ExchangeFlowEnergy

/-- PAPER: main.tex:832-834
Unnormalized binary variance decomposition at one conditioning node. -/
theorem solution {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (q : ℚ) (hq : 0 < q) (σ : Assignment n) (k : Fin n) (hk : σ k = none)
    (H : PairedSet n → ℝ) :
    conditionalMoment r o₁ o₂ q σ H =
      conditionalMoment r o₁ o₂ q (Function.update σ k (some false)) H +
      conditionalMoment r o₁ o₂ q (Function.update σ k (some true)) H +
      ((transversalTotal r o₁ o₂ q (Function.update σ k (some false)) : ℝ) *
        (transversalTotal r o₁ o₂ q (Function.update σ k (some true)) : ℝ) /
        (transversalTotal r o₁ o₂ q σ : ℝ)) *
      (conditionalMean r o₁ o₂ q (Function.update σ k (some false)) H -
        conditionalMean r o₁ o₂ q (Function.update σ k (some true)) H) ^ 2 := by
  classical
  let σ₀ := Function.update σ k (some false)
  let σ₁ := Function.update σ k (some true)
  let s₀ : ℝ := transversalTotal r o₁ o₂ q σ₀
  let s₁ : ℝ := transversalTotal r o₁ o₂ q σ₁
  let z : ℝ := transversalTotal r o₁ o₂ q σ
  let F := fun τ : Assignment n => ∑ A, nodeWeight r o₁ o₂ q τ A * H (transversalState A)
  let Q := fun τ : Assignment n => ∑ A, nodeWeight r o₁ o₂ q τ A * H (transversalState A) ^ 2
  have hs₀ : 0 < s₀ := by
    dsimp only [s₀]
    exact_mod_cast transversal_total_pos r o₁ o₂ q hq σ₀
  have hs₁ : 0 < s₁ := by
    dsimp only [s₁]
    exact_mod_cast transversal_total_pos r o₁ o₂ q hq σ₁
  have hsplit : s₀ + s₁ = z := by
    dsimp only [s₀, s₁, z, σ₀, σ₁]
    exact_mod_cast transversal_total_split r o₁ o₂ q σ k hk
  have hfirst : F σ₀ + F σ₁ = F σ := by
    simp only [F, σ₀, σ₁, ← Finset.sum_add_distrib, ← add_mul, node_weight_split r o₁ o₂ q σ k hk]
  have hsecond : Q σ₀ + Q σ₁ = Q σ := by
    simp only [Q, σ₀, σ₁, ← Finset.sum_add_distrib, ← add_mul, node_weight_split r o₁ o₂ q σ k hk]
  rw [conditional_moment_expansion r o₁ o₂ q hq σ H,
    conditional_moment_expansion r o₁ o₂ q hq σ₀ H,
    conditional_moment_expansion r o₁ o₂ q hq σ₁ H,
    conditional_mean_eq r o₁ o₂ q σ₀ H, conditional_mean_eq r o₁ o₂ q σ₁ H]
  change Q σ - F σ ^ 2 / z = Q σ₀ - F σ₀ ^ 2 / s₀ +
    (Q σ₁ - F σ₁ ^ 2 / s₁) + (s₀ * s₁ / z) * (F σ₀ / s₀ - F σ₁ / s₁) ^ 2
  rw [← hfirst, ← hsecond, ← hsplit]
  field_simp [hs₀.ne', hs₁.ne', (add_pos hs₀ hs₁).ne']
  ring
