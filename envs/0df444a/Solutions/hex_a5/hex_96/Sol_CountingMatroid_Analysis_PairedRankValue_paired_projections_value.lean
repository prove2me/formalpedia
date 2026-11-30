-- Prove2me | solution 1 for CountingMatroid.Analysis.PairedRankValue.paired_projections_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T14:50:13.333016+00:00
-- url     : https://prove2.me/submissions/2cb7ad60-94ff-4ed4-8173-acebc6ae9a60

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
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_b8.hex_d3.Def_CountingMatroid_Analysis_CubicTensorContraction
import Definitions.hex_d0.hex_d4.Def_CountingMatroid_Analysis_DefectPartitionQuadraticConstruction
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_b3.hex_06.Def_CountingMatroid_Analysis_InitialMultipliersGood
import Definitions.hex_87.hex_3b.Def_CountingMatroid_Analysis_LorentzianDirectionalSignature
import Definitions.hex_99.hex_5e.Def_CountingMatroid_Analysis_QuadraticNonpositiveHyperplane
import Definitions.hex_69.hex_fb.Def_CountingMatroid_Analysis_RankWeightQuadraticSignature
import Definitions.hex_9a.hex_a9.Def_CountingMatroid_Analysis_RankWeightSupportExchange
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_f5.hex_ec.Def_CountingMatroid_Analysis_SquarefreeCoordinateHessian
import Definitions.hex_c6.hex_3c.Def_CountingMatroid_Analysis_ThreePairSignatureSchur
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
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

namespace CountingMatroid.Analysis.PairedRankValue
end CountingMatroid.Analysis.PairedRankValue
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
set_option autoImplicit false

/-!
The value of the paired-rank program on an arbitrary paired set, expressed
through the two original matroid ranks. This evaluates the charged projection
scan as well as its two greedy scans, without introducing a rank oracle.
-/

namespace CountingMatroid.Analysis.PairedRankValue
end CountingMatroid.Analysis.PairedRankValue
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.PairedRankValue

open CountingMatroid.Model
open CountingMatroid.Model.Subroutines
open CountingMatroid.Analysis.DefectPartitionQuadraticExtraction

/-- INTERNAL: The paired projection scan on an arbitrary set computes its
x indices, the complement of its y indices, and its y cardinality.
TEXLINE: main.tex:270-280,1333-1346 -/
theorem solution {n : ℕ} (state : PairedSet n) :
    (pairedProjections state).val =
      (Finset.univ.filter (fun i => (i, false) ∈ state),
       Finset.univ.filter (fun i => (i, true) ∉ state),
       (Finset.univ.filter (fun i => (i, true) ∈ state)).card) := by
  classical
  let step : (Finset (Fin n) × Finset (Fin n) × ℕ) → Fin n →
      Arlib.Computation.Charged Operations.Op Operations.Cell
        (Finset (Fin n) × Finset (Fin n) × ℕ) := fun acc i => do
    let inX ← Operations.containsPaired state (i, false)
    let x ← if inX then Operations.insertElement acc.1 i else pure acc.1
    let inY ← Operations.containsPaired state (i, true)
    if inY then
      let ysize ← Operations.successor acc.2.2
      pure (x, acc.2.1, ysize)
    else
      let complementY ← Operations.insertElement acc.2.1 i
      pure (x, complementY, acc.2.2)
  have hstep (x y : Finset (Fin n)) (k : ℕ) (i : Fin n) :
      (step (x, y, k) i).val =
        (if (i, false) ∈ state then insert i x else x,
         if (i, true) ∈ state then y else insert i y,
         if (i, true) ∈ state then k + 1 else k) := by
    by_cases hx : (i, false) ∈ state <;> by_cases hy : (i, true) ∈ state <;>
      simp [step, Operations.containsPaired, Operations.insertElement,
        Operations.successor, hx, hy]
  have hfold (l : List (Fin n)) (x y : Finset (Fin n)) (k : ℕ) :
      (Arlib.Computation.Charged.foldl step l (x, y, k)).val =
        (x ∪ (l.filter (fun i => (i, false) ∈ state)).toFinset,
         y ∪ (l.filter (fun i => (i, true) ∉ state)).toFinset,
         k + (l.filter (fun i => (i, true) ∈ state)).length) := by
    induction l generalizing x y k with
    | nil => simp
    | cons i l ih =>
      rw [Arlib.Computation.Charged.val_foldl_cons, hstep]
      by_cases hx : (i, false) ∈ state <;> by_cases hy : (i, true) ∈ state <;>
        simp [hx, hy, ih, Finset.union_insert, Finset.insert_union,
          Nat.add_assoc, Nat.add_comm]
  change (Arlib.Computation.Charged.foldl step (List.finRange n)
    ((∅ : Finset (Fin n)), (∅ : Finset (Fin n)), 0)).val = _
  rw [hfold]
  have hf (p : Fin n → Prop) [DecidablePred p] :
      ((List.finRange n).filter p).toFinset = Finset.univ.filter p := by
    ext i
    simp
  have hlen : ((List.finRange n).filter (fun i => (i, true) ∈ state)).length =
      (Finset.univ.filter (fun i => (i, true) ∈ state)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), hf]
  simp only [Finset.empty_union, zero_add, hf, hlen]
