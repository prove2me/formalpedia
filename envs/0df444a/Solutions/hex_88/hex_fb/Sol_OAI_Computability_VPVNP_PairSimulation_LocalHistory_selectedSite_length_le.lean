-- Prove2me | solution 1 for OAI.Computability.VPVNP.PairSimulation.LocalHistory.selectedSite_length_le
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:36:28.730478+00:00
-- url     : https://prove2.me/submissions/c3b8b652-b6c0-4fd8-93f5-723155045c70

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_81.hex_88.Def_OAIQ684E012
import Definitions.hex_43.hex_b9.Def_OAIQ684E014

section
-- module Solutions.OAIQ684.VPVNP_Compression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating the wire energy estimate

Equation (7.4) of *VP and VNP differ over every field* follows from the
energy estimate for one block and the geometric decrease in the number of
positions. The bound below gives the constant multiplying the initial
position count explicitly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open scoped BigOperators

/-- With positive wire masses of total one, the energy controls total width. -/
theorem widthSum_le_sqrtEnergy {Wire : Type*} [Fintype Wire]
    (width mass : Wire → ℝ) (hpos : ∀ e, 0 < mass e) (htotal : ∑ e, mass e = 1) :
    ∑ e, width e ≤ Real.sqrt (∑ e, width e ^ 2 / mass e) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ width (fun i _ => hpos i)
  simpa only [htotal, div_one] using h

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and lane states of the compressor

A state retains the actual slots, their binary displacements and the width
of every individual wire. A substep specifies one such output per admitted
term of its local tensor identity. These types let Section 7.4 compose the
shrinking and degree-refresh identities even when the next topology depends
on all term choices made so far.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

variable {a b g n : ℕ}

namespace State

theorem energy_nonneg (X : State a g) : 0 ≤ X.energy := by unfold energy; positivity

theorem totalWidth_le_sqrt (X : State a g) : (X.totalWidth : ℝ) ≤ Real.sqrt X.energy := by
  let m := 1 / ((X.positions : ℝ) * (2 ^ a : ℕ))
  have hm : 0 < m := by dsimp [m]; positivity [X.positions_pos]
  have hsum : ∑ _e : (X.Base × Fin (2 ^ a)) × BitWord g, m = 1 := by
    have hc : Fintype.card ((X.Base × Fin (2 ^ a)) × BitWord g) = X.positions * 2 ^ a := by
      simp only [positions, Fintype.card_prod, Fintype.card_fin]
      ac_rfl
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_mul]
    exact mul_one_div_cancel (mul_pos (Nat.cast_pos.mpr X.positions_pos)
      (Nat.cast_pos.mpr (Nat.two_pow_pos a))).ne'
  simpa only [totalWidth, Nat.cast_sum, energy] using
    widthSum_le_sqrtEnergy (fun e => (X.width e : ℝ)) (fun _ => m) (fun _ => hm) hsum

end State

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing one fixed compression block

Section 7.4 chooses the number of shrinking steps before their output
degrees. The refresh multiplier depends only on the common expander bound,
the expander degree and the fixed initial degree. Each subsequent power of
two can therefore be chosen large enough to represent the four supply masses,
and the last one can be an order of the common expander family.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open SpectralGeometry

variable {k : Type*} [Field k]

namespace BlockSchedule

variable (S : BlockSchedule k)

theorem positionFactor_gt_two : 2 < S.positionFactor := by
  let i : Fin S.steps := ⟨0, S.steps_pos⟩
  apply (two_lt_packingFactor (S.degreeExponent i.castSucc)).trans_le
  exact Finset.single_le_prod' (fun j _ ↦ (two_lt_packingFactor (S.degreeExponent j.castSucc)).le.trans'
    (by decide : 1 ≤ 2)) (Finset.mem_univ i)

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionBlock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing one block of scheduled compression

The shrinking steps are composed in their chosen order. Each step retains
its execution tree for every branch of the preceding exact kernel. The final
refresh restores the initial degree. The procedure consumes the sum of the
scheduled lane lengths, divides the number of positions by their packing
product, and multiplies the leading energy coefficient by the quarter-bound
factor of Section 7.4.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {R : Type*} [CommSemiring R]

namespace BlockSchedule

variable {k : Type*} [Field k] (S : BlockSchedule k)

variable {R' : Type*} [CommSemiring R']

private theorem shrinkPrefix_error_congr (s : S.ShrinkProcedures R) (s' : S.ShrinkProcedures R')
    (hs : ∀ i, (s i).error = (s' i).error) (j : ℕ) (hj : j ≤ S.steps) :
    (S.shrinkPrefix s j hj).error = (S.shrinkPrefix s' j hj).error := by
  induction j with
  | zero =>
    rw [shrinkPrefix, shrinkPrefix]
    erw [Procedure.error_reindex]
  | succ j ih =>
    simp only [shrinkPrefix, Procedure.error_reindex, Procedure.seq, ih (Nat.le_of_succ_le hj), hs]

/-- When the constituent numerical bounds agree, the additive error of
the whole block agrees across coefficient rings and parameter assignments. -/
theorem assembleBlock_error_congr (s : S.ShrinkProcedures R) (s' : S.ShrinkProcedures R')
    (r : S.RefreshProcedure R) (r' : S.RefreshProcedure R')
    (hs : ∀ i, (s i).error = (s' i).error) (hr : r.error = r'.error) :
    (S.assembleBlock s r).error = (S.assembleBlock s' r').error := by
  unfold assembleBlock
  erw [Procedure.error_reindex, Procedure.error_reindex]
  simp only [Procedure.seq, Procedure.error_reindex, S.shrinkPrefix_error_congr s s' hs, hr]

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local histories of placed wire kernels

A term of (7.1) sends each complete old vertex to one new vertex. At a fixed
new vertex the recursive expansion visits precisely this placement fiber and
its local maps and fields. For a selected sequence of terms, Theorem 7.1 bounds
both the occurrence count and the largest field or individual map-entry degree
by exponentiating a constant per compressor block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open scoped Classical

variable {k : Type*} {N Y : Network}

theorem Term.pushHistorySize_le (t : Term k N) (rec : t.output.Site → SiteRecords)
    (previous : N.Site → ℕ) {M : ℕ} (hM : 1 ≤ M) (hp : ∀ u, previous u ≤ M)
    (v : t.output.Site) : t.pushHistorySize rec previous v ≤
      ((rec v).count + Fintype.card (t.Preimage v)) * M := by
  rw [Nat.add_mul]
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ hM)
  calc
    _ ≤ ∑ _ : t.Preimage v, M := Finset.sum_le_sum fun u _ => hp u.val
    _ = _ := by simp

namespace TermChain

theorem le_peak (chain : TermChain k N Y) (W : ℕ) : W ≤ chain.peak W := by
  cases chain with
  | done => exact le_rfl
  | more => exact le_max_left _ _

theorem allRecordsLe_of_peak (chain : TermChain k N Y) {W B : ℕ} (h : chain.peak W ≤ B) :
    chain.AllRecordsLe B := by
  induction chain generalizing W with
  | done => trivial
  | more t rec tail ih =>
    have ht : tail.peak (largest rec) ≤ B := (le_max_right _ _).trans h
    have hl (v : t.output.Site) : (rec v).largest ≤ B :=
      (Finset.le_sup (f := fun u => (rec u).largest) (Finset.mem_univ v)).trans
        ((tail.le_peak _).trans ht)
    exact ⟨fun v f => ((rec v).width_le_largest f).trans (hl v),
      fun v j => ((rec v).degree_le_largest j).trans (hl v), ih ht⟩

/-- Iteration bounds both the number of operations at each final site and the
largest field or single-entry degree reached anywhere on the selected branch. -/
theorem growth {C W M : ℕ} (chain : TermChain k N Y) (hC : 1 ≤ C)
    (hb : chain.Bounded C W) (initial : N.Site → ℕ) (hM : 1 ≤ M) (hi : ∀ u, initial u ≤ M) :
    (∀ v, chain.occurrences initial v ≤ C ^ chain.length * M) ∧
    chain.peak W + 1 ≤ C ^ chain.length * (W + 1) := by
  induction chain generalizing W M with
  | done => simp [occurrences, length, peak, hi]
  | more t rec tail ih =>
    obtain ⟨hc, hw, ht⟩ := hb
    have hcM : 1 ≤ C * M := Nat.mul_le_mul hC hM
    have hp (v : t.output.Site) : t.pushHistorySize rec initial v ≤ C * M :=
      (t.pushHistorySize_le rec initial hM hi v).trans (Nat.mul_le_mul_right _ (hc v))
    obtain ⟨hcount, hpeak⟩ := ih ht _ hcM hp
    constructor
    · intro v
      simpa only [occurrences, length, pow_succ, Nat.mul_assoc] using hcount v
    · simp only [peak, length, ← max_add_add_right, max_le_iff, pow_succ, Nat.mul_assoc]
      constructor
      · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos hC) hC) |>.trans_eq (Nat.mul_assoc ..)
      · exact hpeak.trans (Nat.mul_le_mul_left _ hw)

/-- A block with at most `s` elementary substeps costs a fixed factor `C^s`.
The constant in Theorem 7.1 is uniform in the number of blocks and the branch. -/
theorem blockGrowth {C W s T : ℕ} (chain : TermChain k N Y) (hC : 1 ≤ C)
    (hb : chain.Bounded C W) (hlen : chain.length ≤ s * T) :
    (∀ v, chain.occurrences (fun _ => 1) v ≤ (C ^ s) ^ T) ∧
      chain.peak W + 1 ≤ (C ^ s) ^ T * (W + 1) := by
  obtain ⟨hc, hw⟩ := chain.growth hC hb (fun _ => 1) (M := 1) le_rfl (fun _ => le_rfl)
  have hpow : C ^ chain.length ≤ (C ^ s) ^ T := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hC hlen
  exact ⟨fun v => (by simpa using hc v : _ ≤ C ^ chain.length).trans hpow,
    hw.trans (Nat.mul_le_mul_right _ hpow)⟩

end TermChain
end NetworkKernel

namespace Compression

open NetworkKernel
open scoped Classical

variable {a b g n : ℕ}

variable {R : Type*} [CommSemiring R] {X : State a g}

namespace StateExecution

omit [CommSemiring R] in
private theorem chain_input_mono {N Y : Network} (chain : TermChain R N Y) {C W W' : ℕ}
    (h : chain.Bounded C W) (hle : W ≤ W') : chain.Bounded C W' := by
  cases chain with
  | done => trivial
  | more t rec tail =>
    exact ⟨h.1, h.2.1.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hle)), h.2.2⟩

omit [CommSemiring R] in
private theorem cast_bounded {N Y Z : Network} (h : N = Y) (chain : TermChain R Y Z) {C W : ℕ}
    (hb : chain.Bounded C W) : (h.symm ▸ chain : TermChain R N Z).Bounded C W := by
  cases h
  exact hb

theorem termChain_bounded (E : StateExecution R b n X) (rec : E.Records) {C : ℕ}
    (hb : E.Bounded C rec) (z : E.Choices) : (E.termChain rec z).Bounded C X.maxWireWidth := by
  induction E with
  | done => trivial
  | more p tail ih =>
    obtain ⟨hpass, htail⟩ := hb
    obtain ⟨hc, hw, hnext⟩ := hpass z.1
    exact ⟨hc, hw, cast_bounded (p.output_eq z.1) _
      (chain_input_mono _ (ih z.1 (rec.2 z.1) (htail z.1) z.2) hnext)⟩

omit [CommSemiring R] in
private theorem cast_peak {N Y Z : Network} (h : N = Y) (chain : TermChain R Y Z) (W : ℕ) :
    (h.symm ▸ chain : TermChain R N Z).peak W = chain.peak W := by cases h; rfl

/-- The maximum actual final arc width is among the quantities controlled by
this branch's peak, even when the terminal layout depends on all earlier choices. -/
theorem final_maxWireWidth_le_peak (E : StateExecution R b n X) (rec : E.Records) {C W : ℕ}
    (hb : E.Bounded C rec) (hw : X.maxWireWidth ≤ W) (z : E.Choices) :
    (E.finalState z).maxWireWidth ≤ (E.termChain rec z).peak W := by
  induction E generalizing W with
  | done => exact hw
  | more p tail ih =>
    have hh := ih z.1 (rec.2 z.1) (hb.2 z.1) (hb.1 z.1).2.2 z.2
    change _ ≤ max W (((p.output_eq z.1).symm ▸ (tail z.1).termChain (rec.2 z.1) z.2 :
      TermChain R (p.step.term z.1).output _).peak (TermChain.largest (rec.1 z.1)))
    rw [cast_peak (p.output_eq z.1)]
    exact hh.trans (le_max_right _ _)

/-- Theorem 7.1's local growth conclusion for a chosen branch of an execution
of `T` blocks, each containing at most `s` substeps with bounded local records. -/
theorem localHistory_bounds (E : StateExecution R b n X) (rec : E.Records) {C s T : ℕ}
    (hC : 1 ≤ C) (hb : E.Bounded C rec) (z : E.Choices)
    (hlen : (E.termChain rec z).length ≤ s * T) :
    (∀ v, (E.termChain rec z).occurrences (fun _ => 1) v ≤ (C ^ s) ^ T) ∧
    (E.termChain rec z).peak X.maxWireWidth + 1 ≤ (C ^ s) ^ T * (X.maxWireWidth + 1) :=
  (E.termChain rec z).blockGrowth hC (E.termChain_bounded rec hb z) hlen

end StateExecution
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionPowers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.Procedure.error_reindex _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Repeating an exact compressor block

Theorem 7.1 of *VP and VNP differ over every field* repeats the same block
along every branch of its tensor expansion. For the energy estimate (7.4),
adding a fixed multiple of the squared position count to the energy makes
this quantity contract by a factor of four at each block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Procedure

variable {R : Type*} [CommSemiring R] {a k κ : ℕ} {μ : ℝ} (P : Procedure R a a k κ μ)

/-- Every final branch has the exact position count after `T` blocks. -/
theorem repeat_positions (g T n : ℕ) (h : n = T * k + g) (X : State a n) :
    ∀ z, X.positions = κ ^ T * ((P.repeatExecution g T n h X).finalState z).positions := by
  induction T generalizing n with
  | zero =>
    intro z
    exact (Procedure.id R a).positions g n (by simpa using h) X z
  | succ t ih =>
    let E := P.run (t * k + g) n (by rw [h, Nat.succ_mul]; omega) X
    exact E.forall_final_bind
      (fun z => P.repeatExecution g t (t * k + g) rfl (E.finalState z))
      (fun Y => X.positions = κ ^ (t + 1) * Y.positions) fun z y => by
        rw [P.positions _ _ _ X z, ih _ rfl (E.finalState z) y, pow_succ', Nat.mul_assoc]

private theorem denominator_pos (hκ : 2 < κ) : 0 < 1 - 4 / (κ : ℝ) ^ 2 := by
  have h : (2 : ℝ) < κ := by exact_mod_cast hκ
  have hsq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg κ)).mpr h
  apply sub_pos.mpr
  apply (div_lt_iff₀ (sq_pos_of_pos (by positivity : (0 : ℝ) < κ))).mpr
  linarith only [hsq]

theorem potentialWeight_nonneg (hκ : 2 < κ) : 0 ≤ P.potentialWeight :=
  div_nonneg (mul_nonneg (by norm_num) P.error_nonneg) (denominator_pos hκ).le

private theorem balance (hκ : 2 < κ) :
    P.potentialWeight * ((κ : ℝ) ^ 2 - 4) = 4 * P.error * (κ : ℝ) ^ 2 := by
  have hpos : (0 : ℝ) < κ := by exact_mod_cast P.divisor_pos
  have h := div_mul_cancel₀ (4 * P.error) (denominator_pos hκ).ne'
  change P.potentialWeight * (1 - 4 / (κ : ℝ) ^ 2) = 4 * P.error at h
  rw [← h, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne')]

/-- A single block contracts the energy plus the squared-position correction. -/
theorem potential_step (hκ : 2 < κ) (hμ : μ ≤ 1 / 4) (g n : ℕ) (h : n = k + g)
    (X : State a n) (z : (P.run g n h X).Choices) :
    let Y := (P.run g n h X).finalState z
    4 * (Y.energy + P.potentialWeight * (Y.positions : ℝ) ^ 2) ≤
      X.energy + P.potentialWeight * (X.positions : ℝ) ^ 2 := by
  let Y := (P.run g n h X).finalState z
  have hpos : (X.positions : ℝ) = (κ : ℝ) * Y.positions := by exact_mod_cast P.positions g n h X z
  have hen : Y.energy ≤ μ * X.energy + P.error * (X.positions : ℝ) ^ 2 := P.energy g n h X z
  have hcoeff := mul_le_mul_of_nonneg_right hμ X.energy_nonneg
  change 4 * (Y.energy + P.potentialWeight * (Y.positions : ℝ) ^ 2) ≤ _
  rw [hpos] at hen ⊢
  have hbal := congrArg (fun c : ℝ => c * (Y.positions : ℝ) ^ 2) (P.balance hκ)
  nlinarith only [hcoeff, hen, hbal]

/-- The scaled contracting quantity along the actual branch-dependent execution. -/
theorem repeat_scaled_potential (hκ : 2 < κ) (hμ : μ ≤ 1 / 4) (g T n : ℕ) (h : n = T * k + g)
    (X : State a n) : ∀ z, let Y := (P.repeatExecution g T n h X).finalState z
      (4 : ℝ) ^ T * (Y.energy + P.potentialWeight * (Y.positions : ℝ) ^ 2) ≤
        X.energy + P.potentialWeight * (X.positions : ℝ) ^ 2 := by
  induction T generalizing n with
  | zero =>
    intro z
    let E := (Procedure.id R a).run g n (by simpa using h) X
    have hc : X.positions = (E.finalState z).positions := by
      simpa only [one_mul] using (Procedure.id R a).positions g n (by simpa using h) X z
    have he : (E.finalState z).energy ≤ X.energy := by
      have he := (Procedure.id R a).energy g n (by simpa using h) X z
      change (E.finalState z).energy ≤ 1 * X.energy + 0 * (X.positions : ℝ) ^ 2 at he
      simpa only [one_mul, zero_mul, add_zero] using he
    change (4 : ℝ) ^ 0 * ((E.finalState z).energy +
      P.potentialWeight * ((E.finalState z).positions : ℝ) ^ 2) ≤ _
    rw [pow_zero, one_mul, ← hc]
    exact add_le_add he le_rfl
  | succ t ih =>
    let E := P.run (t * k + g) n (by rw [h, Nat.succ_mul]; omega) X
    exact E.forall_final_bind
      (fun z => P.repeatExecution g t (t * k + g) rfl (E.finalState z))
      (fun Y => (4 : ℝ) ^ (t + 1) * (Y.energy + P.potentialWeight * (Y.positions : ℝ) ^ 2) ≤
        X.energy + P.potentialWeight * (X.positions : ℝ) ^ 2) fun z y => by
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih _ rfl (E.finalState z) y) (by norm_num)).trans
          (P.potential_step hκ hμ _ _ _ X z)

/-- Equation (7.4), with the coefficient of the initial position count given
explicitly. The first inequality controls all final shared wire fields. -/
theorem repeat_totalWidth_le (hκ : 2 < κ) (hμ : μ ≤ 1 / 4) (g T n : ℕ) (h : n = T * k + g)
    (X : State a n) (z : (P.repeatExecution g T n h X).Choices) :
    let Y := (P.repeatExecution g T n h X).finalState z
    (Y.totalWidth : ℝ) ≤ √Y.energy ∧
      √Y.energy ≤ (√X.energy + √P.potentialWeight * X.positions) / (2 : ℝ) ^ T := by
  let Y := (P.repeatExecution g T n h X).finalState z
  refine ⟨Y.totalWidth_le_sqrt, ?_⟩
  have hstep := P.repeat_scaled_potential hκ hμ g T n h X z
  have hB := P.potentialWeight_nonneg hκ
  have hscale : (4 : ℝ) ^ T * Y.energy ≤ X.energy + P.potentialWeight * (X.positions : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hB (sq_nonneg _)))
      (by positivity : 0 ≤ (4 : ℝ) ^ T)).trans hstep
  have hsq : ((2 : ℝ) ^ T) ^ 2 = 4 ^ T := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ T)).mpr
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))).mp
  rw [mul_pow, Real.sq_sqrt Y.energy_nonneg, hsq, add_sq, mul_pow,
    Real.sq_sqrt X.energy_nonneg, Real.sq_sqrt hB]
  linarith only [hscale, mul_nonneg (Real.sqrt_nonneg X.energy)
    (mul_nonneg (Real.sqrt_nonneg P.potentialWeight) (Nat.cast_nonneg X.positions))]

/-- Position count and final wire bound for every term, starting with any
number of lanes that suffices for the chosen repetition count. -/
theorem repeatWithLanes_bounds (hκ : 2 < κ) (hμ : μ ≤ 1 / 4) (T n : ℕ) (h : T * k ≤ n)
    (X : State a n) (z : (P.repeatWithLanes T n h X).Choices) :
    let Y := (P.repeatWithLanes T n h X).finalState z
    X.positions = κ ^ T * Y.positions ∧ (Y.totalWidth : ℝ) ≤ √Y.energy ∧
      √Y.energy ≤ (√X.energy + √P.potentialWeight * X.positions) / (2 : ℝ) ^ T :=
  ⟨P.repeat_positions _ _ _ _ X z, P.repeat_totalWidth_le hκ hμ _ _ _ _ X z⟩

end Compression.Procedure

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionPowerHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local records throughout a repeated compressor block

The term chosen in each substep determines the network for the next substep.
Append the actual local records along this branch-dependent execution. The
fixed per-block bound on substeps then gives the exponential bounds on local
field lengths and occurrences in Theorem 7.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Procedure

variable {R : Type*} [CommSemiring R] {a k κ C s : ℕ} {μ : ℝ} {P : Procedure R a a k κ μ}

/-- Every local expansion has bounded occurrence count and peak field width
with one uniform constant `C^s` per whole block. -/
theorem repeat_history_growth (B : P.RecordBounds C s) (hC : 1 ≤ C) (g T n : ℕ)
    (h : n = T * k + g) (X : State a n) (z : (P.repeatExecution g T n h X).Choices) :
    let E := P.repeatExecution g T n h X
    let chain := E.termChain (repeatRecords B g T n h X) z
    (∀ v, chain.occurrences (fun _ => 1) v ≤ (C ^ s) ^ T) ∧
      chain.peak X.maxWireWidth + 1 ≤ (C ^ s) ^ T * (X.maxWireWidth + 1) := by
  obtain ⟨hb, hl⟩ := repeat_recordBounds B g T n h X
  exact (P.repeatExecution g T n h X).localHistory_bounds _ hC hb z (hl z)

/-- Every intermediate field width, individual map degree, and final wire width
obeys the same estimate. Enlarging the coefficient to at least two gives the
constant convention of Theorem 7.1. -/
theorem repeatWithLanes_history_bounds (B : P.RecordBounds C s) (hC : 1 ≤ C) (T n : ℕ)
    (h : T * k ≤ n) (X : State a n) (z : (P.repeatWithLanes T n h X).Choices) :
    let E := P.repeatWithLanes T n h X
    let records := repeatRecords B (n - T * k) T n (Nat.add_sub_of_le h).symm X
    let chain := E.termChain records z
    let C₂ := max 2 (C ^ s)
    (∀ v, chain.occurrences (fun _ => 1) v ≤ C₂ ^ T) ∧
      chain.AllRecordsLe (C₂ ^ T * (X.maxWireWidth + 1)) ∧
      (E.finalState z).maxWireWidth ≤ C₂ ^ T * (X.maxWireWidth + 1) := by
  let eqn := (Nat.add_sub_of_le h).symm
  let E := P.repeatWithLanes T n h X
  let records := repeatRecords B (n - T * k) T n eqn X
  let chain := E.termChain records z
  have hg := repeat_history_growth B hC (n - T * k) T n eqn X z
  have hpow := Nat.pow_le_pow_left (le_max_right 2 (C ^ s)) T
  have hpeak : chain.peak X.maxWireWidth ≤ max 2 (C ^ s) ^ T * (X.maxWireWidth + 1) :=
    (Nat.le_succ _).trans (hg.2.trans (Nat.mul_le_mul_right _ hpow))
  have hb := (repeat_recordBounds B (n - T * k) T n eqn X).1
  exact ⟨fun v => (hg.1 v).trans hpow, chain.allRecordsLe_of_peak hpeak,
    (E.final_maxWireWidth_le_peak records hb le_rfl z).trans hpeak⟩

end Compression.Procedure

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_IteratedCompression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated compression with a fixed system of wire identities

Theorem 7.1 of *VP and VNP differ over every field*. The expansion here uses
the packed six-party substeps and the port refresh on the actual lifted
slots. Its finite templates, degree schedule, number of lane coordinates
per block, energy allowance, and per-vertex history bound are fixed before
choosing a network or the number of blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

namespace BlockSchedule.Templates

open MotifConversion

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

/-- The additive energy error is the same in every ring realizing the templates. -/
theorem procedure_error_eq {R' : Type*} [CommRing R'] (f' : B.Entry → R') (hf' : B.IsSolution f') :
    (B.procedure f hf).error = (B.procedure f' hf').error :=
  S.assembleBlock_error_congr (B.shrinkProcedure f hf) (B.shrinkProcedure f' hf')
    (B.refreshProcedure f hf) (B.refreshProcedure f' hf')
    (fun i => (B.shrinkProcedure_error f hf i).trans (B.shrinkProcedure_error f' hf' i).symm)
    ((B.refreshProcedure_error f hf).trans (B.refreshProcedure_error f' hf').symm)

/-- Every branch restores the base degree, satisfies the shared-width saving
(7.4), and keeps all intermediate fields, individual map-entry degrees and
recursive vertex expansions within the stated exponential-in-block bounds. -/
theorem branch_bounds {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n)
    (X : State (S.degreeExponent 0) n) (z : (B.execute f hf T h X).Choices) :
    let E := B.execute f hf T h X
    let Y := E.finalState z
    let chain := E.termChain (B.records f hf T h X) z
    X.positions = S.positionFactor ^ T * Y.positions ∧
      (Y.totalWidth : ℝ) ≤ Real.sqrt Y.energy ∧
      Real.sqrt Y.energy ≤ (Real.sqrt X.energy + B.widthAllowance * X.positions) / (2 : ℝ)^T ∧
      (∀ v, chain.occurrences (fun _ => 1) v ≤ B.growthConstant ^ T) ∧
      chain.AllRecordsLe (B.growthConstant ^ T * (X.maxWireWidth + 1)) ∧
      Y.maxWireWidth ≤ B.growthConstant ^ T * (X.maxWireWidth + 1) := by
  have hc := (B.procedure f hf).repeatWithLanes_bounds S.positionFactor_gt_two S.quarter T n h X z
  obtain ⟨hpos, hwidth, henergy⟩ := hc
  have heq : Real.sqrt (B.procedure f hf).potentialWeight = B.widthAllowance := by
    unfold widthAllowance Procedure.potentialWeight
    rw [B.procedure_error_eq f hf B.exists_solution.choose B.exists_solution.choose_spec]
  rw [heq] at henergy
  exact ⟨hpos, hwidth, henergy, Procedure.repeatWithLanes_history_bounds (B.recordBounds f hf)
    (le_max_left 1 _) T n h X z⟩

end BlockSchedule.Templates

open SpectralGeometry

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary paths through a local compression history

Section 13 reads the old half-indices of each child once, then uses the same
arguments in the local map tests and the child's expansion. An absorbed
supply field is owned by one site and has just one code even if several map
arguments read it. These readers operate on a shared suffix of a binary
stream, so the encoding of a site can be followed immediately by its siblings.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open CompressorRecords NetworkKernel
open scoped Classical

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

theorem pushReader_length {N : Network} (t : Term A N) (o : LocalOrder t)
    (payload : ∀ e, ChoiceReader (N.Payload e))
    (F : Factors A N) (W : ∀ u b, MonomialWitness κ (F u b))
    (child : ∀ u b, ChoiceReader (W u b).Choice)
    (K : ∀ v a z, MonomialWitness κ (t.kernel v a z))
    (kernel : ∀ v a z, ChoiceReader (K v a z).Choice) (v : t.output.Site) (z : t.output.Half v)
    (p : (t.pushWitness F W K v z).Choice) :
    let x := t.pushChoice F W K v z p
    ((pushReader t o payload F W child K kernel v z).encode p).length =
      (∑ u : t.Preimage v, ((half N u.val (o.outgoing u.val) (o.incoming u.val) payload).encode
        (x.1 u.val u.prop)).length) + (((kernel v x.1 z).encode x.2.2).length +
      ∑ u : t.Preimage v, ((child u.val (x.1 u.val u.prop)).encode (x.2.1 u)).length) := by
  change List.length ((_ : List Bool) ++ (_ ++ _)) = _
  simp only [List.length_append]
  let x := t.pushChoice F W K v z p
  exact congrArg₂ (· + ·) (fiber_length t.place v (o.children v)
    (fun u => half N u (o.outgoing u) (o.incoming u) payload) x.1) (congrArg (_ + ·)
      ((o.children v).reader_length (fun u => child u.val (x.1 u.val u.prop)) x.2.1))

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationKernels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary readers at the two compression kernels

The shrinking kernel reads a separate word for each locally absorbed edge
and traverses all six-party entries resident at the site. The degree refresh
tests its diagonal segments and evaluates a single entry. The fixed motif
evaluator produces the ordered list of parameter names even before scalar
specialization.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords MotifGrid MotifBlocks MotifConversion MotifDemandPadding MotifSelector

section Shrink

open Compression Compression.PackingData Compression.ShrinkMotif WireTensor
open scoped Classical

variable {V H Tag L : Type}
  {d c d' pad : ℕ}
  [AddCommGroup H]
  [AddCommGroup Tag]
  [AddCommGroup L]
  [Fintype V]
  [Fintype H]
  [Fintype Tag]
  [Fintype L]
  [DecidableEq V]
  [DecidableEq Tag]
  [DecidableEq L]
  (P : PackingData V H Tag L d c)
  (hc : 2 ≤ c)
  (hd : 0 < d)
  (number : P.BundleNumbering)
  (order : P.ThickNumbering)
  (w : Arc V H Tag L d c → ℕ)
  {next : Equiv.Perm (V × Tag)}
  {k R : Type*}
  [_root_.Field k]
  [CommRing R]
  {H' δ : ℝ}
  (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
  (κ : (parameterData B).Entry → R)
  (hκ : (parameterData B).IsSolution κ)
  (ready : Ready d c d' δ)
  (I : ∀ l : Bool, P.ShrinkIndex l (subdivisions d c d') next d' pad)
  (s : ∀ m, P.ShrinkChoice number w B m)

/-- The local matrix checks consume no private bits. The only guessed bits
of the shrinking kernel are the absorbed words, each at its declared width. -/
theorem shrinkReader_length
    (owners : ∀ v, Order {e // v = P.shrinkInternalOwner (P.shrinkTermLayout B number w s) e})
    (maps : ∀ v, Order {p : P.Motif × Fin 6 // P.shrinkPartySite (P.shrinkTermLayout B number w s) p.1 p.2 = v})
    (v a z) (x : (P.shrinkKernelWitness hc hd number order w B κ hκ ready I s v a z).Choice) :
    ((shrinkReader P hc hd number order w B κ hκ ready I s owners maps v a z).encode x).length =
      ∑ e : {e // v = P.shrinkInternalOwner (P.shrinkTermLayout B number w s) e},
        P.shrinkSupplyWidths number w B e.1.1 (s e.1.1) (!(P.shrinkTermLayout B number w s),e.1.2) := by
  unfold shrinkReader layoutReader
  change List.length ((_ : List Bool) ++ _) = _
  rw [List.length_append]
  erw [fiber_length, Order.reader_length]
  simp only [motifEntryReader, listedEntryReader_length, Finset.sum_const_zero, Nat.add_zero,
    ChoiceReader.bounded, PrimedCounter.digits, BurstRAM.length_wordBits]
  congr 1

end Shrink

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistoryBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the binary stream at a final vertex

Only locally summed fields contribute bits at an internal history node.
The other bits belong to the placement-fiber children. This gives the
same recursion as the occurrence count in Theorem 7.1, with the maximum
per-record or initial-validator bit length as its multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords Compression
open scoped Classical

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A} {N Y : Network}

theorem TermParsers.push_bound {t : Term A N} (r : TermParsers κ t) (rec : t.output.Site → SiteRecords)
    (cov : r.Covered rec) (P : SiteParsers κ N) (count : N.Site → ℕ) (B : ℕ)
    (hfield : ∀ v f, (rec v).width f ≤ B)
    (hP : ∀ u b p, ((P.read u b).encode p).length ≤ count u * B)
    (v : t.output.Site) (z : t.output.Half v) (p : ((r.push P).witnesses v z).Choice) :
    (((r.push P).read v z).encode p).length ≤ t.pushHistorySize rec count v * B := by
  let x := t.pushChoice P.factors P.witnesses r.witness v z p
  have he := pushReader_length t r.order r.payload P.factors P.witnesses P.read r.witness r.read v z p
  dsimp only at he
  erw [he, ← Nat.add_assoc]
  change r.ownBits v x.1 z x.2.2 + _ ≤ _
  rw [Term.pushHistorySize, Nat.add_mul, Finset.sum_mul]
  apply Nat.add_le_add
  · refine (cov v x.1 z x.2.2).trans ?_
    calc
      _ ≤ ∑ _ : (rec v).Field, B := Finset.sum_le_sum fun f _ => hfield v f
      _ = Fintype.card (rec v).Field * B := by simp
      _ ≤ (rec v).count * B := Nat.mul_le_mul_right _ (by unfold SiteRecords.count; omega)
  · exact Finset.sum_le_sum fun u _ => hP u.val _ _

section Slots

variable {a b g n : ℕ} (X : State a g)

/-- The common slot-record constructor charges each old half and all
absorbed-word bits to genuine fields of the new site. -/
theorem statePass_covered (pass : StatePass A X b n) (extra : pass.Records) (i : pass.step.Choice)
    (r : TermParsers κ (pass.step.term i)) (hpayload : r.payload = statePayload X)
    (hkernel : ∀ v a z p, ((r.read v a z).encode p).length ≤ ∑ f, (extra i v).width f) :
    r.Covered (pass.slotRecords extra i) := by
  intro v a z p
  rw [TermParsers.ownBits, hpayload]
  simp_rw [stateHalf_length]
  unfold StatePass.slotRecords
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  have h := hkernel v a z p
  omega

end Slots

/-- A vertex's binary choices are bounded by its recursive history size
times the largest allowance for one field or initial validator. -/
theorem finalParsers_bound (c : TermChain A N Y) (r : ChainParsers κ c) (cov : Covered c r)
    (P : SiteParsers κ N) (count : N.Site → ℕ) (B : ℕ) (hb : c.AllRecordsLe B)
    (hP : ∀ u b p, ((P.read u b).encode p).length ≤ count u * B) :
    ∀ v z p, (((finalParsers c r P).read v z).encode p).length ≤ c.occurrences count v * B := by
  induction c with
  | done => exact hP
  | more t rec tail ih =>
    exact ih r.2 cov.2 (r.1.push P) (t.pushHistorySize rec count) hb.2.2
      (r.1.push_bound rec cov.1 P count B hb.1 hP)

section ShrinkState

open State MotifBlocks MotifGrid MotifConversion PackingData ShrinkMotif

variable {a b g : ℕ}
  {δ factor : ℝ}
  (X : State a (packingLaneBits a g))
  {k : Type*}
  [_root_.Field k]
  (B : FixedBlock k demandSource demandTarget supply
    (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
  {R : Type*}
  [CommRing R]
  (κ : (parameterData B).Entry → R)
  (hκ : (parameterData B).IsSolution κ)
  (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ)
  (s : X.ShrinkSelection B)

variable (owners : ∀ v, Order {e // v = X.packingData.shrinkInternalOwner
    (X.packingData.shrinkTermLayout B X.shrinkNumber X.packingWidth s) e})
  (maps : ∀ v, Order {p : X.packingData.Motif × Fin 6 // X.packingData.shrinkPartySite
    (X.packingData.shrinkTermLayout B X.shrinkNumber X.packingWidth s) p.1 p.2 = v})
  (children : ∀ v, Order (((X.shrinkStatePass B κ hκ ready).step.term s).Preimage v))

set_option maxHeartbeats 1200000 in
/-- The concrete kernel's word choices are included in the original
shrinking-site descriptor used in the proof of Theorem 7.1. -/
theorem shrinkStateParsers_covered :
    (shrinkStateParsers X B κ hκ ready s owners maps children).Covered
      ((X.shrinkStatePass B κ hκ ready).slotRecords (X.shrinkExtraRecords B κ hκ ready) s) := by
  apply statePass_covered X (X.shrinkStatePass B κ hκ ready) (X.shrinkExtraRecords B κ hκ ready) s _ rfl
  intro v a z x
  have he := shrinkReader_length X.packingData (two_le_packingColors _) (Nat.two_pow_pos _)
    X.shrinkNumber X.shrinkOrder X.packingWidth B κ hκ ready (X.shrinkStateIndex ready)
    s owners maps v _ _ x
  apply he.le.trans
  unfold State.shrinkExtraRecords PackingData.shrinkSiteRecords
  simp only [Fintype.sum_sum_type]
  refine (le_of_eq ?_).trans (Nat.le_add_right _ _)
  let owner := X.packingData.shrinkInternalOwner
    (X.packingData.shrinkTermLayout B X.shrinkNumber X.packingWidth s)
  let equiv : {e // v = owner e} ≃ {e // owner e = v} :=
    Equiv.subtypeEquivRight fun _ => eq_comm
  let f (e : X.packingData.Motif × Fin 4) := X.packingData.shrinkSupplyWidths X.shrinkNumber X.packingWidth B
    e.1 (s e.1) (!(X.packingData.shrinkTermLayout B X.shrinkNumber X.packingWidth s),e.2)
  convert! Fintype.sum_equiv equiv (fun i => f i.val) (fun i => f i.val) (fun _ => rfl) using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext j
  simp

end ShrinkState

section RefreshState

open Refresh DegreeRefresh MotifConversion SpectralGeometry

variable {a g a₀ dH : ℕ}
  {k : Type*}
  [_root_.Field k]
  {K K' : ℝ}
  (X : State a (a + g))
  (P : RegularArcGraph (Fin (2 ^ a)) dH)
  (hdH : 0 < dH)
  (hconn : (arcSupportGraph P.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply P hdH hconn) (2 ^ a₀) K K')
  (hD : 1 < 2 ^ a)
  (hd : dH + 1 ≤ 2 ^ a₀)
  {R : Type*}
  [CommRing R]
  (κ : (parameterData F).Entry → R)
  (hκ : (parameterData F).IsSolution κ)
  (c : DyadicRefreshChoice X P hdH hconn F)

variable (children : ∀ v, Order (((dyadicRefreshPass X P hdH hconn F hD hd κ hκ).step.term c).Preimage v))

set_option maxHeartbeats 1200000 in
/-- Its kernel is a deterministic entry check. Only the placed old halves
contribute private wire guesses, all covered by the slot records. -/
theorem refreshStateParsers_covered :
    (refreshStateParsers X P hdH hconn F hD hd κ hκ c children).Covered
      ((dyadicRefreshPass X P hdH hconn F hD hd κ hκ).slotRecords (refreshLocalRecords X P hdH hconn F hD hd κ hκ) c) := by
  apply statePass_covered X (dyadicRefreshPass X P hdH hconn F hD hd κ hκ) _ c _ rfl
  intro v old new p
  have h := listedEntryReader_length κ _ _ (refreshNames_spec (splitSlots X) (bitWordFinEquiv a)
    (splitWidths X) P hdH hconn F hD hd c v _ _) p
  exact h.le.trans (Nat.zero_le _)

end RefreshState
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationAssemblyBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Per-vertex bit bounds on the actual repeated compressor

The field records of Theorem 7.1 cover each choice read below a selected
vertex. Joining two procedures and repeating a block preserve this
coverage at every selected term. This bounds the private binary string
at each final site, including independent old half-arc guesses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression NetworkKernel CompressorRecords
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

private theorem castCovered {N Y Z : Network} (e : N = Y) (c : TermChain R N Z) (r : ChainParsers κ c)
    (h : Covered c r) : Covered (e ▸ c) (castParsers e c r) := by cases e; exact h

theorem branchParsers_covered {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses κ) (r : ExecutionReaders E W) (rec : E.Records) (h : ExecutionCovered E W r rec) (z : E.Choices) :
    Covered (E.termChain rec z) (branchParsers E W r rec z) := by
  induction E with
  | done => trivial
  | more p tail ih =>
    exact ⟨h.1 z.1, castCovered (p.output_eq z.1).symm _ _ (ih z.1 _ _ _ (h.2 z.1) z.2)⟩

theorem bindCovered {b' n' a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (W : E.MapWitnesses κ) (V : ∀ z, (f z).MapWitnesses κ)
    (r : ExecutionReaders E W) (s : ∀ z, ExecutionReaders (f z) (V z))
    (u : E.Records) (v : ∀ z, (f z).Records) (hu : ExecutionCovered E W r u)
    (hv : ∀ z, ExecutionCovered (f z) (V z) (s z) (v z)) :
    ExecutionCovered (E.bind f) _ (bindReaders E f W V r s) (E.bindRecords f u v) := by
  induction E with
  | done X => exact hv ()
  | more p tail ih => exact ⟨hu.1, fun i => ih i _ (W.2 i) _ (r.2 i) _ (u.2 i) _ (hu.2 i) (fun z => hv ⟨i,z⟩)⟩

variable {a b l d C m : ℕ} {μ : ℝ}

namespace ProcedureCovered

theorem id (a C : ℕ) (κ : L → R) :
    ProcedureCovered (ProcedureReaders.id a κ) (Procedure.RecordBounds.id R a C) := by
  intro g n h X
  have hn := h.trans (Nat.zero_add g)
  subst g
  trivial

theorem ofPass {A : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) (hA : 0 ≤ A)
    (f : ∀ g (X : State a (l + g)), StatePass R X b g)
    (hc : ∀ g X (i : (f g X).step.Choice), X.positions = d * ((f g X).next i).positions)
    (he : ∀ g X (i : (f g X).step.Choice),
      ((f g X).next i).energy ≤ μ * X.energy + A * (X.positions : ℝ) ^ 2)
    (W : ∀ g X, (f g X).MapWitnesses κ) (r : ∀ g X, PassReaders (f g X) (W g X))
    (rec : ∀ g X, (f g X).Records) (hb : ∀ g X, (f g X).Bounded (rec g X) C)
    (hcov : ∀ g X i, ((r g X).termParsers i).Covered (rec g X i)) :
    ProcedureCovered (ProcedureReaders.ofPass hd hμ hA f hc he W r)
      (Procedure.RecordBounds.ofPass hd hμ hA f hc he rec hb) := by
  intro g n h X
  subst n
  exact ⟨hcov g X, fun _ => trivial⟩

theorem seq {c l' d' D n : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {Q : Procedure R b c l' d' ν}
    {W : P.MapWitnesses κ} {V : Q.MapWitnesses κ} {r : ProcedureReaders P W} {s : ProcedureReaders Q V}
    {B : P.RecordBounds C m} {B' : Q.RecordBounds D n} (h : ProcedureCovered r B) (h' : ProcedureCovered s B') :
    ProcedureCovered (r.seq s) (B.seq B') :=
  fun g n eqn X =>
    let E := P.run (l'+g) n (eqn.trans (Nat.add_assoc l l' g)) X
    bindCovered E _ _ _ _ _ _ _ (h _ _ _ X) (fun z => h' _ _ _ (E.finalState z))

theorem mono {P : Procedure R a b l d μ} {W : P.MapWitnesses κ}
    {r : ProcedureReaders P W} {B : P.RecordBounds C m} {D n : ℕ} (h : ProcedureCovered r B)
    (hC : C ≤ D) (hm : m ≤ n) : ProcedureCovered r (B.mono hC hm) := h

theorem reindex {a' b' l' d' : ℕ} {μ' : ℝ} {P : Procedure R a b l d μ} {W : P.MapWitnesses κ}
    {r : ProcedureReaders P W} {B : P.RecordBounds C m} (h : ProcedureCovered r B)
    {ha : a = a'} {hb : b = b'} {hl : l = l'} {hd : d = d'} {hμ : μ = μ'} :
    ProcedureCovered (r.reindex (ha := ha) (hb := hb) (hl := hl) (hd := hd) (hμ := hμ)) B.reindex := by
  subst a' b' l' d' μ'
  exact h

end ProcedureCovered

theorem repeatCovered {P : Procedure R a a l d μ} {W : P.MapWitnesses κ} {r : ProcedureReaders P W}
    {B : P.RecordBounds C m} (hc : ProcedureCovered r B) (g T n : ℕ) (h : n = T*l + g) (X : State a n) :
    ExecutionCovered (P.repeatExecution g T n h X) _ (repeatReaders r g T n h X) (Procedure.repeatRecords B g T n h X) := by
  induction T generalizing n with
  | zero =>
    have hn : n = g := by simpa using h
    subst g
    trivial
  | succ t ih =>
    let E := P.run (t*l+g) n (by rw [h,Nat.succ_mul]; omega) X
    exact bindCovered E _ _ _ _ _ _ _ (hc _ _ _ X) (fun z => ih _ rfl (E.finalState z))

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixRecordBounds)

variable {k : Type*} [Field k] (S : BlockSchedule k)

private theorem prefixCovered (shrink : S.ShrinkProcedures R)
    (W : ∀ i : Fin S.steps, (shrink i).MapWitnesses κ) (r : ∀ i, ProcedureReaders (shrink i) (W i))
    (B : ∀ i, (shrink i).RecordBounds C 1) (h : ∀ i, ProcedureCovered (r i) (B i)) (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureCovered (prefixReaders S shrink W r j hj) (prefixRecordBounds S shrink B j hj) := by
  induction j with
  | zero =>
    simp only [prefixRecordBounds, prefixReaders, prefixWitnesses, BlockSchedule.shrinkPrefix]
    exact (ProcedureCovered.id _ C κ).reindex
  | succ j ih =>
    simp only [prefixRecordBounds, prefixReaders, prefixWitnesses, BlockSchedule.shrinkPrefix]
    exact (((ih (Nat.le_of_succ_le hj)).seq (h ⟨j,hj⟩).reindex).mono (max_le le_rfl le_rfl) le_rfl).reindex

private theorem assembleCovered (shrink : S.ShrinkProcedures R) (refresh : S.RefreshProcedure R)
    {D : Fin S.steps → ℕ} (W : ∀ i, (shrink i).MapWitnesses κ) (V : refresh.MapWitnesses κ)
    (r : ∀ i, ProcedureReaders (shrink i) (W i)) (s : ProcedureReaders refresh V)
    (B : ∀ i, (shrink i).RecordBounds (D i) 1) (B' : refresh.RecordBounds C 1)
    (h : ∀ i, ProcedureCovered (r i) (B i)) (h' : ProcedureCovered s B') :
    ProcedureCovered (assembleReaders S shrink refresh W V r s) (S.assembleBlockRecords shrink refresh B B') := by
  unfold assembleReaders BlockSchedule.assembleBlockRecords
  apply ProcedureCovered.reindex
  apply ProcedureCovered.seq _ h'
  apply ProcedureCovered.reindex
  exact prefixCovered S shrink W r _ (fun i => h i) S.steps le_rfl


omit [CommRing R] in
private theorem recordWidths_mono {N Y : Network} (c : TermChain R N Y) {u v : ℕ}
    (h : c.AllRecordsLe u) (hle : u ≤ v) : c.AllRecordsLe v := by
  induction c with
  | done => trivial
  | more _ _ _ ih => exact ⟨fun x i => (h.1 x i).trans hle, fun x j => (h.2.1 x j).trans hle, ih h.2.2⟩

section Concrete

open MotifConversion Refresh
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates (recordsAt)

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

set_option maxHeartbeats 2000000 in
private theorem shrinkPassCovered (i : Fin S.steps) {g n : ℕ}
    (h : n = packingLaneBits (S.degreeExponent i.castSucc) g) (X : State (S.degreeExponent i.castSucc) n)
    (s : (B.shrinkPassAt f hf i h X).step.Choice) :
    ((shrinkPassReaders B f hf i h X).termParsers s).Covered (recordsAt B f hf i h X s) := by
  subst n
  let motifs := shrinkMotifOrder X
  intro v old new ch
  exact shrinkStateParsers_covered X B.shrink (f ∘ Sum.inl) ((B.solution_iff f).mp hf).1 (S.shrink i) s
    (fun _ => (motifs.prod (Order.fin 4)).restrict _) (fun _ => (motifs.prod (Order.fin 6)).restrict _)
    (fun _ => (siteOrder X).restrict _) v old new ch

set_option maxHeartbeats 2000000 in
private theorem shrinkProcedureCovered (i : Fin S.steps) :
    ProcedureCovered (shrinkProcedureReaders B f hf i) (B.shrinkProcedureRecords f hf i) :=
  ProcedureCovered.ofPass _ _ _ _ _ _ _ _ _ _ (fun g X => shrinkPassCovered B f hf i (packingLaneBits_add _ g) X)

private theorem refreshProcedureCovered :
    ProcedureCovered (refreshProcedureReaders B f hf) (B.refreshProcedureRecords f hf) := by
  intro g n h X
  subst n
  refine ⟨fun c v old new ch => ?_, fun _ => trivial⟩
  exact refreshStateParsers_covered X S.graph (Nat.two_pow_pos _)
    (S.port_bound.connected_and_pos S.port_order).1 B.refresh S.port_order S.degree_bounds.2
    (f ∘ Sum.inr) ((B.solution_iff f).mp hf).2 c (fun _ => (siteOrder X).restrict _) v old new ch

theorem blockReaders_covered : ProcedureCovered (blockReaders B f hf) (B.recordBounds f hf) :=
  assembleCovered S _ _ _ _ _ _ _ _ (shrinkProcedureCovered B f hf) (refreshProcedureCovered B f hf)

theorem selectedParsers_covered {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) :
    Covered ((B.execute f hf T h X).termChain (B.records f hf T h X) z) (selectedParsers B f hf T h X z) :=
  branchParsers_covered _ _ _ _ (repeatCovered (blockReaders_covered B f hf) _ T n (Nat.add_sub_of_le h).symm X) z

/-- The per-site private string uses at most the per-block growth factor
times the larger of the leaf-string bound and the intermediate field bound. -/
theorem selectedSite_length_le_oai {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) (P : SiteParsers f X.network)
    (L : ℕ) (hL : ∀ u a p, ((P.read u a).encode p).length ≤ L) :
    let chain := (B.execute f hf T h X).termChain (B.records f hf T h X) z
    let parsers := finalParsers chain (selectedParsers B f hf T h X z) P
    ∀ v a p, ((parsers.read v a).encode p).length ≤
      B.growthConstant ^ T * max L (B.growthConstant ^ T * (X.maxWireWidth + 1)) := by
  let chain := (B.execute f hf T h X).termChain (B.records f hf T h X) z
  let width := B.growthConstant ^ T * (X.maxWireWidth + 1)
  obtain ⟨_, _, _, counts, records, _⟩ := B.branch_bounds f hf T h X z
  have hrec : chain.AllRecordsLe (max L width) := by
    exact recordWidths_mono chain records (le_max_right _ _)
  have hb := finalParsers_bound chain (selectedParsers B f hf T h X z)
    (selectedParsers_covered B f hf T h X z) P (fun _ => 1) (max L width) hrec
    (fun u a p => (hL u a p).trans (by simp))
  exact fun v a p => (hb v a p).trans (Nat.mul_le_mul_right _ (counts v))

end Concrete

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.PairSimulation.LocalHistory.selectedSite_length_le_oai.{u_1, u_2} := @OAI.Computability.VPVNP.PairSimulation.LocalHistory.selectedSite_length_le_oai.{u_1, u_2}
