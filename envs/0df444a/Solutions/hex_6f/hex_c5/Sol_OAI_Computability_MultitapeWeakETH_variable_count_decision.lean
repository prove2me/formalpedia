-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.variable_count_decision
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:26:44.747204+00:00
-- url     : https://prove2.me/submissions/37bf026b-c85e-4a7a-8f65-6067ebcb9d47

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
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
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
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
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Basic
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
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
import Definitions.hex_69.hex_93.Def_DepthThree
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_d9.hex_f9.Def_OAIMultitapeWeakETH
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_12.hex_2a.Def_OAIQ684E011
import Definitions.hex_81.hex_88.Def_OAIQ684E012
import Theorems.hex_ec.hex_bf.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudgetProgram_budgetTest_eval

section
-- module Solutions.OAIQ684.DepthThree_MachineBasic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe uDepth1 uDepth2 uDepth3 uDepth4 uDepth5 uDepth6 uDepth7 uDepth8 uDepth9 uDepth10 uDepth11 uDepth12

namespace DepthThreeLowerBound

theorem runSteps_succ_left {S : Type uDepth3} (step : S → Option S) (n : ℕ)
    (c : Option S) :
    runSteps step (n + 1) c = runSteps step n (c.bind step) := by
  exact Function.iterate_succ_apply _ _ _

end DepthThreeLowerBound

end OAI
end

section
-- module Solutions.OAIQ684.DepthThree_MultiTapeMachine
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe uDepth1 uDepth2 uDepth3 uDepth4 uDepth5 uDepth6 uDepth7 uDepth8 uDepth9

namespace DepthThreeLowerBound

theorem multiTapeStep_eq_some {K : Type uDepth4} {Γ : Type uDepth5} {Q : Type uDepth6} [Inhabited Γ]
    {code : MultiTapeCode K Γ Q} {c : MultiTapeCfg K Γ Q}
    {q : Q} {writes : K → Γ} {moves : K → HeadMove}
    (h : code c.q (fun k => (c.tapes k).head) = some (q, writes, moves)) :
    multiTapeStep code c = some (multiTapeUpdate c q writes moves) := by
  simp only [multiTapeStep, h, Option.map_some]

end DepthThreeLowerBound

end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_TMModel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed deterministic finite-alphabet multitape model

We use bi-infinite one-dimensional tapes, finitely many via a `Finite` instance at the
application site. Step rule: simultaneous read, dependence only on reads and finite
control, halt or simultaneous write (choose the same symbol to skip writing)
and move left, stay or move right on each tape.
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Trace
variable {X : Type*} {step : X → Option X}

theorem single {x y} (h : step x = some y) : Trace step x 1 y :=
  .cons h (.nil _)

theorem trans {x y z n k} (h : Trace step x n y) (g : Trace step y k z) :
    Trace step x (n+k) z := by
  induction h with
  | nil => simpa using g
  | @cons x b c n s _ ih =>
    rw [add_assoc]
    exact .cons s (ih g)

end Trace

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_SM_Stack
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace SM
variable {A Q I : Type}

/-!
## Simulation on tapes

Represent a stack with symbols A by symbols Option A, with the top under the head
and the rest to the right, everywhere else blank. Arbitrary absolute position.
-/

open TM (Tape)

theorem display_loaded (s : List A) :
    (Tape.loaded (none : Option A) (s.map some)).view = display s := by
  funext i
  cases i with
  | ofNat n =>
    simp only [Tape.loaded, display, List.getElem?_map]
    cases s[n]? <;> rfl
  | negSucc n => rfl

namespace Action
variable (act : Action A)

-- push identity for relative array
private theorem push_array (a : A) (s : List A) (i : ℤ) :
    (if i = 0 then some a else display s (i-1)) = display (a::s) i := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : Int.ofNat (n+1) ≠ 0 := by
        exact fun g => Nat.succ_ne_zero n (Int.ofNat.inj g)
      have e : Int.ofNat (n+1) - 1 = Int.ofNat n := by change (↑(n+1) : ℤ) - 1 = n; omega
      rw [ite_eq_right h, e]; rfl
  | negSucc n =>
    have h : Int.negSucc n ≠ 0 := by omega
    have e : Int.negSucc n - 1 = Int.negSucc (n+1) := by omega
    simp [h, e, display]

theorem pop_array (a : A) (s : List A) (i : ℤ) :
    (if i + 1 = 0 then none else display (a::s) (i+1)) = display s i := by
  cases i with
  | ofNat n =>
    have h : Int.ofNat n + 1 = Int.ofNat (n+1) := rfl
    have e : Int.ofNat (n+1) ≠ 0 := by
        exact fun g => Nat.succ_ne_zero n (Int.ofNat.inj g)
    rw [h, ite_eq_right e]; rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      have e : Int.negSucc n ≠ 0 := by omega
      simp [h, e, display]

theorem apply_stay {A' : Type} (T : Tape A') :
    T.apply (T.view 0, .stay) = T := by
  unfold Tape.apply
  simp only [TM.Move.shift, add_zero]
  have h : (fun i : ℤ => if i = 0 then T.view 0 else T.view i) = T.view := by
    funext i; split <;> simp_all
  rw [h]

theorem represent_perform (T : Tape (Option A)) (s : List A) (hs : T.view = display s) :
    let T' := T.apply (act.first (T.view 0))
    (T'.apply (act.second (T'.view 0))).view = display (act.perform s) := by
  cases act with
  | skip =>
    change ((T.apply (T.view 0, .stay)).apply (_, .stay)).view = display s
    simpa only [first, apply_stay] using hs
  | pop =>
    dsimp
    rw [show second (pop : Action A) = (fun top => (top, TM.Move.stay)) from rfl, apply_stay]
    cases s with
    | nil =>
      have e : T.view 0 = none := by rw [hs]; rfl
      rw [e, first, ← e, apply_stay]
      exact hs
    | cons a s =>
      have e : T.view 0 = some a := by rw [hs]; rfl
      funext i
      rw [e]
      simp only [perform, List.tail_cons, first, Tape.apply, TM.Move.shift, hs, pop_array]
  | push a =>
    funext i
    dsimp [perform, first, second, Tape.apply, TM.Move.shift]
    -- the first step wrote the same symbol and moved left
    simp only [add_zero, hs, show i + (-1 : ℤ) = i - 1 by omega]
    rw [ite_congr rfl (fun _ => rfl)
      (show ¬i = 0 → (if i - 1 = 0 then display s 0 else display s (i - 1)) =
        display s (i - 1) by
          intro _; split <;> simp_all)]
    exact push_array a s i
end Action

theorem simulate {m : Rule A Q I} {x y : Config A Q I} {n}
    (h : Trace (advance m) x n y) (T : I → Tape (Option A)) (he : faithful x.stack T) :
    ∃ T', faithful y.stack T' ∧
      Trace (TM.advance (toTM m)) ⟨.inl x.pc, T⟩ (2*n) ⟨.inl y.pc, T'⟩ := by
  induction h generalizing T with
  | nil z => exact ⟨T, he, by simpa using (Trace.nil (step := TM.advance (toTM m)) (TM.Config.mk (Sum.inl z.pc) T))⟩
  | @cons x u v n h _ ih =>
    cases hy : m x.pc (tops x) with
    | none => simp [advance, hy] at h
    | some y =>
      simp only [advance, hy, Option.map_some, Option.some.injEq] at h
      subst u
      have ht : (fun i => (T i).view 0) = tops x := by funext i; rw [he]; simp [tops]
      let T₁ : I → Tape (Option A) := fun i => (T i).apply ((y.2 i).first ((T i).view 0))
      let T₂ : I → Tape (Option A) := fun i => (T₁ i).apply ((y.2 i).second ((T₁ i).view 0))
      have h₁ : TM.advance (toTM m) ⟨.inl x.pc, T⟩ = some ⟨.inr y, T₁⟩ := by
        unfold TM.advance
        simp only [toTM, ht, hy, Option.map_some]
        simp [T₁]
      have h₂ : TM.advance (toTM m) ⟨.inr y, T₁⟩ = some ⟨.inl y.1, T₂⟩ := rfl
      obtain ⟨T', he', hr⟩ := ih T₂ fun i =>
        (y.2 i).represent_perform (T i) (x.stack i) (he i)
      refine ⟨T', he', ?_⟩
      rw [show 2*(1+n)=1+(1+2*n) by omega]
      exact Trace.cons h₁ (Trace.cons h₂ hr)

theorem simulate_halt {m : Rule A Q I} {x : Config A Q I}
    (h : advance m x = none) {T} (he : faithful x.stack T) :
    TM.advance (toTM m) ⟨.inl x.pc, T⟩ = none := by
  cases hy : m x.pc (tops x) with
  | some y => simp [advance, hy] at h
  | none =>
    have ht : (fun i => (T i).view 0) = tops x := by funext i; rw [he]; simp [tops]
    simp [TM.advance, toTM, ht, hy]

end SM

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Prog_Compile
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Prog

variable {A : Type} [Fintype A]

variable (U : List (Loc A))

section
open Classical

omit [Fintype A] in
theorem ix_val (i) (h : i ∈ used U) : (ix U i).val = i := by simp [ix, h]

omit [Fintype A] in
private theorem touched_mem (Γ c) (h : (Γ,c) ∈ U) : touched c ∈ used U := by
  simp only [used, List.mem_cons, List.mem_map]
  exact Or.inr ⟨(Γ,c), h, rfl⟩

end

-- Helpers for proofs of step rules.
omit [Fintype A] in
private theorem next (q : Pc U) (q' : Pc U) (r : Reg A) (c : List (Ptr U))
    {g : SM.Rule (Sym U) (Pc U) (Ix U)}
    (h : g q (SM.tops (machine U q r c)) = some (q', fun _ => .skip)) :
    SM.advance g (machine U q r c) = some (machine U q' r c) := by
  unfold SM.advance
  change Option.map _ (g q _) = _
  rw [h]
  rfl

omit [Fintype A] in
private theorem next_do (q q' : Pc U) (r r' : Reg A) (c c' : List (Ptr U))
    (i : Ix U) (a : SM.Action (Sym U))
    {g : SM.Rule (Sym U) (Pc U) (Ix U)}
    (h : g q (SM.tops (machine U q r c)) = some (q', update U i a))
    (hx : ∀ l, (update U i a l).perform ((machine U q r c).stack l) =
      (machine U q' r' c').stack l) :
    SM.advance g (machine U q r c) = some (machine U q' r' c') := by
  unfold SM.advance
  change Option.map _ (g q _) = _
  rw [h]
  simp only [Option.map_some, Option.some.injEq]
  change SM.Config.mk q' _ = SM.Config.mk q' _
  congr
  exact funext hx

omit [Fintype A] in
private theorem ret_step (r : Reg A) (p : Ptr U) (c : List (Ptr U)) :
    SM.advance (compile U) (machine U none r (p::c)) = some (machine U (some p) r c) := by
  apply next_do U none (some p) r r (p::c) c none .pop
  · rfl
  · intro l
    cases l <;> simp [machine, update, SM.Action.perform]

private theorem pc_good {Γ c} (h : Good U Γ c) :
    pc U Γ c = some ⟨_, h (sites_self c Γ)⟩ := by
  simp [pc, h (sites_self c Γ)]

set_option maxRecDepth 1024 in
theorem Run.compile_ok {Γ c r n s}
    (h : Run Γ c r n s) (hg : Good U Γ c) (ha : Above U Γ) (k : List (Ptr U)) :
    Trace (SM.advance (compile U))
      (machine U (pc U Γ c) r k) n (machine U none s k) := by
  classical
  induction h generalizing k with
  | @pass Γ r =>
    rw [pc_good U hg]
    exact Trace.single (next U _ _ _ _ rfl)
  | @push Γ i a r =>
    have hi := touched_mem U Γ (.push i a) (hg (sites_self _ _))
    change i ∈ used U at hi
    rw [pc_good U hg]
    apply Trace.single
    apply next_do U _ _ r (Function.update r i (a::r i)) k k (some (ix U i)) (.push (.inl a)) (g := compile U)
    · rfl
    · intro l
      cases l with
      | none => simp [machine, update, SM.Action.perform, Function.update_of_ne]
      | some j =>
        by_cases e : j=ix U i
        · subst j
          simp [machine, update, SM.Action.perform, ix_val U _ hi]
        · have e' : j.val ≠ i := fun hz => e (Subtype.ext (hz.trans (ix_val U _ hi).symm))
          simp [machine, update, SM.Action.perform, e, e', Function.update_of_ne]
  | @pop Γ i r =>
    have hi := touched_mem U Γ (.pop i) (hg (sites_self _ _))
    change i ∈ used U at hi
    rw [pc_good U hg]
    apply Trace.single
    apply next_do U _ _ _ _ _ _ (some (ix U i)) .pop (g := compile U)
    · rfl
    · intro l
      cases l with
      | none => simp [machine, update, SM.Action.perform, Function.update_of_ne]
      | some j =>
        by_cases e : j=ix U i
        · subst j
          cases h : r ((ix U i).val) <;>
            simp_all [machine, update, SM.Action.perform, ix_val U _ hi]
        · have e' : j.val ≠ i := fun hz => e (Subtype.ext (hz.trans (ix_val U _ hi).symm))
          simp [machine, update, SM.Action.perform, e, e', Function.update_of_ne]
  | @look Γ i f r n r' h ih =>
    have hh := hg (sites_self _ _)
    have hi := touched_mem U Γ (.look i f) hh
    change i ∈ used U at hi
    have hchild (o : Option A) : Good U Γ (f o) := by
      intro l hl
      apply hg
      rw [sites]
      simp only [List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨o, mem_options o, hl⟩
    refine Trace.cons (y := machine U (pc U Γ (f (r i).head?)) r k) ?_ (ih (hchild _) ha _)
    rw [pc_good U hg]
    apply next U
    have e := ix_val U i hi
    dsimp [compile, machine, SM.tops]
    cases hlist : r i <;> simp [e, hlist]
  | @join Γ c d r n₁ s n₂ t h₁ h₂ ih jh =>
    have hc : Good U Γ c := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    have hd : Good U Γ d := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    let p : Ptr U := ⟨(Γ,d), hd (sites_self _ _)⟩
    have ep : pc U Γ d = some p := pc_good U hd
    refine Trace.trans (Trace.trans (Trace.cons (y := machine U (pc U Γ c) r (p::k)) ?_
      (ih hc ha _)) (Trace.single (ret_step U s p k))) ?_
    · rw [pc_good U hg]
      apply next_do U _ _ _ _ k (p::k) none (.push (.inr p)) (g := compile U)
      · dsimp [compile, machine, SM.tops]
        rw [ep]
        rfl
      · intro l
        cases l <;> simp [machine, update, SM.Action.perform, Function.update_of_ne]
    · rw [← ep]
      exact jh hd ha k
  | @tie Γ c r n s h ih =>
    have hc : Good U (c::Γ) c := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    have he : Above U (c::Γ) := by
      intro i a ha'
      cases i with
      | zero =>
        have h : c=a := by simpa using ha'
        subst a
        exact hc
      | succ j =>
        simpa using ha j a (by simpa using ha')
    refine Trace.cons ?_ (ih hc he k)
    rw [pc_good U hg]
    exact next U _ _ _ _ rfl
  | @again Γ i c r n s eq h ih =>
    refine Trace.cons ?_ (ih (ha _ _ eq) ?_ k)
    · rw [pc_good U hg]
      apply next U
      simp [compile, eq]
    · intro j d e
      simp only [List.getElem?_drop] at e
      simpa [List.drop_drop, add_comm] using ha _ _ e


end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Interface
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateBool _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Standard conversion for two input strings and one output. Specialized to Boolean letters.
Costs linear. -/

namespace Interface
open Code

theorem letters_word (b : Bool) : send b=Tree.atom b := rfl

private theorem raw_push (l) (a : Ltr) :
    Function.update (raw l) 0 (a::raw l 0)=raw (a::l) := by
  funext i
  by_cases h : i=0
  · subst_vars; simp [raw]
  · simp [raw, h]

private theorem raw_pop (l) (a : Ltr) :
    Function.update (raw (a::l)) 0 (raw (a::l) 0).tail=raw l := by
  funext i; by_cases h : i=0
  · subst_vars; simp [raw]
  · simp [raw, h]

private theorem Does.push (E a s) : Does (.push 0 a) E s (a::s) 1 := by unfold Does; rw [← raw_push]; exact .push

private theorem Does.pop (E a s) : Does (.pop 0) E (a::s) s 1 := by unfold Does; rw [← raw_pop s a]; exact .pop

private theorem Does.br (a : Ltr) (f : Option Ltr → Cmd) (E x t y)
    (h : Does (f (some a)) E x y t) :
    Does (.look 0 fun v => Prog.join (.pop 0) (f v)) E (a::x) y (1+(1+1+1+t)) := by
  apply Prog.Run.look (c := fun v => .join _ _)
  rw [show ((raw (a::x)) 0).head? = some a from rfl]
  exact Prog.Run.join (Does.pop ..) h

private theorem inList_cost (E₁ E₂ : Cmd) (s m : List Ltr) (L : ℕ) (E : Env)
    (h : Does (inList E₁ E₂) (inList E₁ E₂::E) s (Ltr.bit false::m) L) (x : List Bool) :
    Does (inList E₁ E₂) (inList E₁ E₂::E) (x.map Ltr.bit ++ s) ((send x).spell ++ m)
      (11*x.length+L) := by
  induction x with
  | nil => simpa [Tree.spell] using h
  | cons x l ih =>
    have he := Prog.Run.again (Γ:=inList E₁ E₂::E) (i:=0) (c:=inList E₁ E₂) (by simp) ih
    have hw := Prog.Run.join he (Prog.Run.join (Does.push _ (.bit x) _) (Does.push _ .node _))
    simp only [List.map_cons,List.cons_append,send_cons,letters_word,Tree.spell,List.append_assoc,List.length_cons]
    simp only [List.nil_append]
    -- cost: br4 + join two ops=4 + recursion via again1 + 2 join =7 ->11
    rw [show 11*(l.length+1)+L = 1+(1+1+1+(1+(1+(11*l.length+L))+1+(1+1+1+1))) by omega]
    exact Does.br (.bit x) _ _ _ _ _ hw

private theorem Ybase (E) : Does codeY (codeY::E) [] [.bit false] 5 := by
  have hpop : Does (.pop 0) (codeY::E) [] [] 1 := by
    have e : Function.update (raw []) 0 ((raw []) 0).tail=raw [] := by
      funext i
      cases i <;> simp [raw]
    simpa only [e] using (Prog.Run.pop (Γ:=codeY::E) (i:=0) (r:=raw []))
  change Does (.look 0 _) _ [] _ (1+(1+1+1+1))
  apply Prog.Run.look
  exact Prog.Run.join hpop (Does.push ..)

private theorem frame (x : Tree) :
    letters (pile 0 x (fun _ => [])) = raw x.spell := by
  funext i; by_cases h : i=0
  · subst i; simp [letters,raw]
  · simp [letters,raw,h]

end Interface

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SAT
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_clauseNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_cnfNumbers _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Concrete finite CNF syntax and semantics for the candidate SAT argument. -/

namespace SubexponentialSAT.SAT

universe u

variable {V : Type u}

variable [DecidableEq V]

section Decidable

omit [DecidableEq V] in
theorem Clause.eval_mono {a : Assignment V} {C D : Clause V} (h : C ⊆ D)
    (hC : C.eval a = true) : D.eval a = true := by
  obtain ⟨l, hl, ht⟩ := (Clause.eval_eq_true a C).mp hC
  exact (Clause.eval_eq_true a D).mpr ⟨l, h hl, ht⟩

omit [DecidableEq V] in
theorem CNF.eval_mono {a : Assignment V} {F G : CNF V} (h : F ⊆ G)
    (hG : G.eval a = true) : F.eval a = true := by
  apply (CNF.eval_eq_true a F).mpr
  intro C hC
  exact (CNF.eval_eq_true a G).mp hG C (h hC)

omit [DecidableEq V] in
theorem Clause.eval_of_isTautology {C : Clause V} (h : C.IsTautology)
    (a : Assignment V) : C.eval a = true := by
  obtain ⟨l, hl, hn⟩ := h
  apply (Clause.eval_eq_true a C).mpr
  cases he : l.eval a with
  | false => exact ⟨l.negate, hn, by simp [he]⟩
  | true => exact ⟨l, hl, he⟩

theorem eval_removeTautologies (a : Assignment V) (F : CNF V) :
    (removeTautologies F).eval a = F.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true]
  constructor
  · intro h C hC
    by_cases ht : C.IsTautology
    · exact Clause.eval_of_isTautology ht a
    · exact h C (Finset.mem_filter.mpr ⟨hC, ht⟩)
  · intro h C hC
    exact h C (Finset.mem_filter.mp hC).1

theorem exists_absorb_subset (F : CNF V) (C : Clause V) (hC : C ∈ F) :
    ∃ D ∈ absorb F, D ⊆ C := by
  classical
  revert hC
  refine Finset.strongInductionOn C ?_
  intro C ih hC
  by_cases hs : ∃ D ∈ F, D ⊂ C
  · obtain ⟨D, hD, hDC⟩ := hs
    obtain ⟨E, hE, hED⟩ := ih D hDC hD
    exact ⟨E, hE, hED.trans (Finset.ssubset_iff_subset_ne.mp hDC).1⟩
  · exact ⟨C, Finset.mem_filter.mpr ⟨hC, hs⟩, Finset.Subset.refl _⟩

theorem eval_absorb (a : Assignment V) (F : CNF V) :
    (absorb F).eval a = F.eval a := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    apply (CNF.eval_eq_true a F).mpr
    intro C hC
    obtain ⟨D, hD, hDC⟩ := exists_absorb_subset F C hC
    exact Clause.eval_mono hDC ((CNF.eval_eq_true a (absorb F)).mp h D hD)
  · exact CNF.eval_mono (absorb_subset F)

theorem eval_normalize (a : Assignment V) (F : CNF V) :
    (normalize F).eval a = F.eval a := by
  rw [normalize, eval_absorb, eval_removeTautologies]

theorem normalize_not_tautology {F : CNF V} {C : Clause V} (hC : C ∈ normalize F) :
    ¬ C.IsTautology :=
  (Finset.mem_filter.mp (absorb_subset (removeTautologies F) hC)).2

section Finite

variable [Fintype V]

theorem count_congr {F G : CNF V} (h : ∀ a, F.eval a = G.eval a) : count F = count G := by
  apply congrArg Finset.card
  ext a
  simp only [mem_satisfyingAssignments, h a]

theorem count_normalize (F : CNF V) : count (normalize F) = count F :=
  count_congr (fun a => eval_normalize a F)

end Finite
end Decidable
end SubexponentialSAT.SAT

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Encoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# An explicit binary encoding of finite CNF formulas

Numeric fields are unary on the binary alphabet: `n` is `n` true bits and
one false bit. Lists use an explicit escape frame, and both levels of finite
sets are sorted before encoding. No enumeration of semantic truth values or
noncomputable choice participates in the encoding.
-/

namespace SubexponentialSAT.Encoding

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro n m h
  have hr := congrArg (fun bits => readNat (bits ++ [])) h
  simpa using hr

theorem length_encodeList_upper {α : Type*} (enc : α → List Bool)
    (as : List α) (K : ℕ) (hK : ∀ a ∈ as, (enc a).length ≤ K) :
    (encodeList enc as).length ≤ 1 + (2 * K + 2) * as.length := by
  induction as with
  | nil => simp
  | cons a as ih =>
      have ha := hK a (by simp)
      have ht := ih (fun b hb => hK b (by simp [hb]))
      rw [length_encodeList_cons]
      simp only [List.length_cons]
      calc
        2 * (enc a).length + 2 + (encodeList enc as).length
            ≤ 2 * K + 2 + (1 + (2 * K + 2) * as.length) := by omega
        _ = 1 + (2 * K + 2) * (as.length + 1) := by ring

theorem literalCode_lt {n : ℕ} (l : SAT.Literal (Fin n)) : literalCode l < 2 * n := by
  have hv := l.variable.isLt
  cases hp : l.positive <;> simp [literalCode, hp] ; omega

theorem mem_clauseNumbers_lt {n : ℕ} {C : SAT.Clause (Fin n)} {a : ℕ}
    (h : a ∈ clauseNumbers C) : a < 2 * n := by
  have hi : a ∈ C.image literalCode := by simpa [clauseNumbers] using h
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
  exact literalCode_lt l

theorem length_encodeClause_upper {n : ℕ} (C : SAT.Clause (Fin n)) :
    (encodeList encodeNat (clauseNumbers C)).length ≤ 1 + (4 * n + 4) * C.card := by
  have h := length_encodeList_upper encodeNat (clauseNumbers C) (2 * n + 1)
    (fun a ha => by rw [length_encodeNat]; have := mem_clauseNumbers_lt ha; omega)
  have hc : 2 * (2 * n + 1) + 2 = 4 * n + 4 := by omega
  simpa only [length_clauseNumbers, hc] using h

/-- A polynomial upper bound for the actual encoding, without any semantic oracle. -/
theorem formulaBitLength_upper {n k : ℕ} (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost k F) :
    formulaBitLength F ≤ n + 2 + (4 + (8 * n + 8) * k) * F.card := by
  have hp : ∀ as ∈ cnfNumbers F,
      (encodeList encodeNat as).length ≤ 1 + (4 * n + 4) * k := by
    intro as has
    have hi : as ∈ F.image clauseNumbers := by simpa [cnfNumbers] using has
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hi
    exact (length_encodeClause_upper C).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hw C hC)) _)
  have h := length_encodeList_upper (encodeList encodeNat) (cnfNumbers F)
    (1 + (4 * n + 4) * k) hp
  rw [length_cnfNumbers] at h
  rw [formulaBitLength_eq]
  change (encodeCNFBody F).length ≤ _ at h
  calc
    n + 1 + (encodeCNFBody F).length
        ≤ n + 1 + (1 + (2 * (1 + (4 * n + 4) * k) + 2) * F.card) :=
          Nat.add_le_add_left h _
    _ = n + 2 + (4 + (8 * n + 8) * k) * F.card := by ring

end SubexponentialSAT.Encoding

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Computation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Measured machine execution for the candidate SAT theorem

The definitions here use the transition semantics of mathlib's finite TM2 machines.
A bound is accompanied by an actual execution certificate; no cost is assigned to
an arbitrary mathematical function. TM2 counts executions of finite statements.
Each fixed statement contains finitely many primitive stack operations.
-/

namespace SubexponentialSAT.Computation

universe u v w

namespace Trace

variable {α : Type u} {step : α → Option α} {n m : ℕ} {a b c : α}

theorem iterate (h : Trace step n a b) :
    (fun s : Option α => s.bind step)^[n] (some a) = some b := by
  induction h with
  | refl => rfl
  | cons hs ht ih =>
      simpa only [Function.iterate_succ_apply, Option.bind_some, hs] using ih

theorem of_iterate
    (h : (fun s : Option α => s.bind step)^[n] (some a) = some b) :
    Trace step n a b := by
  induction n generalizing a with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst b
      exact .refl a
  | succ n ih =>
      cases hs : step a with
      | none =>
          have hn :
              (fun s : Option α => s.bind step)^[n] none = none :=
            Function.iterate_fixed rfl n
          simp only [Function.iterate_succ_apply, Option.bind_some, hs, hn] at h
          cases h
      | some a' =>
          apply Trace.cons hs
          apply ih
          simpa only [Function.iterate_succ_apply, Option.bind_some, hs] using h

theorem trans (h₁ : Trace step n a b) (h₂ : Trace step m b c) :
    Trace step (n + m) a c := by
  apply of_iterate
  rw [Nat.add_comm, Function.iterate_add_apply, h₁.iterate, h₂.iterate]

end Trace

end SubexponentialSAT.Computation

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BitProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A first-order finite program language. Unbounded data lives only in Boolean
stacks; every register is one bit and all control labels are fixed finite data. -/

namespace SubexponentialSAT.BitProgram

theorem step_code {r s l : ℕ} (p : Program r s l) (c : Cfg r s l)
    (label : Fin l) (instr : Instr r s l) (hp : c.pc = some label)
    (hc : p.code label = instr) : step p c = some (execInstr instr c) := by
  simp [step, hp, hc]

theorem readRegs_value {r : ℕ} (regs : Fin r → Bool)
    (value present : Fin r) (top : Option Bool) (h : value ≠ present) :
    readRegs regs value present top value = top.getD false := by
  simp [readRegs, h]

end SubexponentialSAT.BitProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramLinking
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Finite program relocation and linking

Every linked block is an instruction table inside one finite program.  A block's
halt can be replaced by a jump to a caller-specified continuation.  The proofs
below transfer actual instruction traces, including that final instruction, and
preserve all ambient registers and stacks outside the block's assigned ports.

The finite sizes and maps are fixed when the linked program is constructed; they
do not inspect the unbounded input stacks.
-/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

variable {r s l R S L : ℕ}

theorem extend_update {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (g : α → γ) (base : β → γ)
    (a : α) (value : γ) :
    Function.extend f (Function.update g a value) base =
      Function.update (Function.extend f g base) (f a) value := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨x, rfl⟩ := hb
    simp only [hf.extend_apply, Function.update_apply, hf.eq_iff]
  · have hne : b ≠ f a := by
      intro h
      exact hb ⟨a, h.symm⟩
    simp only [Function.extend_apply' _ _ _ hb, Function.update_of_ne hne]

theorem embedCfg_register_frame (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (a : Fin R) (ha : ¬ ∃ b, register b = a) :
    (embedCfg register stack label returnPc frame c).regs a = frame.regs a :=
  Function.extend_apply' _ _ _ ha

theorem embedCfg_stack_frame (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (a : Fin S) (ha : ¬ ∃ b, stack b = a) :
    (embedCfg register stack label returnPc frame c).stacks a = frame.stacks a :=
  Function.extend_apply' _ _ _ ha

/-- Relocation commutes with every instruction, even when read value/presence
registers alias.  Injective port maps preserve exactly the source aliases. -/
theorem execInstr_relocate (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (instr : Instr r s l) (c : Cfg r s l) :
    execInstr (relocateInstr register stack label returnPc instr)
        (embedCfg register stack label returnPc frame c) =
      embedCfg register stack label returnPc frame (execInstr instr c) := by
  cases instr <;> cases returnPc <;>
    simp [relocateInstr, execInstr, embedCfg, relocatePc, readRegs,
      hregister.extend_apply, hstack.extend_apply,
      extend_update hregister, extend_update hstack, apply_ite]
  all_goals split <;> simp_all

theorem relocate_step_at (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {c c' : Cfg r s l}
    (hcode : ∀ pc, c.pc = some pc →
      q.code (label pc) = relocateInstr register stack label returnPc (p.code pc))
    (hstep : step p c = some c') :
    step q (embedCfg register stack label returnPc frame c) =
      some (embedCfg register stack label returnPc frame c') := by
  cases hpc : c.pc with
  | none => simp [step, hpc] at hstep
  | some pc =>
      have hc' : execInstr (p.code pc) c = c' := by
        simpa [step, hpc] using hstep
      simp only [step, embedCfg, hpc, relocatePc, Option.map_some]
      rw [hcode pc hpc]
      change some (execInstr (relocateInstr register stack label returnPc (p.code pc))
        (embedCfg register stack label returnPc frame c)) = _
      rw [execInstr_relocate register stack label returnPc frame hregister hstack, hc']
      rfl

theorem relocate_step (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {c c' : Cfg r s l} (hstep : step p c = some c') :
    step q (embedCfg register stack label returnPc frame c) =
      some (embedCfg register stack label returnPc frame c') :=
  relocate_step_at p q register stack label returnPc frame hregister hstack
    (fun pc _ => hcode pc) hstep

/-- Complete block traces transfer with exactly the same number of steps.
In particular a source halt is the target's actual return-jump instruction. -/
theorem relocate_trace (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {steps : ℕ} {c c' : Cfg r s l} (htrace : Trace p steps c c') :
    Trace q steps (embedCfg register stack label returnPc frame c)
      (embedCfg register stack label returnPc frame c') := by
  induction htrace with
  | refl c => exact .refl _
  | cons hs ht ih =>
      exact .cons
        (relocate_step p q register stack label returnPc frame hregister hstack hcode hs) ih

theorem liftProgram_trace (p : Program r s l) (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (frame : Cfg R S l)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : Cfg r s l} (h : Trace p n a b) :
    Trace (liftProgram p register stack) n
      (embedCfg register stack id none frame a) (embedCfg register stack id none frame b) :=
  relocate_trace p _ register stack id none frame hregister hstack (fun _ => rfl) h

/-! ## Concrete disjoint linking -/

end SubexponentialSAT.ProgramLinking

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured programs compiled to finite bit instruction tables

The syntax has no unbounded natural-number registers or semantic-function
instructions. All data operations are the concrete Boolean-register and stack
instructions of BitProgram. Loops inspect a Boolean register, and changing data
never changes the finite generated instruction table.
-/

namespace SubexponentialSAT.StructuredProgram

open SubexponentialSAT.BitProgram

namespace Atom

theorem exec_instr {r s l : ℕ} (a : Atom r s) (d : State r s)
    (pc : Option (Fin l)) (next : Fin l) :
    execInstr (a.instr next) (d.withPC pc) = (a.eval d).withPC (some next) := by
  cases a <;> rfl

end Atom

/-- The compiler correctness statement is about the actual BitProgram step.
The local table-agreement premise is discharged by the whole-program compiler. -/
theorem eval_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) :
    ∀ {l : ℕ} (p : Program r s l) (embed : Site c → Fin l) (exit : Fin l),
    (∀ q, p.code (embed q) = code c embed exit q) →
    Trace p n (a.withPC (some (entry c embed exit))) (b.withPC (some exit)) := by
  induction h with
  | skip d =>
      intro l p embed exit hcode
      exact .refl _
  | atom op d =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      rw [← Atom.exec_instr op d (some (entry (.atom op) embed exit)) exit]
      exact step_code p _ (embed ()) (op.instr exit) rfl (hcode ())
  | @seq first second n m a b c hf hs ihf ihs =>
      intro l p embed exit hcode
      exact (ihf p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
        (fun q => hcode (.inl q))).trans
        (ihs p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))
  | @ite_true test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @ite_false test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_false test body a ht =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_true test body n m a b c ht hb hw ihb ihw =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        ((ihb p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
          (ihw p embed exit hcode))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]

end SubexponentialSAT.StructuredProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured invocation of existing finite bit programs

A call contains a fixed finite instruction table. Its execution premise is an
actual trace of that table, rather than a semantic or cost oracle. Compilation
relocates all its instructions and replaces each halt by a return jump. Thus
arbitrary cyclic subroutines can occur inside structured loops without manually
assigning global labels.
-/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

/-- Exact execution preservation, proved with the concrete subroutine linker
in the call case. -/
theorem eval_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) :
    ∀ {l : ℕ} (p : Program r s l) (embed : Site c → Fin l) (exit : Fin l),
    (∀ q, p.code (embed q) = code c embed exit q) →
    Trace p n (a.withPC (some (entry c embed exit))) (b.withPC (some exit)) := by
  induction h with
  | base he =>
      intro l p embed exit hcode
      exact StructuredProgram.eval_trace he p embed exit hcode
  | @call labels routine n a b ht =>
      intro l p embed exit hcode
      have hrun := ProgramLinking.relocate_trace routine p id id embed (some exit)
        (a.withPC (some (embed routine.entry))) Function.injective_id Function.injective_id
        hcode ht
      simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc,
        StructuredProgram.State.withPC, entry] using hrun
  | @seq first second n m a b c hf hs ihf ihs =>
      intro l p embed exit hcode
      exact (ihf p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
        (fun q => hcode (.inl q))).trans
        (ihs p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))
  | @ite_true test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @ite_false test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_false test body a ht =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_true test body n m a b c ht hb hw ihb ihw =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        ((ihb p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
          (ihw p embed exit hcode))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]

theorem compiled_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s) :
    Trace (compiled c inputStack outputStack) n
      (a.withPC (some (compiled c inputStack outputStack).entry))
      (b.withPC (some (exitAddress c))) :=
  eval_trace h _ _ _ (compiled_site c inputStack outputStack)

theorem compiled_halt_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s) :
    Trace (compiled c inputStack outputStack) (n + 1)
      (a.withPC (some (compiled c inputStack outputStack).entry)) (b.withPC none) := by
  apply (compiled_trace h inputStack outputStack).trans
  refine .cons ?_ (.refl _)
  rw [step]
  simp only [StructuredProgram.State.withPC, Option.map_some]
  rw [compiled_exit]
  rfl

theorem embedState_register {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hinj : Function.Injective register) (i : Fin r) :
    (embedState register stack frame d).regs (register i) = d.regs i :=
  hinj.extend_apply _ _ _

theorem embedState_stack {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hinj : Function.Injective stack) (i : Fin s) :
    (embedState register stack frame d).stacks (stack i) = d.stacks i :=
  hinj.extend_apply _ _ _

theorem embedState_register_frame {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s) (i : Fin R)
    (hi : ¬ ∃ j, register j = i) :
    (embedState register stack frame d).regs i = frame.regs i :=
  Function.extend_apply' _ _ _ hi

theorem embedState_stack_frame {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s) (i : Fin S)
    (hi : ¬ ∃ j, stack j = i) :
    (embedState register stack frame d).stacks i = frame.stacks i :=
  Function.extend_apply' _ _ _ hi

/-- Invoke an existing smaller program using fixed injective port assignments.
Its exact trace count is retained, and all unassigned caller data is framed. -/
theorem eval_call_lifted {r s l R S : ℕ} (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : State r s}
    (h : Trace p n (a.withPC (some p.entry)) (b.withPC none)) :
    Eval (.call (ProgramLinking.liftProgram p register stack)) n
      (embedState register stack frame a) (embedState register stack frame b) := by
  apply Eval.call
  simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc, embedState,
    StructuredProgram.State.withPC, ProgramLinking.liftProgram] using
    ProgramLinking.liftProgram_trace p register stack (frame.withPC none) hregister hstack h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BitInterpreter
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling bounded disjoint-sparsification routines on tree-encoded stacks -/

namespace OAI.Computability.MultitapeWeakETH.BitInterpreter

open IntegerMultiplication.Code StackInterpreter Algorithms.SubexponentialSAT BitProgram
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (top_easy)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (size_modify)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (ordinal)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (pop_easy)
open _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter (popBits)
open scoped Classical
noncomputable section

variable {r s l : ℕ}

private theorem dispatch_poly (i : Instr r s l) (bits : Fin r → Bool) : Poly (dispatch i bits) := by
  have top (j : Instr r s l) (k : Fin s) := ((get_easy k).compose top_easy).compose (Easy.finite (next j bits))
  cases i with
  | push k src t => exact ((Easy.const _).pair (modify_easy k _ (((Easy.const _).pair Easy.identity).compose Easy.cons))).poly
  | peek k v p t => exact ((top _ k).pair Easy.identity).poly
  | pop k v p t => exact ((top _ k).pair (modify_easy k _ pop_easy)).poly
  | _ => exact ((Easy.const _).pair Easy.identity).poly

private theorem act_poly (P : Program r s l) : Poly (act P) := by
  apply select_poly Prod.fst Easy.fst.poly
    (fun (q : Control r l) x => q.1.elim x (fun j => dispatch (P.code j) q.2 x.2)) _ id Poly.identity
  rintro ⟨pc,bits⟩
  cases pc with
  | none => exact Poly.identity
  | some j => exact Easy.snd.poly.compose (dispatch_poly _ _)

private theorem dispatch_bank (i : Instr r s l) (bits : Fin r → Bool) (b : Bank) :
    size (dispatch i bits b).2 ≤ size b+2 := by
  cases i with
  | push k src t => exact size_modify _ (fun x => by simp; omega) b (ordinal _ k).val
  | pop k v p t =>
    apply size_modify
    intro x
    cases x <;> simp [popBits]
    omega
  | _ => simp [dispatch]

private theorem act_size (P : Program r s l) (x : Image r l) :
    size (act P x) ≤ size x+(2*Fintype.card (Control r l)+3) := by
  cases h : x.1.val.1 with
  | none => simp [act,h]
  | some j =>
    simp only [act,h,Option.elim_some,size_prod]
    have bank := dispatch_bank (P.code j) x.1.val.2 x.2
    have label := label_size (dispatch (P.code j) x.1.val.2 x.2).1.val
    change size (dispatch (P.code j) x.1.val.2 x.2).1 ≤ _ at label
    omega

private theorem dispatch_eq (i : Instr r s l) (c : Cfg r s l) :
    dispatch i c.regs (pack c.stacks) = image (execInstr i c) := by
  cases i <;> simp [dispatch,image,next,execInstr,get_pack,modify_pack,popBits]

private theorem act_eq (P : Program r s l) (c e : Cfg r s l) (h : step P c = some e) :
    act P (image c) = image e := by
  cases hc : c.pc with
  | none => simp [BitProgram.step,hc] at h
  | some j =>
    simp only [BitProgram.step,hc,Option.map_some,Option.some.injEq] at h
    subst e
    simpa only [act,image,hc,Option.elim_some] using dispatch_eq (P.code j) c

theorem run_poly (P : Program r s l) : Poly (run P) :=
  Poly.rider _ (act_poly P) _ (act_size P)

theorem run_eq (P : Program r s l) {t : ℕ} {a b : Cfg r s l} (trace : BitProgram.Trace P t a b)
    (halt : b.pc = none) (fuel : ℕ) (enough : t ≤ fuel) :
    run P (tally fuel,image a) = image b := by
  simp only [run,ride_t,tally_length]
  induction trace generalizing fuel with
  | refl =>
    apply Function.iterate_fixed
    simp [act,image,halt]
  | cons h _ ih =>
    cases fuel with
    | zero => omega
    | succ k => rw [Function.iterate_succ_apply,act_eq P _ _ h]; exact ih halt _ (by omega)

theorem call_poly (c : StructuredCalls.Cmd r s) (port : Fin s) : Poly (call c port) := by
  let P := StructuredCalls.compiled c port port
  have enter := Easy.finite (fun x : Label (Fin r → Bool) => Label.mk (some P.entry,x.val))
  have leave := Easy.finite (fun x : Label (Control r (StructuredCalls.size c+1)) => Label.mk x.val.2)
  exact ((Easy.fst.pair (((Easy.snd.compose Easy.fst).compose enter).pair (Easy.snd.compose Easy.snd))).poly.compose
    (run_poly P)).compose (((Easy.fst.compose leave).pair Easy.snd).poly)

theorem call_eq (c : StructuredCalls.Cmd r s) (port : Fin s) {t : ℕ} {a b : StructuredProgram.State r s}
    (eval : StructuredCalls.Eval c t a b) (fuel : ℕ) (enough : t+1 ≤ fuel) :
    call c port (tally fuel,stateImage a) = stateImage b := by
  have result := run_eq _ (StructuredCalls.compiled_halt_trace eval port port) rfl fuel enough
  exact congrArg (fun x => (Label.mk x.1.val.2,x.2)) result

end
end OAI.Computability.MultitapeWeakETH.BitInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DecisionTapes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact clock transfer from absolute-position tapes to the Weak ETH machine

The two libraries use a different representation of a bi-infinite tape.
The scanner's relative view and the mathlib tape agree at every integer
offset. This relation needs no space bound or slack in the running time.
-/

namespace OAI.Computability.MultitapeWeakETH.DecisionTapes

open DepthThreeLowerBound IntegerMultiplication Turing

variable {A Q I : Type} [Inhabited A]

private theorem update {x : TM.Tape A} {y : Tape A} (eq : ∀ i, x.view i = y.nth i)
    (op : A × TM.Move) (i : ℤ) :
    (x.apply op).view i = ((move op.2).apply (y.write op.1)).nth i := by
  obtain ⟨w,m⟩ := op
  cases m <;> simp [TM.Tape.apply,TM.Move.shift,move,eq,sub_eq_add_neg]

theorem trace (rule : TM.Rule A Q I) {x z : TM.Config A Q I} {n : ℕ}
    (run : Trace (TM.advance rule) x n z) {y : MultiTapeCfg I A Q} (eq : Agrees x y) :
    ∃ w, runSteps (multiTapeStep (code rule)) n (some y) = some w ∧ Agrees z w := by
  induction run generalizing y with
  | nil => exact ⟨_,rfl,eq⟩
  | @cons x next z n step _ ih =>
    have reads : (fun i => (x.tape i).view 0) = fun i => (y.tapes i).head :=
      funext fun i => eq.2 i 0
    obtain ⟨⟨q,ops⟩,ruleAt,hnext⟩ := Option.map_eq_some_iff.mp step
    subst next
    have step' : multiTapeStep (code rule) y =
        some (multiTapeUpdate y q (fun i => (ops i).1) (fun i => move (ops i).2)) := by
      apply multiTapeStep_eq_some
      simp only [code,← eq.1,← reads,ruleAt,Option.map_some]
    obtain ⟨w,run,agrees⟩ := ih (y := multiTapeUpdate y q _ _)
      ⟨rfl,fun k i => update (eq.2 k) (ops k) i⟩
    refine ⟨w,?_,agrees⟩
    rw [Nat.add_comm,runSteps_succ_left,Option.bind_some,step']
    exact run

private theorem loaded (xs : List A) (i : ℤ) :
    (TM.Tape.loaded default xs).view i = (Tape.mk₁ xs).nth i := by
  cases i with
  | ofNat n =>
    change xs[n]?.getD default = (Tape.mk' (ListBlank.mk []) (ListBlank.mk xs)).nth (n:ℤ)
    simp [List.getI_eq_getElem?_getD]
  | negSucc n =>
    change default = (ListBlank.mk ([] : List A)).nth n
    simp

theorem haltsIn [Fintype A] [Fintype I] [DecidableEq I] [Fintype Q] (rule : TM.Rule A Q I)
    (input : I) (symbol : Bool → A) (hinj : Function.Injective symbol) (mark : ∀ b, symbol b ≠ default)
    (q : Q) (accept : Q → Bool) (xs : List Bool) {z : TM.Config A Q I} {n : ℕ}
    (run : Trace (TM.advance rule) (start input symbol q xs) n z) (halt : TM.advance rule z = none) :
    MultiTapeHaltsIn (machine rule input symbol hinj mark q accept) xs (accept z.pc) n := by
  let M := machine rule input symbol hinj mark q accept
  have init : Agrees (start input symbol q xs) (M.init xs) := by
    refine ⟨rfl,?_⟩
    intro i j
    change (TM.Tape.loaded default (if i = input then xs.map symbol else [])).view j =
      (if i = input then Tape.mk₁ (xs.map symbol) else Tape.mk₁ []).nth j
    split <;> apply loaded
  obtain ⟨w,hw,eq⟩ := trace rule run init
  refine ⟨n,le_rfl,w,hw,?_,congrArg accept eq.1.symm⟩
  apply (multiTapeStep_eq_none_iff (code rule) w).mpr
  have hh := Option.map_eq_none_iff.mp halt
  have reads : (fun i => (z.tape i).view 0) = fun i => (w.tapes i).head := funext fun i => eq.2 i 0
  change (rule w.q _).map _ = none
  rw [← eq.1,← reads,hh]; rfl

end OAI.Computability.MultitapeWeakETH.DecisionTapes
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StackDecision
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boolean decisions on finite stacks compiled to the Weak ETH tape clock -/

namespace OAI.Computability.MultitapeWeakETH.DecisionTapes

open DepthThreeLowerBound IntegerMultiplication
open scoped Classical
noncomputable section

variable {A Q I : Type}

theorem observe_trace (rule : TM.Rule A Q I) (answer : Q → (I → A) → Bool)
    {x y : TM.Config A Q I} {n : ℕ} (h : Trace (TM.advance rule) x n y) :
    Trace (TM.advance (observe rule answer)) (live x) n (live y) := by
  induction h with
  | nil => exact .nil _
  | @cons x y z n step _ ih =>
    apply Trace.cons _ ih
    obtain ⟨⟨q,op⟩,entry,hy⟩ := Option.map_eq_some_iff.mp step
    subst y
    simp [TM.advance,observe,live,entry]

theorem observe_halt (rule : TM.Rule A Q I) (answer : Q → (I → A) → Bool)
    (x : TM.Config A Q I) (hh : TM.advance rule x = none) :
    ∃ y, Trace (TM.advance (observe rule answer)) (live x) 1 y ∧
      TM.advance (observe rule answer) y = none ∧ y.pc = .inr (answer x.pc (fun i => (x.tape i).view 0)) := by
  have h := Option.map_eq_none_iff.mp hh
  let final : TM.Config A (Q ⊕ Bool) I := ⟨.inr (answer x.pc (fun i => (x.tape i).view 0)),
    fun i => (x.tape i).apply ((x.tape i).view 0,.stay)⟩
  refine ⟨final,Trace.single ?_,rfl,rfl⟩
  simp [TM.advance,live,observe,h,final]

/-- One fixed stack program, with acceptance tested from its final pc and
stack tops, gives one physical machine on raw binary input. Its clock is
twice the stack clock plus one transition to record the answer. -/
theorem compile_stack [Finite A] [Finite Q] [Finite I] [DecidableEq I]
    (rule : SM.Rule A Q I) (initial : Q) (input : I)
    (letter : Bool → A) (inj : Function.Injective letter) (answer : Q → (I → Option A) → Bool) :
    ∃ M : FiniteMultiTapeMachine, ∀ (bits : List Bool) (n : ℕ) (x : SM.Config A Q I),
      Trace (SM.advance rule) (SM.origin initial input (bits.map letter)) n x →
      SM.advance rule x = none → MultiTapeHaltsIn M bits (answer x.pc (SM.tops x)) (2*n+1) := by
  let _ : Inhabited (Option A) := ⟨none⟩
  let _ : Fintype A := Fintype.ofFinite _
  let _ : Fintype Q := Fintype.ofFinite _
  let _ : Fintype I := Fintype.ofFinite _
  let check (q : SM.PC A Q I) (top : I → Option A) := q.elim (fun p => answer p top) (fun _ => false)
  let prog := observe (SM.toTM rule) check
  let pc : SM.PC A Q I ⊕ Bool := .inl (.inl initial)
  let symbol := Option.some ∘ letter
  have hi : Function.Injective symbol := fun _ _ eq => inj (Option.some.inj eq)
  have mark (b) : symbol b ≠ default := Option.some_ne_none _
  let accept (q : SM.PC A Q I ⊕ Bool) := q.elim (fun _ => false) id
  let _ : Fintype (SM.PC A Q I ⊕ Bool) := Fintype.ofFinite _
  refine ⟨machine prog input symbol hi mark pc accept,?_⟩
  intro bits n x run stop
  let tapes := (start input symbol (Sum.inl initial : SM.PC A Q I) bits).tape
  have faithful : SM.faithful (SM.origin initial input (bits.map letter)).stack tapes := by
    intro i
    by_cases eq : i = input
    · simpa [tapes,start,SM.origin,eq,symbol,List.map_map,show (default : Option A) = none from rfl] using SM.display_loaded (bits.map letter)
    · simpa [tapes,start,SM.origin,eq,show (default : Option A) = none from rfl] using SM.display_loaded ([] : List A)
  obtain ⟨endTape,faithful',physical⟩ := SM.simulate run tapes faithful
  have stopped := SM.simulate_halt stop faithful'
  obtain ⟨final,last,halt,flag⟩ := observe_halt (SM.toTM rule) check _ stopped
  have obs := (observe_trace _ check physical).trans last
  have head : (fun i => (endTape i).view 0) = SM.tops x := by
    funext i; rw [faithful' i,SM.display_top]; rfl
  have correct : accept final.pc = answer x.pc (SM.tops x) := by
    rw [flag]; change answer x.pc _ = _; rw [head]
  exact correct ▸ haltsIn prog input symbol hi mark pc accept bits obs halt

end
end OAI.Computability.MultitapeWeakETH.DecisionTapes
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ProgramDecision
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed recursive register program decides on the Weak ETH tapes -/

namespace OAI.Computability.MultitapeWeakETH.DecisionTapes

open DepthThreeLowerBound IntegerMultiplication
open scoped Classical
noncomputable section

/-- Transfer charged program executions on raw binary input to a single
machine. On return the Boolean answer is a function of the first output
symbol, with the empty output handled by the same function. -/
theorem compile_program {A : Type} [Fintype A] (p : Prog A) (letter : Bool → A)
    (inj : Function.Injective letter) (answer : Option A → Bool) :
    ∃ M : FiniteMultiTapeMachine, ∀ (bits : List Bool) (n : ℕ) (r : Reg A),
      Prog.Run [] p (fun i => if i=0 then bits.map letter else []) n r →
      MultiTapeHaltsIn M bits (answer (r 0).head?) (2*n+1) := by
  let U := Prog.sites [] p
  let _ : Fintype (Prog.Ptr U) := Fintype.subtype U.toFinset (by simp)
  let _ : Fintype (Prog.Idx U) := Fintype.subtype (Prog.used U).toFinset (by simp)
  let reg : Prog.Idx U := ⟨0,by simp [Prog.used]⟩
  let initial : Prog.Pc U := if h : ([],p) ∈ U then some ⟨([],p),h⟩ else none
  let bit (b : Bool) : Prog.Sym U := .inl (letter b)
  let decode (z : Option (Prog.Sym U)) := z.bind fun a => a.elim some (fun _ => none)
  let read (_ : Prog.Pc U) (top : Prog.Ix U → Option (Prog.Sym U)) := answer (decode (top (some reg)))
  obtain ⟨M,works⟩ := compile_stack (Prog.compile U) initial (some reg) bit
    (fun _ _ h => inj (Sum.inl.inj h)) read
  refine ⟨M,?_⟩
  intro bits n r run
  have path := Prog.Run.compile_ok U run (fun _ h => h) (fun i => by simp) []
  let raw (i : ℕ) := if i=0 then bits.map letter else []
  have init : Prog.machine U initial raw [] = SM.origin initial (some reg) (bits.map bit) := by
    unfold Prog.machine SM.origin
    congr 1
    funext i
    cases i with
    | none => rfl
    | some j =>
      by_cases h : j=reg
      · subst j; simp [raw,reg,bit,List.map_map,Function.comp_def]
      · have ne : j.val ≠ 0 := fun eq => h (Subtype.ext eq)
        simp [raw,ne,h]
  change Trace _ (Prog.machine U initial raw []) _ _ at path
  rw [init] at path
  have result := works bits n (Prog.machine U none r []) path rfl
  convert! result using 2
  all_goals try with_reducible_and_instances rfl
  change (r 0).head? = decode ((r 0).map Sum.inl).head?
  cases r 0 <;> rfl

end
end OAI.Computability.MultitapeWeakETH.DecisionTapes
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EncodedDecision
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a charged decision on encoded words to the deterministic Weak ETH machine -/

namespace OAI.Computability.MultitapeWeakETH.DecisionTapes

open IntegerMultiplication Code DepthThreeLowerBound
open _root_.OAI.Computability.IntegerMultiplication.Interface (raw)
open _root_.OAI.Computability.IntegerMultiplication.Interface (codeY)
open _root_.OAI.Computability.IntegerMultiplication.Interface (inList_cost)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Ybase)
open _root_.OAI.Computability.IntegerMultiplication.Interface (frame)
noncomputable section

/-- Encoding a single raw Boolean input costs linear time. Reading the
Boolean result uses the observation included in the multitape compiler. -/
theorem compile_word_decision {I : Type} (scale : I → ℕ) (input : I → List Bool) (answer : I → Bool)
    (inputSize : Dom scale (fun i => (input i).length))
    (program : Task.BT scale (fun i => send (input i)) (fun i => send (answer i))) :
    ∃ (M : FiniteMultiTapeMachine) (time : I → ℕ), Dom scale time ∧
      ∀ i, MultiTapeHaltsIn M (input i) (answer i) (time i) := by
  classical
  obtain ⟨budget,small,c,C,checked⟩ := program
  let p := Prog.join (.tie codeY) c
  obtain ⟨M,compile⟩ := compile_program p Ltr.bit (fun _ _ => Ltr.bit.inj) observation
  have result (i : I) :
      ∃ t ≤ 2*(11*(input i).length+C*(budget i+1)+8)+1, MultiTapeHaltsIn M (input i) (answer i) t := by
    obtain ⟨j,hj,exec⟩ := checked i [] (fun _ => [])
    simp only [frame] at exec
    have sub := inList_cost _ _ [] [] 5 [] (Ybase []) (input i)
    simp only [List.append_nil] at sub
    have load := Prog.Run.tie sub
    have joined := Prog.Run.join load exec
    have done := compile (input i) _ _ joined
    refine ⟨_,?_,by simpa [raw,Interface.letters_word,Tree.spell,observation] using done⟩
    omega
  choose t h stop using result
  refine ⟨M,t,?_,stop⟩
  have cost := (((Dom.const scale 11).mul inputSize).add
    ((Dom.const scale C).mul (small.add (Dom.const scale 1)))).add (Dom.const scale 8)
  exact (((Dom.const scale 2).mul cost).add (Dom.const scale 1)).mono h

end
end OAI.Computability.MultitapeWeakETH.DecisionTapes
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SearchWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact real-power cutoff by integer comparisons -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open IntegerMultiplication Code Strip Staff Carry

private theorem test_poly (d : ℕ) : Poly (test d) := by
  have v : Realizes reg (fun q => q.1.length) := by
    change Poly (fun q : Tally × Tally => tally q.1.length)
    simpa only [recover_tally] using (Easy.fst (X:=Tally) (Y:=Tally)).poly
  have j : Realizes reg (fun q => q.2.length) := by
    change Poly (fun q : Tally × Tally => tally q.2.length)
    simpa only [recover_tally] using (Easy.snd (X:=Tally) (Y:=Tally)).poly
  have lim := (Figure.of_spoken v).repeated (Realizes.fix (d-1))
  have pow := (Figure.of_spoken (j.plus (Realizes.fix 1))).repeated (Realizes.fix d)
  obtain ⟨flag,hf,correct⟩ := lim.compare_ pow
  have prog : Poly flag := hf
  convert prog.compose Iter.negate.poly using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  specialize correct q
  unfold test
  cases e : flag q <;> simp_all

theorem searchWidth_poly (d : ℕ) : Poly (searchWidth d) :=
  ((Poly.identity.pair Iter.poly_line).compose (Poly.push [] [] (test_poly d))).compose
    ((Poly.filter id Poly.identity).compose (Easy.ruler Easy.identity).poly)

private theorem count_prefix (N m : ℕ) :
    ((List.ofFn (fun i : Fin N => decide (i.val < m))).filter id).length = min N m := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.filter_append,List.length_append]
    change ((List.ofFn (fun i : Fin n => decide (i.val < m))).filter id).length +
      ([decide (n < m)].filter id).length = _
    rw [ih]
    by_cases h : n < m <;> simp [h] <;> omega

private theorem test_iff (d N j : ℕ) (hd : 1<d) :
    (j+1)^d ≤ N^(d-1) ↔ j < ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊ := by
  have pos : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have exp : 1-1/(d:ℝ) = ((d-1:ℕ):ℝ)*(d:ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    field_simp
  rw [Nat.lt_iff_add_one_le,Nat.le_floor_iff (by positivity),exp,Real.rpow_mul (by positivity),
    Real.rpow_natCast,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) pos,Real.rpow_natCast]
  norm_cast

/-- The polynomial tape calculation produces the precise natural floor in
the outer history, shared assignment and local search bounds. -/
theorem searchWidth_eq (d N : ℕ) (hd : 1<d) :
    searchWidth d (tally N) = tally ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊ := by
  let m := ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊
  have le : m ≤ N := by
    by_cases hN : N=0
    · subst N
      have pos : (0:ℝ) < 1-1/(d:ℝ) := by
        have h : (1:ℝ)<d := by exact_mod_cast hd
        have := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) h
        linarith
      simp only [m,Nat.cast_zero]
      rw [Real.zero_rpow pos.ne',Nat.floor_zero]
    · exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
        (sub_le_self _ (by positivity)))
  rw [← recover_tally (searchWidth d (tally N))]
  simp only [searchWidth,ruler_length,Iter.lined,List.map_ofFn,Function.comp_def,test,tally_length,
    test_iff d N _ hd,count_prefix]
  exact congrArg tally (Nat.min_eq_right le)

end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SunflowerBranch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Literal-set sunflower branching

Concrete CNF children and their semantic union, together with the absorption
invariants used by the cumulative-insertion argument. Opposite polarities are
distinct literals; no variable-disjointness premise is used.
-/

namespace SubexponentialSAT.SunflowerBranch

open SubexponentialSAT.SAT

universe u
variable {V : Type u} [DecidableEq V]

theorem clause_union_true_iff (a : Assignment V) (C D : Clause V) :
    (C ∪ D).eval a = true ↔ C.eval a = true ∨ D.eval a = true := by
  simp only [Clause.eval_eq_true]
  constructor
  · rintro ⟨l, hl, ht⟩
    rcases Finset.mem_union.mp hl with hC | hD
    · exact Or.inl ⟨l, hC, ht⟩
    · exact Or.inr ⟨l, hD, ht⟩
  · rintro (⟨l, hl, ht⟩ | ⟨l, hl, ht⟩)
    · exact ⟨l, Finset.mem_union_left D hl, ht⟩
    · exact ⟨l, Finset.mem_union_right C hl, ht⟩

theorem cnf_union_true_iff (a : Assignment V) (F G : CNF V) :
    (F ∪ G).eval a = true ↔ F.eval a = true ∧ G.eval a = true := by
  simp only [CNF.eval_eq_true]
  constructor
  · intro h
    exact ⟨fun C hC => h C (Finset.mem_union_left G hC),
      fun C hC => h C (Finset.mem_union_right F hC)⟩
  · rintro ⟨hF, hG⟩ C hC
    rcases Finset.mem_union.mp hC with h | h
    · exact hF C h
    · exact hG C h

theorem clauses_true_iff (a : Assignment V) (H : Clause V) (P : CNF V) :
    (clauses H P).eval a = true ↔ H.eval a = true ∨ P.eval a = true := by
  constructor
  · intro h
    by_cases hH : H.eval a = true
    · exact Or.inl hH
    · right
      apply (CNF.eval_eq_true a P).mpr
      intro p hp
      have hc := (CNF.eval_eq_true a (clauses H P)).mp h (H ∪ p)
        (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      exact ((clause_union_true_iff a H p).mp hc).resolve_left hH
  · intro h
    apply (CNF.eval_eq_true a (clauses H P)).mpr
    intro C hC
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    apply (clause_union_true_iff a H p).mpr
    exact h.imp_right (fun hP => (CNF.eval_eq_true a P).mp hP p hp)

end SubexponentialSAT.SunflowerBranch

namespace SubexponentialSAT.SunflowerBranch

open SubexponentialSAT.SAT
universe u
variable {V : Type u} [DecidableEq V]

namespace Sunflower
variable {d : ℕ} (s : Sunflower V d)

private theorem union_singleton_eq_insert (F : CNF V) (C : Clause V) :
    F ∪ {C} = insert C F := by
  ext D
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  exact or_comm

end Sunflower
end SubexponentialSAT.SunflowerBranch

namespace SubexponentialSAT.SunflowerBranch
open SubexponentialSAT.SAT
universe u
variable {V : Type u} [DecidableEq V]

theorem antichain_normalize (F : CNF V) : Antichain (normalize F) :=
  antichain_absorb _

end SubexponentialSAT.SunflowerBranch

namespace SubexponentialSAT.SunflowerBranch

open SubexponentialSAT.SAT
open scoped BigOperators
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem literalMass_mono {F G : CNF V} (h : F ⊆ G) : literalMass F ≤ literalMass G :=
  Finset.sum_le_sum_of_subset h

theorem literalMass_absorb_le (F : CNF V) : literalMass (absorb F) ≤ literalMass F :=
  literalMass_mono (absorb_subset F)

theorem literalMass_union_le (F G : CNF V) :
    literalMass (F ∪ G) ≤ literalMass F + literalMass G := by
  calc
    literalMass (F ∪ G) ≤ literalMass (F ∪ G) + literalMass (F ∩ G) := Nat.le_add_right _ _
    _ = literalMass F + literalMass G := Finset.sum_union_inter

theorem literalMass_insert_le (F : CNF V) (C : Clause V) :
    literalMass (insert C F) ≤ literalMass F + C.card := by
  have heq : insert C F = F ∪ {C} := by
    ext D
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    exact or_comm
  rw [heq]
  simpa only [literalMass_singleton] using literalMass_union_le F {C}

theorem literalMass_sdiff {F S : CNF V} (h : S ⊆ F) :
    literalMass (F \ S) + literalMass S = literalMass F := Finset.sum_sdiff h

omit [DecidableEq V] in
theorem clause_card_le_literalMass {F : CNF V} {C : Clause V} (hC : C ∈ F) :
    C.card ≤ literalMass F := by
  have hsub : ({C} : CNF V) ⊆ F := Finset.singleton_subset_iff.mpr hC
  simpa only [literalMass_singleton] using literalMass_mono hsub

end SubexponentialSAT.SunflowerBranch

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNF
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.Encoding.formulaBitLength_eq _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_clauseNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_cnfNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.readNat_encodeCNF _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.check_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_difference _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_intersection _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.core_nonempty_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupClauses_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupLiterals_length _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Executable list operations for CNF formulas

These definitions use explicit finite lists and decidable literal comparisons.
The structural bounds count list elements or comparison invocations; they make
no assumption that an arbitrary `DecidableEq` comparison has unit bit cost.
-/

namespace SubexponentialSAT.ExecCNF

universe u

variable {α : Type u} [DecidableEq α]

theorem dedupLiterals_length_le (C : Clause α) : (dedupLiterals C).length ≤ C.length := by
  induction C with
  | nil => simp [dedupLiterals]
  | cons x xs ih =>
    by_cases h : contains x xs = true
    · simpa [dedupLiterals, h] using ih.trans (Nat.le_succ _)
    · simpa [dedupLiterals, h] using Nat.succ_le_succ ih

end SubexponentialSAT.ExecCNF

namespace SubexponentialSAT.ExecCNF
universe u
variable {α : Type u} [DecidableEq α]

theorem formulaSet_filter (F : Formula α) (p : Clause α → Bool)
    (q : Finset α → Prop) [DecidablePred q]
    (hp : ∀ C, p C = true ↔ q (clauseSet C)) :
    formulaSet (F.filter p) = (formulaSet F).filter q := by
  ext C
  simp only [mem_formulaSet, Finset.mem_filter]
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨hD, htest⟩ := List.mem_filter.mp hD
    exact ⟨⟨D, hD, rfl⟩, (hp D).mp htest⟩
  · rintro ⟨⟨D, hD, rfl⟩, hq⟩
    exact ⟨D, List.mem_filter.mpr ⟨hD, (hp D).mpr hq⟩, rfl⟩

@[simp] theorem formulaSet_removeTautologies (neg : α → α) (F : Formula α) :
    formulaSet (removeTautologies neg F) =
      (formulaSet F).filter (fun C => ¬ ∃ x ∈ C, neg x ∈ C) := by
  apply formulaSet_filter
  intro C
  simp only [not_true_iff, tautology_true]

@[simp] theorem formulaSet_absorb (F : Formula α) :
    formulaSet (absorb F) =
      (formulaSet F).filter (fun C => ¬ ∃ D ∈ formulaSet F, D ⊂ C) := by
  change formulaSet ((dedupClauses F).filter _) = _
  rw [formulaSet_filter (dedupClauses F) _
    (fun C => ¬ ∃ D ∈ formulaSet F, D ⊂ C)]
  · rw [formulaSet_dedupClauses]
  · intro C
    simp only [not_true_iff, any_strictSubset_true]

@[simp] theorem formulaSet_eraseClauses (F S : Formula α) :
    formulaSet (eraseClauses F S) = formulaSet F \ formulaSet S := by
  unfold eraseClauses
  rw [formulaSet_filter F _ (fun C => C ∉ formulaSet S)]
  · ext C
    simp
  · intro C
    simp only [not_true_iff, any_equivalent_true]

theorem dedupClauses_subset (F : Formula α) : dedupClauses F ⊆ F := by
  intro C hC
  induction F with
  | nil => simp [dedupClauses] at hC
  | cons D F ih =>
    by_cases h : F.any (fun E => equivalent D E) = true
    · have htail : C ∈ dedupClauses F := by simpa [dedupClauses, h] using hC
      exact List.mem_cons_of_mem D (ih htail)
    · have hsplit : C = D ∨ C ∈ dedupClauses F := by simpa [dedupClauses, h] using hC
      exact hsplit.elim (fun h => h ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem D (ih h))

theorem absorb_subset (F : Formula α) : absorb F ⊆ F := by
  intro C hC
  exact dedupClauses_subset F (List.mem_filter.mp hC).1

section SAT
variable {V : Type u} [DecidableEq V]

@[simp] theorem absorb_set (F : Formula (SubexponentialSAT.SAT.Literal V)) :
    formulaSet (absorb F) = SubexponentialSAT.SAT.absorb (formulaSet F) := formulaSet_absorb F

@[simp] theorem normalize_set (F : Formula (SubexponentialSAT.SAT.Literal V)) :
    formulaSet (normalize SubexponentialSAT.SAT.Literal.negate F) = SubexponentialSAT.SAT.normalize (formulaSet F) := by
  simp only [normalize, absorb_set, formulaSet_removeTautologies, formulaSet_cleanLiterals]
  rfl

end SAT
end SubexponentialSAT.ExecCNF

namespace SubexponentialSAT.ExecCNF
universe u
variable {α : Type u} [DecidableEq α]

theorem absorb_map_nodup (F : Formula α) : ((absorb F).map clauseSet).Nodup := by
  apply List.Sublist.nodup _ (dedupClauses_map_nodup F)
  exact List.Sublist.map clauseSet List.filter_sublist

theorem normalize_map_nodup (neg : α → α) (F : Formula α) :
    ((normalize neg F).map clauseSet).Nodup := absorb_map_nodup _

theorem normalize_literal_nodup (neg : α → α) (F : Formula α) :
    ∀ C ∈ normalize neg F, C.Nodup := by
  intro C hC
  have h1 := absorb_subset _ hC
  have h2 := (List.mem_filter.mp h1).1
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h2
  exact dedupLiterals_nodup D

end SubexponentialSAT.ExecCNF

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_CNFNormalize
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_difference _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_intersection _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.core_nonempty_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupClauses_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupLiterals_length _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Raw input normalization for the frozen counting manuscript, lines 1758–1762.
The ambient type remains `Fin n` throughout, including unused variables.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : ℕ}

/-- No variable restriction or unit propagation occurs in this normalization. -/
theorem rawCount_normalize (F : RawCNF n) :
    rawCount (ExecCNF.normalize SAT.Literal.negate F) = rawCount F := by
  simp only [rawCount, ExecCNF.normalize_set, SAT.count_normalize]

theorem normalize_width_le (F : RawCNF n) {k : ℕ}
    (h : ∀ C ∈ F, C.length ≤ k) :
    ∀ C ∈ ExecCNF.normalize SAT.Literal.negate F, C.length ≤ k := by
  intro C hC
  have h₁ := ExecCNF.absorb_subset _ hC
  have h₂ := (List.mem_filter.mp h₁).1
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h₂
  exact (ExecCNF.dedupLiterals_length_le D).trans (h D hD)

private theorem encodeList_length_perm {α : Type*} (enc : α → List Bool)
    {as bs : List α} (h : as.Perm bs) :
    (Encoding.encodeList enc as).length = (Encoding.encodeList enc bs).length := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [Encoding.length_encodeList_cons, ih]
  | swap a b as => simp only [Encoding.length_encodeList_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem encodeList_length_map_congr {α β γ : Type*}
    (enc₁ : β → List Bool) (enc₂ : γ → List Bool) (f : α → β) (g : α → γ)
    (as : List α) (h : ∀ a ∈ as, (enc₁ (f a)).length = (enc₂ (g a)).length) :
    (Encoding.encodeList enc₁ (as.map f)).length =
      (Encoding.encodeList enc₂ (as.map g)).length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, Encoding.length_encodeList_cons]
      rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- Sorting literals and clauses changes their order but not the serialized size.
The hypotheses exclude both literal repetitions and semantically duplicate clauses. -/
theorem encodeRawCNFBody_length_eq (F : RawCNF n)
    (hC : ∀ C ∈ F, C.Nodup) (hF : (F.map ExecCNF.clauseSet).Nodup) :
    (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
      (F.map (List.map Encoding.literalCode))).length =
      (Encoding.encodeCNFBody (ExecCNF.formulaSet F)).length := by
  have hclause (C : List (SAT.Literal (Fin n))) (h : C ∈ F) :
      (C.map Encoding.literalCode).Perm (Encoding.clauseNumbers (ExecCNF.clauseSet C)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
      ((hC C h).map Encoding.literalCode_injective) (Finset.sort_nodup _ _)
    ext i
    simp [ExecCNF.clauseSet]
  have hformula : ((F.map ExecCNF.clauseSet).map Encoding.clauseNumbers).Perm
      (Encoding.cnfNumbers (ExecCNF.formulaSet F)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
      (hF.map Encoding.clauseNumbers_injective) (Finset.sort_nodup _ _)
    ext C
    simp [ExecCNF.formulaSet]
  calc
    (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
        (F.map (List.map Encoding.literalCode))).length =
        (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
          ((F.map ExecCNF.clauseSet).map Encoding.clauseNumbers)).length := by
      rw [List.map_map]
      apply encodeList_length_map_congr
      intro C h
      exact encodeList_length_perm Encoding.encodeNat (hclause C h)
    _ = (Encoding.encodeCNFBody (ExecCNF.formulaSet F)).length :=
      encodeList_length_perm _ hformula

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StackRoutines
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-alphabet stack routines

This module records stack-state transformations and proves instruction traces
for concrete programs over Boolean stacks. The number of symbols in a stack is
runtime data; no growing alphabet is used.
-/

namespace SubexponentialSAT.StackRoutines

universe u

open BitProgram

theorem readRegs_reset {r : ℕ} (regs : Fin r → Bool) (value present : Fin r)
    (top : Option Bool) :
    readRegs (readRegs regs value present top) value present none =
      readRegs regs value present none := by
  funext j
  by_cases hp : j = present
  · subst j; simp [readRegs]
  · by_cases hv : j = value
    · subst j; simp [readRegs, hp]
    · simp [readRegs, hp, hv]

/-- Exact execution of the two-instruction clear loop. Local code equations
allow the routine to be placed inside any finite caller program. -/
theorem clear_trace_aux {r s l : ℕ} (p : Program r s l)
    (src : Fin s) (value present : Fin r) (loop check exit : Fin l)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present loop exit)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (2 * xs.length + 2) ⟨some loop, regs, stk⟩
      (clearResult exit src value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      refine .cons (b := ⟨some check, readRegs regs value present none,
        clearStacks src stk⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs, clearStacks]
      · refine .cons (b := clearResult exit src value present regs stk) ?_ (.refl _)
        simp [step, hcheck, execInstr, readRegs_present, clearResult]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk' := Function.update stk src xs
      have hxs' : stk' src = xs := by simp [stk']
      have ht := ih regs' stk' hxs'
      have ht' : Trace p (2 * xs.length + 2) ⟨some loop, regs', stk'⟩
          (clearResult exit src value present regs stk) := by
        simpa only [clearResult, regs', readRegs_reset, stk', clearStacks,
          Function.update_idem] using ht
      have total : Trace p (2 * xs.length + 2 + 1 + 1) ⟨some loop, regs, stk⟩
          (clearResult exit src value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk'⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk']
        · refine .cons (b := ⟨some loop, regs', stk'⟩) ?_ ht'
          simp [step, hcheck, execInstr, regs', readRegs_present]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem clear_trace {r s l : ℕ} (p : Program r s l)
    (src : Fin s) (value present : Fin r) (loop check exit : Fin l)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present loop exit)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (2 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (clearResult exit src value present regs stk) :=
  clear_trace_aux p src value present loop check exit hloop hcheck _ regs stk rfl

theorem clearProgram_trace {r s : ℕ} (src : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace (clearProgram src value present) (2 * (stk src).length + 2)
      ⟨some 0, regs, stk⟩ (clearResult 2 src value present regs stk) :=
  clear_trace _ src value present 0 1 2 rfl rfl regs stk

theorem transferStacks_cons_step {S : Type u} [DecidableEq S]
    (src dst : S) (stk : Stacks S) (a : Bool) (xs : List Bool)
    (hsd : src ≠ dst) (hxs : stk src = a :: xs) :
    transferStacks src dst
        (Function.update (Function.update stk src xs) dst (a :: stk dst)) =
      transferStacks src dst stk := by
  funext j
  by_cases hd : j = dst
  · subst j
    simp [transferStacks, hsd, hxs, List.reverse_cons, List.append_assoc]
  · by_cases hs : j = src
    · subst j
      simp [transferStacks, hsd ]
    · simp [transferStacks, hs, hd]

/-- A concrete transfer loop, with one pop, one branch, and one push per bit.
The final empty read and branch account for the additional two transitions. -/
theorem transfer_trace_aux {r s l : ℕ} (p : Program r s l)
    (src dst : Fin s) (value present : Fin r) (loop check put exit : Fin l)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put exit)
    (hput : p.code put = .push dst value loop)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (3 * xs.length + 2) ⟨some loop, regs, stk⟩
      (transferResult exit src dst value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      have hst : transferStacks src dst stk = Function.update stk src [] := by
        funext j
        by_cases hd : j = dst
        · subst j; simp [transferStacks, hxs, hsd.symm]
        · simp [transferStacks, hd]
      refine .cons (b := ⟨some check, readRegs regs value present none,
        Function.update stk src []⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs]
      · refine .cons (b := transferResult exit src dst value present regs stk) ?_ (.refl _)
        simp [step, hcheck, execInstr, transferResult, hst, readRegs_present]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk₁ := Function.update stk src xs
      let stk₂ := Function.update stk₁ dst (a :: stk dst)
      have hxs' : stk₂ src = xs := by simp [stk₂, stk₁, hsd]
      have ht := ih regs' stk₂ hxs'
      have hst : transferStacks src dst stk₂ = transferStacks src dst stk :=
        transferStacks_cons_step src dst stk a xs hsd hxs
      have ht' : Trace p (3 * xs.length + 2) ⟨some loop, regs', stk₂⟩
          (transferResult exit src dst value present regs stk) := by
        simpa only [transferResult, regs', readRegs_reset, hst] using ht
      have total : Trace p (3 * xs.length + 2 + 1 + 1 + 1) ⟨some loop, regs, stk⟩
          (transferResult exit src dst value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk₁⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk₁]
        · refine .cons (b := ⟨some put, regs', stk₁⟩) ?_ ?_
          · simp [step, hcheck, execInstr, regs', readRegs_present]
          · refine .cons (b := ⟨some loop, regs', stk₂⟩) ?_ ht'
            simp [step, hput, execInstr, regs', stk₂, stk₁,
              readRegs_value, hvp, hsd.symm]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem transfer_trace {r s l : ℕ} (p : Program r s l)
    (src dst : Fin s) (value present : Fin r) (loop check put exit : Fin l)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put exit)
    (hput : p.code put = .push dst value loop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (3 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (transferResult exit src dst value present regs stk) :=
  transfer_trace_aux p src dst value present loop check put exit hsd hvp
    hloop hcheck hput _ regs stk rfl

theorem transferProgram_trace {r s : ℕ} (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace (transferProgram src dst value present) (3 * (stk src).length + 2)
      ⟨some 0, regs, stk⟩ (transferResult 3 src dst value present regs stk) :=
  transfer_trace _ src dst value present 0 1 2 3 hsd hvp rfl rfl rfl regs stk

theorem fanoutStacks_cons_step {S : Type u} [DecidableEq S]
    (src dst₁ dst₂ : S) (stk : Stacks S) (a : Bool) (xs : List Bool)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂)
    (hxs : stk src = a :: xs) :
    fanoutStacks src dst₁ dst₂
        (Function.update
          (Function.update (Function.update stk src xs) dst₁ (a :: stk dst₁))
          dst₂ (a :: stk dst₂)) =
      fanoutStacks src dst₁ dst₂ stk := by
  funext j
  by_cases hj₂ : j = dst₂
  · subst j
    simp [fanoutStacks, h₁, h₂, h₁₂,
      hxs, List.reverse_cons, List.append_assoc]
  · by_cases hj₁ : j = dst₁
    · subst j
      simp [fanoutStacks, h₁, h₂, h₁₂,
        hxs, List.reverse_cons, List.append_assoc]
    · by_cases hjs : j = src
      · subst j
        simp [fanoutStacks, h₁, h₂, h₁₂]
      · simp [fanoutStacks, hj₁, hj₂, hjs]

/-- Pop one source and push its bits onto two destinations, using four actual
instructions per nonempty iteration. -/
theorem fanout_trace_aux {r s l : ℕ} (p : Program r s l)
    (src dst₁ dst₂ : Fin s) (value present : Fin r)
    (loop check put₁ put₂ exit : Fin l)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put₁ exit)
    (hput₁ : p.code put₁ = .push dst₁ value put₂)
    (hput₂ : p.code put₂ = .push dst₂ value loop)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (4 * xs.length + 2) ⟨some loop, regs, stk⟩
      (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      have hst : fanoutStacks src dst₁ dst₂ stk = Function.update stk src [] := by
        funext j
        by_cases hj₂ : j = dst₂
        · subst j; simp [fanoutStacks, hxs, h₂.symm]
        · by_cases hj₁ : j = dst₁
          · subst j; simp [fanoutStacks, hxs, h₁.symm, h₁₂]
          · simp [fanoutStacks, hj₁, hj₂]
      refine .cons (b := ⟨some check, readRegs regs value present none,
        Function.update stk src []⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs]
      · refine .cons (b := fanoutResult exit src dst₁ dst₂ value present regs stk)
          ?_ (.refl _)
        simp [step, hcheck, execInstr, fanoutResult, hst, readRegs_present]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk₁ := Function.update stk src xs
      let stk₂ := Function.update stk₁ dst₁ (a :: stk dst₁)
      let stk₃ := Function.update stk₂ dst₂ (a :: stk dst₂)
      have hxs' : stk₃ src = xs := by simp [stk₃, stk₂, stk₁, h₁, h₂]
      have ht := ih regs' stk₃ hxs'
      have hst : fanoutStacks src dst₁ dst₂ stk₃ = fanoutStacks src dst₁ dst₂ stk :=
        fanoutStacks_cons_step src dst₁ dst₂ stk a xs h₁ h₂ h₁₂ hxs
      have ht' : Trace p (4 * xs.length + 2) ⟨some loop, regs', stk₃⟩
          (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
        simpa only [fanoutResult, regs', readRegs_reset, hst] using ht
      have total : Trace p (4 * xs.length + 2 + 1 + 1 + 1 + 1) ⟨some loop, regs, stk⟩
          (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk₁⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk₁]
        · refine .cons (b := ⟨some put₁, regs', stk₁⟩) ?_ ?_
          · simp [step, hcheck, execInstr, regs', readRegs_present]
          · refine .cons (b := ⟨some put₂, regs', stk₂⟩) ?_ ?_
            · simp [step, hput₁, execInstr, regs', stk₂, stk₁,
                readRegs_value, hvp, h₁.symm]
            · refine .cons (b := ⟨some loop, regs', stk₃⟩) ?_ ht'
              simp [step, hput₂, execInstr, regs', stk₃, stk₂, stk₁,
                readRegs_value, hvp, h₂.symm, h₁₂.symm]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem fanout_trace {r s l : ℕ} (p : Program r s l)
    (src dst₁ dst₂ : Fin s) (value present : Fin r)
    (loop check put₁ put₂ exit : Fin l)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put₁ exit)
    (hput₁ : p.code put₁ = .push dst₁ value put₂)
    (hput₂ : p.code put₂ = .push dst₂ value loop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (4 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (fanoutResult exit src dst₁ dst₂ value present regs stk) :=
  fanout_trace_aux p src dst₁ dst₂ value present loop check put₁ put₂ exit
    h₁ h₂ h₁₂ hvp hloop hcheck hput₁ hput₂ _ regs stk rfl

theorem fanout_after_transfer_eq_copy {S : Type u} [DecidableEq S]
    (src dst tmp : S) (stk : Stacks S)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (htmp : stk tmp = []) :
    fanoutStacks tmp src dst (transferStacks src tmp stk) = copyStacks src dst stk := by
  funext j
  by_cases hd : j = dst
  · subst j
    simp [fanoutStacks, transferStacks, copyStacks, hst,
      hsd.symm, htd.symm, htmp]
  · by_cases hs : j = src
    · subst j
      simp [fanoutStacks, transferStacks, copyStacks, hsd, hst,
        hsd.symm, htd.symm, htmp]
    · by_cases ht : j = tmp
      · subst j
        simp [fanoutStacks, transferStacks, copyStacks, hst, htd,
          hsd.symm, hst.symm, htd.symm, htmp]
      · simp [fanoutStacks, transferStacks, copyStacks, hd, hs, ht]

/-- Preserving copy through one initially empty temporary stack. The source is
restored; its original word is prefixed in forward order to the destination. -/
theorem copy_trace {r s l : ℕ} (p : Program r s l)
    (src dst tmp : Fin s) (value present : Fin r)
    (moveLoop moveCheck movePut copyLoop copyCheck copyPut₁ copyPut₂ exit : Fin l)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (hm₀ : p.code moveLoop = .pop src value present moveCheck)
    (hm₁ : p.code moveCheck = .branch present movePut copyLoop)
    (hm₂ : p.code movePut = .push tmp value moveLoop)
    (hc₀ : p.code copyLoop = .pop tmp value present copyCheck)
    (hc₁ : p.code copyCheck = .branch present copyPut₁ exit)
    (hc₂ : p.code copyPut₁ = .push src value copyPut₂)
    (hc₃ : p.code copyPut₂ = .push dst value copyLoop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Trace p (7 * (stk src).length + 4) ⟨some moveLoop, regs, stk⟩
      (copyResult exit src dst value present regs stk) := by
  have move := transfer_trace p src tmp value present moveLoop moveCheck movePut copyLoop
    hst hvp hm₀ hm₁ hm₂ regs stk
  have copy := fanout_trace p tmp src dst value present copyLoop copyCheck copyPut₁ copyPut₂ exit
    hst.symm htd hsd hvp hc₀ hc₁ hc₂ hc₃ (readRegs regs value present none)
    (transferStacks src tmp stk)
  have hlen : (transferStacks src tmp stk tmp).length = (stk src).length := by
    simp [transferStacks, htmp]
  have hfinal := fanout_after_transfer_eq_copy src dst tmp stk hsd hst htd htmp
  have copy' : Trace p (4 * (stk src).length + 2)
      (transferResult copyLoop src tmp value present regs stk)
      (copyResult exit src dst value present regs stk) := by
    simpa only [hlen, transferResult, fanoutResult, copyResult, readRegs_reset, hfinal] using copy
  have total := move.trans copy'
  convert total using 1 <;> first | (with_reducible_and_instances rfl) | (omega)

theorem copyProgram_trace {r s : ℕ} (src dst tmp : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Trace (copyProgram src dst tmp value present) (7 * (stk src).length + 4)
      ⟨some 0, regs, stk⟩ (copyResult 7 src dst value present regs stk) :=
  copy_trace _ src dst tmp value present 0 1 2 3 4 5 6 7 hsd hst htd hvp
    rfl rfl rfl rfl rfl rfl rfl regs stk htmp

theorem three_transfers_eq_reverse {S : Type u} [DecidableEq S]
    (src tmp₁ tmp₂ : S) (stk : Stacks S)
    (h₁ : src ≠ tmp₁) (h₂ : src ≠ tmp₂) (h₁₂ : tmp₁ ≠ tmp₂)
    (htmp₁ : stk tmp₁ = []) (htmp₂ : stk tmp₂ = []) :
    transferStacks tmp₂ src (transferStacks tmp₁ tmp₂ (transferStacks src tmp₁ stk)) =
      reverseStacks src stk := by
  funext j
  by_cases hs : j = src
  · subst j
    simp [transferStacks, reverseStacks, h₁, h₂, h₂.symm, h₁₂.symm,
      htmp₁, htmp₂]
  · by_cases ht₁ : j = tmp₁
    · subst j
      simp [transferStacks, reverseStacks, h₁, h₂, h₁₂, h₁.symm, h₂.symm, h₁₂.symm,
        htmp₁, htmp₂]
    · by_cases ht₂ : j = tmp₂
      · subst j
        simp [transferStacks, reverseStacks, h₁, h₂, h₂.symm, h₁₂.symm,
          htmp₁, htmp₂]
      · simp [transferStacks, reverseStacks, hs, ht₁, ht₂]

theorem reverseProgram_trace {r s : ℕ} (src tmp₁ tmp₂ : Fin s) (value present : Fin r)
    (h₁ : src ≠ tmp₁) (h₂ : src ≠ tmp₂) (h₁₂ : tmp₁ ≠ tmp₂) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (htmp₁ : stk tmp₁ = []) (htmp₂ : stk tmp₂ = []) :
    Trace (reverseProgram src tmp₁ tmp₂ value present) (9 * (stk src).length + 6)
      ⟨some 0, regs, stk⟩ (reverseResult 9 src value present regs stk) := by
  let p := reverseProgram src tmp₁ tmp₂ value present
  let regs₁ := readRegs regs value present none
  let regs₂ := readRegs regs₁ value present none
  let stk₁ := transferStacks src tmp₁ stk
  let stk₂ := transferStacks tmp₁ tmp₂ stk₁
  have t₁ := transfer_trace p src tmp₁ value present 0 1 2 3 h₁ hvp
    rfl rfl rfl regs stk
  have t₂ := transfer_trace p tmp₁ tmp₂ value present 3 4 5 6 h₁₂ hvp
    rfl rfl rfl regs₁ stk₁
  have t₃ := transfer_trace p tmp₂ src value present 6 7 8 9 h₂.symm hvp
    rfl rfl rfl regs₂ stk₂
  have hlen₁ : (stk₁ tmp₁).length = (stk src).length := by
    simp [stk₁, transferStacks, htmp₁]
  have hlen₂ : (stk₂ tmp₂).length = (stk src).length := by
    simp [stk₂, stk₁, transferStacks, h₁₂.symm, h₂.symm, htmp₁, htmp₂]
  have hfinal := three_transfers_eq_reverse src tmp₁ tmp₂ stk h₁ h₂ h₁₂ htmp₁ htmp₂
  have total := (t₁.trans t₂).trans t₃
  have total' : Trace p
      ((3 * (stk src).length + 2 + (3 * (stk src).length + 2)) +
        (3 * (stk src).length + 2))
      ⟨some 0, regs, stk⟩ (reverseResult 9 src value present regs stk) := by
    simpa only [hlen₁, hlen₂, transferResult, reverseResult, regs₂, regs₁,
      readRegs_reset, stk₂, stk₁, hfinal] using total
  convert total' using 1 <;> first | (with_reducible_and_instances rfl) | (omega)

/-- A routine boundary can be turned into a terminating execution by executing
the caller's halt instruction, with exactly one additional transition. -/
theorem halt_after_trace {r s l : ℕ} (p : Program r s l) {n : ℕ}
    {start finish : Cfg r s l} (h : Trace p n start finish) (label : Fin l)
    (hpc : finish.pc = some label) (hcode : p.code label = .halt) :
    Trace p (n + 1) start {finish with pc := none} :=
  h.trans (.cons (step_code p finish label .halt hpc hcode) (.refl _))

end SubexponentialSAT.StackRoutines

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Extensional frame rules for connecting finite programs on fixed ports. -/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

/-- Identify an embedded configuration by its assigned ports and its frame.
This is a proof rule; the executable table uses the finite port maps directly. -/
theorem embedCfg_eq_of_ports {r s l R S L : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L))
    (frame target : Cfg R S L) (source : Cfg r s l)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    (hpc : relocatePc label returnPc source.pc = target.pc)
    (hreg : ∀ i, target.regs (register i) = source.regs i)
    (hregFrame : ∀ i, (¬ ∃ j, register j = i) → target.regs i = frame.regs i)
    (hstack : ∀ i, target.stacks (stack i) = source.stacks i)
    (hstackFrame : ∀ i, (¬ ∃ j, stack j = i) → target.stacks i = frame.stacks i) :
    embedCfg register stack label returnPc frame source = target := by
  have hregs : (embedCfg register stack label returnPc frame source).regs = target.regs := by
    funext i
    classical
    by_cases hi : ∃ j, register j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (embedCfg_register register stack label returnPc frame source hr j).trans
        (hreg j).symm
    · exact (embedCfg_register_frame register stack label returnPc frame source i hi).trans
        (hregFrame i hi).symm
  have hstacks : (embedCfg register stack label returnPc frame source).stacks = target.stacks := by
    funext i
    classical
    by_cases hi : ∃ j, stack j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (embedCfg_stack register stack label returnPc frame source hs j).trans
        (hstack j).symm
    · exact (embedCfg_stack_frame register stack label returnPc frame source i hi).trans
        (hstackFrame i hi).symm
  cases target
  cases he : embedCfg register stack label returnPc frame source
  simp_all [embedCfg]

end SubexponentialSAT.ProgramLinking

namespace SubexponentialSAT.StructuredCalls

/-- The corresponding data-only frame rule for structured subroutine calls. -/
theorem embedState_eq_of_ports {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame target : State R S) (source : State r s)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    (hreg : ∀ i, target.regs (register i) = source.regs i)
    (hregFrame : ∀ i, (¬ ∃ j, register j = i) → target.regs i = frame.regs i)
    (hstack : ∀ i, target.stacks (stack i) = source.stacks i)
    (hstackFrame : ∀ i, (¬ ∃ j, stack j = i) → target.stacks i = frame.stacks i) :
    embedState register stack frame source = target := by
  have h := ProgramLinking.embedCfg_eq_of_ports register stack (id : Fin 1 → Fin 1) none
    (frame.withPC none) (target.withPC none) (source.withPC none) hr hs rfl
    hreg hregFrame hstack hstackFrame
  exact congrArg StructuredProgram.State.ofCfg h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CounterForPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# A finite binary-counted callback loop

The loop bound lives on a little-endian Boolean stack.  Fixed finite subroutines
perform zero testing and decrement, and an arbitrary fixed command is the loop
body.  The body may overwrite every register.  All measured evaluations below
compile to traces of a finite instruction table; proof-level state embeddings
are never used as executable instructions.
-/

namespace SubexponentialSAT.CounterForPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredProgram SubexponentialSAT.CounterPrograms

variable {R S : ℕ}

@[simp] theorem install_register (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) (i : Fin 3) :
    (install p d b present flag xs ys).regs (p.register i) =
      counterRegs b present flag i :=
  StructuredCalls.embedState_register _ _ _ _ p.register.injective i

@[simp] theorem install_counter (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) :
    (install p d b present flag xs ys).stacks p.counter = xs :=
  StructuredCalls.embedState_stack _ _ _ _ (stackPorts p).injective 0

@[simp] theorem install_scratch (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) :
    (install p d b present flag xs ys).stacks p.scratch = ys :=
  StructuredCalls.embedState_stack _ _ _ _ (stackPorts p).injective 1

@[simp] theorem testResult_flag (p : Ports R S) (d : Data R S) :
    (testResult p d).regs (p.register 2) = !(isZero (d.stacks p.counter)) := by
  simp only [testResult, Atom.eval, State.ofCfg, Atom.instr, execInstr, Function.update_self]
  simp [zeroResult]

@[simp] theorem decrementResult_counter (p : Ports R S) (d : Data R S) :
    (decrementResult p d).stacks p.counter = ripple false (d.stacks p.counter) :=
  install_counter p d _ _ _ _ _

@[simp] theorem decrementResult_scratch (p : Ports R S) (d : Data R S) :
    (decrementResult p d).stacks p.scratch = [] := install_scratch p d _ _ _ _ _

end SubexponentialSAT.CounterForPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ListRegisterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Unbounded Boolean-list registers implemented by finite programs

Logical words are Boolean stacks.  Three fixed scratch stacks suffice for
alias-safe word assignment, prefixing, and appending; all are restored empty.
The programs below contain only the existing finite Boolean/stack instructions.
Every stated cost is proved by an actual execution trace.
-/

namespace SubexponentialSAT.ListRegisterProgram

open BitProgram StackRoutines ProgramLinking

theorem clear_run {r s : ℕ} (src : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Run (clearProgram src value present) (2 * (stk src).length + 3)
      regs stk (readRegs regs value present none) (clearStacks src stk) := by
  have h := halt_after_trace _ (clearProgram_trace src value present regs stk) 2 rfl rfl
  simpa [Run, clearProgram, clearResult, Nat.add_assoc] using h

theorem transfer_run {r s : ℕ} (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Run (transferProgram src dst value present) (3 * (stk src).length + 3)
      regs stk (readRegs regs value present none) (transferStacks src dst stk) := by
  have h := halt_after_trace _ (transferProgram_trace src dst value present hsd hvp regs stk)
    3 rfl rfl
  simpa [Run, transferProgram, transferResult, Nat.add_assoc] using h

theorem copy_run {r s : ℕ} (src dst tmp : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Run (copyProgram src dst tmp value present) (7 * (stk src).length + 5)
      regs stk (readRegs regs value present none) (copyStacks src dst stk) := by
  have h := halt_after_trace _ (copyProgram_trace src dst tmp value present
    hsd hst htd hvp regs stk htmp) 7 rfl rfl
  simpa [Run, copyProgram, copyResult, Nat.add_assoc] using h

end SubexponentialSAT.ListRegisterProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BranchTree
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Counting binary branch-tree paths

False labels an A edge and true labels a B edge. A word is encoded injectively
by its length and the finite set of positions occupied by B. This proves the
finite counting step in Appendix A.3 without any analytic hypotheses.
-/

namespace SubexponentialSAT.BranchTree

open Finset
open scoped BigOperators

/-- The B-position set is contained in the range of the path length. -/
theorem bPositions_subset (p : List Bool) : bPositions p ⊆ range p.length :=
  filter_subset _ _

/-- Depth and B positions determine every edge of a binary path. -/
theorem eq_of_length_bPositions_eq {p q : List Bool}
    (hlen : p.length = q.length) (hpos : bPositions p = bPositions q) : p = q := by
  apply List.ext_getElem hlen
  intro i hp hq
  have he : (p[i]'hp = true) ↔ (q[i]'hq = true) := by
    have hm : i ∈ bPositions p ↔ i ∈ bPositions q := by rw [hpos]
    simpa [mem_bPositions, hp, hq, List.getElem?_eq_getElem] using hm
  cases hvp : p[i]'hp <;> cases hvq : q[i]'hq <;> simp_all

theorem pathCode_injective : Function.Injective pathCode := by
  intro p q h
  exact eq_of_length_bPositions_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem mem_positionSets {D R : ℕ} {s : Finset ℕ} :
    s ∈ positionSets D R ↔ s ⊆ range D ∧ s.card ≤ R := by
  simp only [positionSets, mem_biUnion, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨r, hr, hs, he⟩
    exact ⟨hs, he ▸ Nat.le_of_lt_succ hr⟩
  · rintro ⟨hs, hc⟩
    exact ⟨s.card, Nat.lt_succ_of_le hc, hs, rfl⟩

theorem card_positionSets_le (D R : ℕ) :
    (positionSets D R).card ≤ ∑ r ∈ range (R + 1), D.choose r := by
  calc
    (positionSets D R).card ≤
        ∑ r ∈ range (R + 1), ((range D).powersetCard r).card := card_biUnion_le
    _ = ∑ r ∈ range (R + 1), D.choose r := by simp

/-- Every finite collection of actual binary paths obeys the node-count bound.
Prefix closure is unnecessary for this stronger statement. -/
theorem card_paths_le (P : Finset (List Bool)) (D R : ℕ)
    (hdepth : ∀ p ∈ P, p.length ≤ D)
    (hB : ∀ p ∈ P, (bPositions p).card ≤ R) :
    P.card ≤ (D + 1) * ∑ r ∈ range (R + 1), D.choose r := by
  have hsub : P.image pathCode ⊆ range (D + 1) ×ˢ positionSets D R := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (hdepth p hp)), ?_⟩
    apply mem_positionSets.mpr
    refine ⟨?_, hB p hp⟩
    exact (bPositions_subset p).trans (range_mono (hdepth p hp))
  calc
    P.card = (P.image pathCode).card := (card_image_of_injective P pathCode_injective).symm
    _ ≤ (range (D + 1) ×ˢ positionSets D R).card := card_le_card hsub
    _ = (D + 1) * (positionSets D R).card := by simp
    _ ≤ (D + 1) * ∑ r ∈ range (R + 1), D.choose r :=
      Nat.mul_le_mul_left _ (card_positionSets_le D R)

/-- Appendix A.3's finite-tree bound, with every internal node included. -/
theorem Tree.nodeCount_le (t : Tree) (D R : ℕ)
    (hdepth : ∀ p ∈ t.paths, p.length ≤ D)
    (hB : ∀ p ∈ t.paths, (bPositions p).card ≤ R) :
    t.nodeCount ≤ (D + 1) * ∑ r ∈ range (R + 1), D.choose r := by
  rw [← t.card_paths]
  exact card_paths_le t.paths D R hdepth hB

end SubexponentialSAT.BranchTree

namespace SubexponentialSAT.BranchTree

/-- A uniform binomial estimate valid at a real, not necessarily integral, cutoff. -/
theorem choose_le_rpow_real (D r : ℕ) {q : ℝ} (hq : 0 < q)
    (hD : q ≤ D) (hr : (r : ℝ) ≤ q) :
    (D.choose r : ℝ) ≤ (4 * (D : ℝ) / q) ^ q := by
  have hbase : 1 ≤ (D : ℝ) / q := (le_div_iff₀ hq).2 (by simpa using hD)
  have hbasenonneg : 0 ≤ (D : ℝ) / q := le_trans zero_le_one hbase
  have hsplit : (D : ℝ) ^ r / (r.factorial : ℝ) =
      ((D : ℝ) / q) ^ r * (q ^ r / (r.factorial : ℝ)) := by
    rw [div_pow]
    field_simp
  have hpow : ((D : ℝ) / q) ^ r ≤ ((D : ℝ) / q) ^ q := by
    simpa only [Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_le hbase hr)
  have hexp : Real.exp q ≤ (4 : ℝ) ^ q := by
    rw [← Real.exp_one_rpow]
    exact Real.rpow_le_rpow (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) hq.le
  calc
    (D.choose r : ℝ) ≤ (D : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r D
    _ = ((D : ℝ) / q) ^ r * (q ^ r / (r.factorial : ℝ)) := hsplit
    _ ≤ ((D : ℝ) / q) ^ r * Real.exp q :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp q hq.le r)
        (pow_nonneg hbasenonneg r)
    _ ≤ ((D : ℝ) / q) ^ q * Real.exp q :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg q)
    _ ≤ ((D : ℝ) / q) ^ q * (4 : ℝ) ^ q :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hbasenonneg _)
    _ = (4 * (D : ℝ) / q) ^ q := by
      rw [← Real.mul_rpow hbasenonneg (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring

end SubexponentialSAT.BranchTree

namespace SubexponentialSAT.BranchTree
open Finset
open scoped BigOperators

/-- The finite path bound with an arbitrary positive real cutoff. -/
theorem card_paths_le_rpow_real (P : Finset (List Bool)) (D R : ℕ) {q : ℝ}
    (hq : 0 < q) (hD : q ≤ D) (hR : (R : ℝ) ≤ q)
    (hdepth : ∀ p ∈ P, p.length ≤ D)
    (hB : ∀ p ∈ P, (bPositions p).card ≤ R) :
    (P.card : ℝ) ≤ ((D : ℝ) + 1) * ((R : ℝ) + 1) * (4 * (D : ℝ) / q) ^ q := by
  have hcount : (P.card : ℝ) ≤ ((D : ℝ) + 1) *
      ∑ r ∈ range (R + 1), (D.choose r : ℝ) := by
    exact_mod_cast card_paths_le P D R hdepth hB
  calc
    (P.card : ℝ) ≤ ((D : ℝ) + 1) *
        ∑ r ∈ range (R + 1), (D.choose r : ℝ) := hcount
    _ ≤ ((D : ℝ) + 1) * ∑ _r ∈ range (R + 1), (4 * (D : ℝ) / q) ^ q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro r hr
      apply choose_le_rpow_real D r hq hD
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans hR
    _ = ((D : ℝ) + 1) * ((R : ℝ) + 1) * (4 * (D : ℝ) / q) ^ q := by
      simp [mul_assoc]

/-- The only budget used here is the explicit logarithmic exponent inequality. -/
theorem card_paths_le_two_rpow (P : Finset (List Bool)) (D R : ℕ) {q e : ℝ}
    (hq : 0 < q) (hD : q ≤ D) (hR : (R : ℝ) ≤ q)
    (hdepth : ∀ p ∈ P, p.length ≤ D)
    (hB : ∀ p ∈ P, (bPositions p).card ≤ R)
    (hbudget : q * Real.log (4 * (D : ℝ) / q) ≤ Real.log 2 * e) :
    (P.card : ℝ) ≤ ((D : ℝ) + 1) * ((R : ℝ) + 1) * (2 : ℝ) ^ e := by
  have hDpos : 0 < (D : ℝ) := hq.trans_le hD
  have hbpos : 0 < 4 * (D : ℝ) / q := by positivity
  have hexp : (4 * (D : ℝ) / q) ^ q ≤ (2 : ℝ) ^ e := by
    rw [Real.rpow_def_of_pos hbpos, Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    simpa only [mul_comm] using hbudget
  exact (card_paths_le_rpow_real P D R hq hD hR hdepth hB).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))

end SubexponentialSAT.BranchTree

namespace SubexponentialSAT.BranchTree
open Finset

theorem bPositions_cons (b : Bool) (p : List Bool) :
    bPositions (b :: p) = (if b then {0} else ∅) ∪ (bPositions p).image Nat.succ := by
  ext i
  cases i with
  | zero => cases b <;> simp [mem_bPositions]
  | succ i => cases b <;> simp [mem_bPositions, mem_image]

theorem card_bPositions_cons (b : Bool) (p : List Bool) :
    (bPositions (b :: p)).card = (if b then 1 else 0) + (bPositions p).card := by
  rw [bPositions_cons]
  cases b <;> simp [card_image_of_injective _ Nat.succ_injective, Nat.add_comm]

theorem card_bPositions_eq_count (p : List Bool) :
    (bPositions p).card = p.count true := by
  induction p with
  | nil => simp [bPositions]
  | cons b p ih =>
    rw [card_bPositions_cons, ih]
    cases b <;> simp [Nat.add_comm]

end SubexponentialSAT.BranchTree

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Sunflower
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! The elementary sunflower bound and its literal-occurrence corollary. -/
namespace SubexponentialSAT.Sunflower

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Distinct unit sets give the separately specified bound `L₁ = 1`. -/
theorem unit_literal_occurrence_le (F : Finset (Finset α)) (x : α) :
    (F.filter (fun s => s.card = 1 ∧ x ∈ s)).card ≤ 1 := by
  have hsub : F.filter (fun s => s.card = 1 ∧ x ∈ s) ⊆ {{x}} := by
    intro s hs
    obtain ⟨_, hcard, hx⟩ := mem_filter.mp hs
    apply mem_singleton.mpr
    obtain ⟨y, rfl⟩ := card_eq_one.mp hcard
    have hxy : x = y := mem_singleton.mp hx
    rw [hxy]
  simpa using card_le_card hsub


/-- Summing the width-specific degrees bounds the total degree of one literal. -/
theorem literal_total_occurrence_le (F : Finset (Finset α)) (k : ℕ)
    (b : ℕ → ℕ) (x : α) (hWidth : ∀ s ∈ F, s.card ≤ k)
    (hBound : ∀ j, j ≤ k →
      (F.filter (fun s => s.card = j ∧ x ∈ s)).card ≤ b j) :
    (F.filter (fun s => x ∈ s)).card ≤ ∑ j ∈ range (k + 1), b j := by
  have hsub : F.filter (fun s => x ∈ s) ⊆
      (range (k + 1)).biUnion (fun j => F.filter (fun s => s.card = j ∧ x ∈ s)) := by
    intro s hs
    obtain ⟨hsF, hxs⟩ := mem_filter.mp hs
    apply mem_biUnion.mpr
    refine ⟨s.card, mem_range.mpr ?_, mem_filter.mpr ⟨hsF, rfl, hxs⟩⟩
    have := hWidth s hsF
    omega
  calc
    (F.filter (fun s => x ∈ s)).card ≤
        ((range (k + 1)).biUnion
          (fun j => F.filter (fun s => s.card = j ∧ x ∈ s))).card := card_le_card hsub
    _ ≤ ∑ j ∈ range (k + 1), (F.filter (fun s => s.card = j ∧ x ∈ s)).card :=
      card_biUnion_le
    _ ≤ ∑ j ∈ range (k + 1), b j := by
      apply sum_le_sum
      intro j hj
      exact hBound j (by have := mem_range.mp hj; omega)

/-- A variable has two signs, so a common literal-degree cap gives twice that cap
for the number of clauses containing the variable. -/
theorem variable_occurrence_le_of_literal_bound {V : Type*} [DecidableEq V]
    (F : SAT.CNF V) (B : ℕ)
    (hBound : ∀ x : SAT.Literal V, (F.filter (fun s => x ∈ s)).card ≤ B) :
    SAT.OccurrenceAtMost (2 * B) F := by
  intro v
  let pos : SAT.Literal V := ⟨v, true⟩
  let neg : SAT.Literal V := ⟨v, false⟩
  have hsub : F.filter (fun C => ∃ l ∈ C, l.variable = v) ⊆
      (F.filter (fun C => pos ∈ C)) ∪ (F.filter (fun C => neg ∈ C)) := by
    intro C hC
    obtain ⟨hCF, l, hl, hv⟩ := mem_filter.mp hC
    rcases l with ⟨w, sign⟩
    change w = v at hv
    subst w
    cases sign with
    | false => exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hCF, hl⟩))
    | true => exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hCF, hl⟩))
  calc
    SAT.occurrences v F ≤
        ((F.filter (fun C => pos ∈ C)) ∪ (F.filter (fun C => neg ∈ C))).card :=
      card_le_card hsub
    _ ≤ (F.filter (fun C => pos ∈ C)).card +
        (F.filter (fun C => neg ∈ C)).card := card_union_le _ _
    _ ≤ B + B := Nat.add_le_add (hBound pos) (hBound neg)
    _ = 2 * B := by omega

end SubexponentialSAT.Sunflower

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RemovalCharging
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_clauseNumbers _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.absorb_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.normalize_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Appendix A.2: charging removals to smaller insertions

The trace below records finite clause families before and after each replacement.
The cumulative insertion counter counts events, not distinct clauses.  Its
accounting identity therefore does not assume that reinsertion is impossible.
-/

namespace SubexponentialSAT.RemovalCharging

open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
/-- A finite relation covering its source gives an upper bound by the sum of
the sizes of its target fibers. No disjointness of fibers is required. -/
theorem card_le_mul_of_cover (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [DecidableRel r] (M : ℕ)
    (hcover : ∀ a ∈ s, ∃ b ∈ t, r a b)
    (hcap : ∀ b ∈ t, (s.filter fun a => r a b).card ≤ M) :
    s.card ≤ M * t.card := by
  have hsub : s ⊆ t.biUnion (fun b => s.filter fun a => r a b) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcover a ha
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
  calc
    s.card ≤ (t.biUnion (fun b => s.filter fun a => r a b)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ b ∈ t, (s.filter fun a => r a b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ t, M := Finset.sum_le_sum hcap
    _ = M * t.card := by simp [Nat.mul_comm]

/-- Summing per-literal bounds controls the number of live nonempty clauses. -/
theorem widthCount_le_universe_mul (F : Family α) (U : Finset α) (j M : ℕ)
    (hnonempty : ∀ C ∈ F, C.Nonempty)
    (hsupport : ∀ C ∈ F, C ⊆ U)
    (hdegree : ∀ a, widthLiteralDegree F j a ≤ M) :
    widthCount F j ≤ M * U.card := by
  apply card_le_mul_of_cover (F.filter fun C => C.card = j) U
    (fun C a => a ∈ C) M
  · intro C hC
    have hCF := (Finset.mem_filter.mp hC).1
    obtain ⟨a, ha⟩ := hnonempty C hCF
    exact ⟨a, hsupport C hCF ha, ha⟩
  · intro a _
    simpa [widthLiteralDegree, Finset.filter_filter] using hdegree a

namespace Trace

variable {T : ℕ} (tr : Trace α T)

theorem live_subset_formula (t : ℕ) (ht : t ≤ T) : tr.live t ⊆ tr.formula t := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact (Finset.mem_inter.mp hC).2
    · exact tr.inserted_live t (by omega) hC

theorem live_nonempty (t : ℕ) (ht : t ≤ T) :
    ∀ C ∈ tr.live t, C.Nonempty := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact ih (by omega) C (Finset.mem_inter.mp hC).1
    · exact tr.inserted_nonempty t (by omega) C hC

/-- Every tracked clause has a genuine earlier insertion event. -/
theorem live_has_origin {t : ℕ} {C : Finset α} (hC : C ∈ tr.live t) :
    ∃ s < t, C ∈ tr.inserted s := by
  induction t with
  | zero => simp at hC
  | succ t ih =>
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨s, hs, hCs⟩ := ih (Finset.mem_inter.mp hC).1
      exact ⟨s, by omega, hCs⟩
    · exact ⟨t, Nat.lt_succ_self _, hC⟩

/-- The absorbing subset is inserted strictly after the removed clause's
original insertion event, even though absorption and subset insertion share
the same replacement step. -/
theorem removed_has_later_subset {t : ℕ} (ht : t < T)
    {C : Finset α} (hC : C ∈ tr.removed t) :
    ∃ s < t, C ∈ tr.inserted s ∧ ∃ Q ∈ tr.inserted t, Q ⊂ C := by
  obtain ⟨hCL, hCF⟩ := Finset.mem_sdiff.mp hC
  obtain ⟨s, hs, hCs⟩ := tr.live_has_origin hCL
  exact ⟨s, hs, hCs,
    tr.removed_subset t ht C (tr.live_subset_formula t (by omega) hCL) hCF⟩

theorem removed_has_subset {t : ℕ} (ht : t < T)
    {C : Finset α} (hC : C ∈ tr.removed t) :
    ∃ Q ∈ tr.inserted t, Q ⊂ C := by
  obtain ⟨s, hs, hCs, hQ⟩ := tr.removed_has_later_subset ht hC
  exact hQ

/-- The one-step conservation law for insertion events. -/
theorem accounting_step (t j : ℕ) (ht : t < T) :
    widthCount (tr.live (t + 1)) j + widthCount (tr.removed t) j =
      widthCount (tr.live t) j + widthCount (tr.inserted t) j := by
  let A := (tr.live t).filter fun C => C.card = j
  let B := (tr.inserted t).filter fun C => C.card = j
  have hsplit : (tr.live (t + 1)).filter (fun C => C.card = j) =
      (A ∩ tr.formula (t + 1)) ∪ B := by
    ext C
    simp only [live_succ, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, A, B]
    tauto
  have hremoved : (tr.removed t).filter (fun C => C.card = j) =
      A \ tr.formula (t + 1) := by
    ext C
    simp only [removed, Finset.mem_filter, Finset.mem_sdiff, A]
    tauto
  have hd : Disjoint (A ∩ tr.formula (t + 1)) B := by
    apply Finset.disjoint_left.mpr
    intro C hCA hCB
    have hCF : C ∈ tr.formula t := tr.live_subset_formula t (by omega)
      (Finset.mem_filter.mp (Finset.mem_inter.mp hCA).1).1
    exact Finset.disjoint_left.mp (tr.fresh t ht) hCF (Finset.mem_filter.mp hCB).1
  have hp := Finset.card_sdiff_add_card_inter A (tr.formula (t + 1))
  change ((tr.live (t + 1)).filter _).card + ((tr.removed t).filter _).card =
    A.card + B.card
  rw [hsplit, hremoved, Finset.card_union_of_disjoint hd]
  omega

/-- Telescoping counts insertions by their fate: still live or removed once.
This remains valid even without a no-reinsertion theorem. -/
theorem accounting (t j : ℕ) (ht : t ≤ T) :
    tr.insertions t j = widthCount (tr.live t) j + tr.removals t j := by
  induction t with
  | zero => simp [insertions, removals, widthCount]
  | succ t ih =>
    have hi := ih (by omega)
    have hs := tr.accounting_step t j (by omega)
    simp only [insertions, removals, Finset.sum_range_succ] at hi ⊢
    omega

theorem insertions_zero : tr.insertions T 0 = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro Q hQ hcard
  have hp := (tr.inserted_nonempty t (Finset.mem_range.mp ht) Q hQ).card_pos
  omega

end Trace

section SATLiteralUniverse

variable {V : Type*} [DecidableEq V] [Fintype V] {T : ℕ}

theorem mem_literalUniverse (l : SAT.Literal V) : l ∈ literalUniverse (V := V) := by
  apply Finset.mem_image.mpr
  refine ⟨(l.variable, l.positive), Finset.mem_univ _, ?_⟩
  cases l
  rfl

theorem literalUniverse_card_le : (literalUniverse (V := V)).card ≤
    2 * Fintype.card V := by
  calc
    (literalUniverse (V := V)).card ≤ (Finset.univ : Finset (V × Bool)).card :=
      Finset.card_image_le
    _ = 2 * Fintype.card V := by simp [Nat.mul_comm]

end SATLiteralUniverse

end SubexponentialSAT.RemovalCharging

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointSparsify
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.Encoding.formulaBitLength_eq _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_clauseNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.length_cnfNumbers _root_.OAI.Algorithms.SubexponentialSAT.Encoding.readNat_encodeCNF _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.absorb_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.normalize_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A: literal-core branching with disjoint exact-count children. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch

open OAI.Algorithms.SubexponentialSAT.SAT

universe u
variable {V : Type u} [DecidableEq V]

theorem sdiff_injOn_selected (F : CNF V) (c : ℕ) (H : Clause V) :
    Set.InjOn (fun C => C \ H) (selected F c H) :=
  SunflowerBranch.sdiff_injective_on fun _ hC => (mem_selected.mp hC).2.2

theorem petals_card (F : CNF V) (c : ℕ) (H : Clause V) :
    (petals F c H).card = (selected F c H).card :=
  Finset.card_image_of_injOn (sdiff_injOn_selected F c H)

theorem clauses_petals (F : CNF V) (c : ℕ) (H : Clause V) :
    SunflowerBranch.clauses H (petals F c H) = selected F c H :=
  SunflowerBranch.clauses_petalFamily fun _ hC => (mem_selected.mp hC).2.2

theorem petals_filter_card (F : CNF V) (c : ℕ) (H S : Clause V)
    (hHS : Disjoint H S) :
    ((petals F c H).filter fun P => S ⊆ P).card =
      (selected F c (H ∪ S)).card := by
  have hfilter : (selected F c H).filter (fun C => S ⊆ C \ H) =
      selected F c (H ∪ S) := by
    ext C
    simp [selected, Finset.subset_sdiff, Finset.union_subset_iff, hHS.symm, and_assoc]
  unfold petals SunflowerBranch.petalFamily
  rw [Finset.filter_image, hfilter]
  exact Finset.card_image_of_injOn (SunflowerBranch.sdiff_injective_on fun C hC =>
    Finset.subset_union_left.trans (mem_selected.mp hC).2.2)

theorem negatedCoreUnits_eval (a : Assignment V) (H : Clause V) :
    (negatedCoreUnits H).eval a = true ↔ H.eval a = false := by
  simp only [CNF.eval_eq_true, negatedCoreUnits, Finset.forall_mem_image,
    Clause.eval_eq_true, Finset.mem_singleton, exists_eq_left, Literal.eval_negate,
    Bool.not_eq_true', ← Bool.not_eq_true, not_exists, not_and]

theorem eval_childA (a : Assignment V) (F : CNF V) (c : ℕ) (H : Clause V) :
    (childA F c H).eval a = true ↔
      H.eval a = true ∧ (F \ selected F c H).eval a = true := by
  simp only [childA, eval_absorb, CNF.eval_insert, Bool.and_eq_true]

theorem eval_childB (a : Assignment V) (F : CNF V) (c : ℕ) (H : Clause V) :
    (childB F c H).eval a = true ↔
      ((F \ selected F c H).eval a = true ∧ (petals F c H).eval a = true) ∧
        H.eval a = false := by
  rw [childB, eval_absorb, SunflowerBranch.cnf_union_true_iff,
    SunflowerBranch.cnf_union_true_iff, negatedCoreUnits_eval]

theorem eval_children_iff (a : Assignment V) (F : CNF V) (c : ℕ) (H : Clause V) :
    F.eval a = true ↔
      (childA F c H).eval a = true ∨ (childB F c H).eval a = true := by
  have hF : F.eval a = true ↔ (F \ selected F c H).eval a = true ∧
      (H.eval a = true ∨ (petals F c H).eval a = true) := by
    have hsplit : F = (F \ selected F c H) ∪ selected F c H :=
      (Finset.sdiff_union_of_subset (selected_subset F c H)).symm
    have hselected : (selected F c H).eval a = true ↔
        H.eval a = true ∨ (petals F c H).eval a = true := by
      rw [← clauses_petals F c H, SunflowerBranch.clauses_true_iff]
    conv_lhs => rw [hsplit]
    rw [SunflowerBranch.cnf_union_true_iff, hselected]
  rw [hF, eval_childA, eval_childB]
  cases H.eval a <;> simp

theorem children_disjoint (a : Assignment V) (F : CNF V) (c : ℕ) (H : Clause V) :
    ¬ ((childA F c H).eval a = true ∧ (childB F c H).eval a = true) := by
  rintro ⟨hA, hB⟩
  have ht := ((eval_childA a F c H).mp hA).1
  have hf := ((eval_childB a F c H).mp hB).2
  rw [ht] at hf
  contradiction

theorem satisfyingAssignments_partition [Fintype V] (F : CNF V) (c : ℕ)
    (H : Clause V) :
    satisfyingAssignments F = satisfyingAssignments (childA F c H) ∪
      satisfyingAssignments (childB F c H) := by
  ext a
  simp only [mem_satisfyingAssignments, Finset.mem_union]
  exact eval_children_iff a F c H

theorem satisfyingAssignments_disjoint [Fintype V] (F : CNF V) (c : ℕ)
    (H : Clause V) :
    Disjoint (satisfyingAssignments (childA F c H))
      (satisfyingAssignments (childB F c H)) := by
  apply Finset.disjoint_left.mpr
  intro a hA hB
  exact children_disjoint a F c H
    ⟨(mem_satisfyingAssignments _ _).mp hA, (mem_satisfyingAssignments _ _).mp hB⟩

theorem count_children [Fintype V] (F : CNF V) (c : ℕ) (H : Clause V) :
    count F = count (childA F c H) + count (childB F c H) := by
  unfold count
  rw [satisfyingAssignments_partition, Finset.card_union_of_disjoint
    (satisfyingAssignments_disjoint F c H)]

theorem selected_card_le_insertedB_width {F : CNF V} {c : ℕ} {H : Clause V}
    (hF : SunflowerBranch.Antichain F) (hH : H.Nonempty) :
    (selected F c H).card ≤ ((insertedB F c H).filter
      fun P => P.card = c - H.card).card := by
  rw [← petals_card]
  apply Finset.card_le_card
  intro P hP
  exact Finset.mem_filter.mpr ⟨petals_subset_insertedB hF hH hP, petal_card hP⟩

open scoped BigOperators

theorem literalMass_selected (F : CNF V) (c : ℕ) (H : Clause V) :
    SunflowerBranch.literalMass (selected F c H) = (selected F c H).card * c := by
  exact Finset.sum_const_nat fun _ hC => (mem_selected.mp hC).2.1

theorem literalMass_petals (F : CNF V) (c : ℕ) (H : Clause V) :
    SunflowerBranch.literalMass (petals F c H) =
      (selected F c H).card * (c - H.card) := by
  rw [← petals_card]
  exact Finset.sum_const_nat fun _ hP => petal_card hP

theorem literalMass_negatedCoreUnits (H : Clause V) :
    SunflowerBranch.literalMass (negatedCoreUnits H) = H.card := by
  have hinj : Set.InjOn (fun l : Literal V => ({l.negate} : Clause V)) H := by
    intro l _ m _ heq
    have hneg := Finset.singleton_injective heq
    simpa only [Literal.negate_negate] using congrArg Literal.negate hneg
  unfold SunflowerBranch.literalMass negatedCoreUnits
  rw [Finset.sum_image hinj]
  simp

theorem literalMass_childA_lt {F : CNF V} {c : ℕ} {H : Clause V}
    (hsel : (selected F c H).Nonempty) (hproper : H.card < c) :
    SunflowerBranch.literalMass (childA F c H) < SunflowerBranch.literalMass F := by
  obtain ⟨C, hC⟩ := hsel
  have hlt : H.card < SunflowerBranch.literalMass (selected F c H) :=
    (Finset.card_lt_card (core_strict_subset hC hproper)).trans_le
      (SunflowerBranch.clause_card_le_literalMass hC)
  have habsorb := SunflowerBranch.literalMass_absorb_le (insert H (F \ selected F c H))
  have hinsert := SunflowerBranch.literalMass_insert_le (F \ selected F c H) H
  have hsplit := SunflowerBranch.literalMass_sdiff (selected_subset F c H)
  change SunflowerBranch.literalMass (childA F c H) ≤ _ at habsorb
  omega

theorem literalMass_childB_lt {F : CNF V} {c : ℕ} {H : Clause V}
    (hH : H.Nonempty) (hproper : H.card < c) (hsize : 2 ≤ (selected F c H).card) :
    SunflowerBranch.literalMass (childB F c H) < SunflowerBranch.literalMass F := by
  have hmul : H.card < (selected F c H).card * H.card := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < (selected F c H).card by omega)
      (Finset.card_pos.mpr hH)
  have hlt : SunflowerBranch.literalMass (petals F c H) +
      SunflowerBranch.literalMass (negatedCoreUnits H) <
      SunflowerBranch.literalMass (selected F c H) := by
    rw [literalMass_petals, literalMass_negatedCoreUnits, literalMass_selected]
    calc
      (selected F c H).card * (c - H.card) + H.card <
          (selected F c H).card * (c - H.card) + (selected F c H).card * H.card :=
        Nat.add_lt_add_left hmul _
      _ = (selected F c H).card * c := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hproper.le]
  have habsorb := SunflowerBranch.literalMass_absorb_le
    (((F \ selected F c H) ∪ petals F c H) ∪ negatedCoreUnits H)
  have hunits := SunflowerBranch.literalMass_union_le
    ((F \ selected F c H) ∪ petals F c H) (negatedCoreUnits H)
  have hpetals := SunflowerBranch.literalMass_union_le (F \ selected F c H) (petals F c H)
  have hsplit := SunflowerBranch.literalMass_sdiff (selected_subset F c H)
  change SunflowerBranch.literalMass (childB F c H) ≤ _ at habsorb
  omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriority
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.absorb_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.normalize_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A: smallest-width, largest-core selection and marked degrees. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority

open OAI.Algorithms.SubexponentialSAT.SAT DisjointBranch
open scoped BigOperators

variable {n : ℕ}

/-- A coarse polynomial clause bound, sufficient for the search cost. -/
theorem clause_card_le (F : CNF (Fin n)) (k : ℕ)
    (hF : ∀ C ∈ F, C.card ≤ k) : F.card ≤ (k + 1) * (2 * n + 1) ^ k := by
  let enc := fun C : Clause (Fin n) => C.image Encoding.literalCode
  have hinj : Function.Injective enc := Finset.image_injective Encoding.literalCode_injective
  have hsub : F.image enc ⊆ (Finset.range (k + 1)).biUnion
      (fun j => (Finset.range (2 * n)).powersetCard j) := by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    refine Finset.mem_biUnion.mpr ⟨D.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hF D hD)), ?_⟩
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Encoding.literalCode_lt l)
    · exact Finset.card_image_of_injective _ Encoding.literalCode_injective
  calc
    F.card = (F.image enc).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.range (k + 1)).biUnion
        (fun j => (Finset.range (2 * n)).powersetCard j)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (k + 1)).card * (2 * n + 1) ^ k := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      simp only [Finset.card_powersetCard, Finset.card_range]
      calc
        (2 * n).choose j ≤ (2 * n) ^ j := Nat.choose_le_pow _ _
        _ ≤ (2 * n + 1) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 * n + 1) ^ k := Nat.pow_le_pow_right (by omega)
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = (k + 1) * (2 * n + 1) ^ k := by rw [Finset.card_range]

private theorem mem_violating_of_degree {F : CNF (Fin n)} {M c : ℕ}
    {H : Clause (Fin n)} (hM : 0 < M) (hH : 0 < H.card) (hc : H.card < c)
    (hd : M ^ (c - H.card) ≤ degree F c H) :
    (c, H) ∈ violatingCandidates F M := by
  apply (mem_violatingCandidates F M c H).mpr
  have hpos : 0 < (selected F c H).card := lt_of_lt_of_le (pow_pos hM _) hd
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨C, (mem_selected.mp hC).1, (mem_selected.mp hC).2⟩, hH, hc, hd⟩

theorem select_none_degree_lt {F : CNF (Fin n)} {M c : ℕ} {H : Clause (Fin n)}
    (hM : 0 < M) (h : select F M = none) (hH : 0 < H.card) (hc : H.card < c) :
    degree F c H < M ^ (c - H.card) := by
  by_contra hnot
  have hm := mem_violating_of_degree hM hH hc (Nat.le_of_not_gt hnot)
  have he : violatingCandidates F M = [] := List.argmin_eq_none.mp h
  simp [he] at hm


theorem degree_mono {V : Type*} [DecidableEq V] {F G : CNF V}
    (hFG : F ⊆ G) (j : ℕ) (S : Clause V) : degree F j S ≤ degree G j S := by
  apply Finset.card_le_card
  intro C hC
  exact mem_selected.mpr ⟨hFG (mem_selected.mp hC).1, (mem_selected.mp hC).2⟩

theorem degree_union_le {V : Type*} [DecidableEq V] (F G : CNF V)
    (j : ℕ) (S : Clause V) : degree (F ∪ G) j S ≤ degree F j S + degree G j S := by
  unfold degree selected
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

private theorem degree_eq_zero_of_width {V : Type*} [DecidableEq V]
    {F : CNF V} {j : ℕ} (S : Clause V) (hF : ∀ C ∈ F, C.card ≠ j) :
    degree F j S = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  exact hF C (mem_selected.mp hC).1 (mem_selected.mp hC).2.1

theorem Priority.petals_degree_lt {F : CNF (Fin n)} {M c : ℕ} {H S : Clause (Fin n)}
    (hM : 0 < M) (h : Priority F M c H)
    (hS : 0 < S.card) (hSj : S.card < c - H.card) :
    degree (petals F c H) (c - H.card) S < M ^ (c - H.card - S.card) := by
  by_cases hzero : degree (petals F c H) (c - H.card) S = 0
  · rw [hzero]
    exact pow_pos hM _
  have hpos : 0 < (selected (petals F c H) (c - H.card) S).card :=
    Nat.pos_of_ne_zero hzero
  obtain ⟨P, hP⟩ := Finset.card_pos.mp hpos
  obtain ⟨hP, _, hSP⟩ := mem_selected.mp hP
  obtain ⟨C, _, hCP⟩ := Finset.mem_image.mp hP
  have hHS : Disjoint H S := by
    apply Finset.disjoint_left.mpr
    intro l hlH hlS
    have hlP := hSP hlS
    rw [← hCP] at hlP
    exact (Finset.mem_sdiff.mp hlP).2 hlH
  have hcard : (H ∪ S).card = H.card + S.card := Finset.card_union_of_disjoint hHS
  have hHc := h.core_proper
  have hlarge := h.maximum (H ∪ S)
    (by omega) (by omega)
  have heq : selected (petals F c H) (c - H.card) S =
      (petals F c H).filter (fun P => S ⊆ P) := by
    ext P
    simp only [mem_selected, Finset.mem_filter]
    constructor
    · rintro ⟨hP, _, hSP⟩
      exact ⟨hP, hSP⟩
    · rintro ⟨hP, hSP⟩
      exact ⟨hP, petal_card hP, hSP⟩
  unfold degree at hlarge ⊢
  rw [heq, petals_filter_card F c H S hHS]
  simpa [hcard, Nat.sub_sub] using hlarge

/-- A marked `A` child may discard clauses; adding its single core preserves the bound. -/
theorem Priority.marked_degree_childA {F marked next : CNF (Fin n)} {M c j : ℕ}
    {H S : Clause (Fin n)} (hM : 2 ≤ M) (h : Priority F M c H)
    (hmarked : marked ⊆ F) (hnext : next ⊆ marked ∪ {H})
    (hS : 0 < S.card) (hSj : S.card < j)
    (hold : degree marked j S < 2 * M ^ (j - S.card)) :
    degree next j S < 2 * M ^ (j - S.card) := by
  have hcap := (degree_mono hnext j S).trans (degree_union_le marked {H} j S)
  by_cases hHj : H.card = j
  · have hsmall := h.minimum S hS hSj (by have hc := h.core_proper; omega)
    have hmarked' := degree_mono hmarked j S
    have hsingle : degree ({H} : CNF (Fin n)) j S ≤ 1 := by
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hpow : 1 < M ^ (j - S.card) :=
      Nat.one_lt_pow (Nat.sub_ne_zero_of_lt hSj) hM
    omega
  · have hzero : degree ({H} : CNF (Fin n)) j S = 0 :=
      degree_eq_zero_of_width S (by simpa using hHj)
    omega

/-- Petals and false-core units preserve the bound at every marked `B` child. -/
theorem Priority.marked_degree_childB {F marked next : CNF (Fin n)} {M c j : ℕ}
    {H S : Clause (Fin n)} (hM : 2 ≤ M) (h : Priority F M c H)
    (hmarked : marked ⊆ F)
    (hnext : next ⊆ (marked ∪ petals F c H) ∪ negatedCoreUnits H)
    (hS : 0 < S.card) (hSj : S.card < j)
    (hold : degree marked j S < 2 * M ^ (j - S.card)) :
    degree next j S < 2 * M ^ (j - S.card) := by
  have hunits : degree (negatedCoreUnits H) j S = 0 := by
    apply degree_eq_zero_of_width S
    intro C hC
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hC
    simp only [Finset.card_singleton]
    omega
  have hcap := (degree_mono hnext j S).trans
    ((degree_union_le (marked ∪ petals F c H) (negatedCoreUnits H) j S).trans
      (Nat.add_le_add_right (degree_union_le marked (petals F c H) j S) _))
  by_cases hj : j = c - H.card
  · have hHc := h.core_nonempty
    have hsmall := h.minimum S hS hSj (by omega)
    have hmarked' := degree_mono hmarked j S
    have hpetals := h.petals_degree_lt (by omega) hS (by omega)
    rw [← hj] at hpetals
    omega
  · have hzero : degree (petals F c H) j S = 0 := by
      apply degree_eq_zero_of_width S
      intro P hP heq
      have hp := petal_card hP
      omega
    omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseCharging
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.absorb_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.normalize_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A, insertion recurrence and the resulting path budgets. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCharging

open scoped BigOperators

section FiniteCharging

variable {α : Type*} [DecidableEq α]

/-- Charge each removed marked clause to an inserted strict subset. Fibers may
overlap; their width-sensitive bounds are precisely those from marked priority. -/
theorem removed_card_le (marked removed inserted : Finset (Finset α)) (j M : ℕ)
    (hremoved : removed ⊆ marked)
    (hnonempty : ∀ Q ∈ inserted, Q.Nonempty)
    (hcharge : ∀ C ∈ removed, ∃ Q ∈ inserted, Q ⊂ C)
    (hdegree : ∀ Q ∈ inserted, 0 < Q.card → Q.card < j →
      (marked.filter fun C => C.card = j ∧ Q ⊆ C).card ≤ 2 * M ^ (j - Q.card)) :
    (removed.filter fun C => C.card = j).card ≤
      2 * ∑ i ∈ Finset.range j,
        M ^ (j - i) * (inserted.filter fun Q => Q.card = i).card := by
  let s := removed.filter fun C => C.card = j
  let t := inserted.filter fun Q => Q.card < j
  have hcover : s ⊆ t.biUnion (fun Q => s.filter fun C => Q ⊆ C) := by
    intro C hC
    obtain ⟨hCR, hCj⟩ := Finset.mem_filter.mp hC
    obtain ⟨Q, hQI, hQC⟩ := hcharge C hCR
    apply Finset.mem_biUnion.mpr
    exact ⟨Q, Finset.mem_filter.mpr ⟨hQI, hCj ▸ Finset.card_lt_card hQC⟩,
      Finset.mem_filter.mpr ⟨hC, (Finset.ssubset_iff_subset_ne.mp hQC).1⟩⟩
  have hfiber : ∀ Q ∈ t, (s.filter fun C => Q ⊆ C).card ≤ 2 * M ^ (j - Q.card) := by
    intro Q hQ
    obtain ⟨hQI, hQj⟩ := Finset.mem_filter.mp hQ
    apply le_trans _ (hdegree Q hQI (hnonempty Q hQI).card_pos hQj)
    apply Finset.card_le_card
    intro C hC
    obtain ⟨hCs, hQC⟩ := Finset.mem_filter.mp hC
    obtain ⟨hCR, hCj⟩ := Finset.mem_filter.mp hCs
    exact Finset.mem_filter.mpr ⟨hremoved hCR, hCj, hQC⟩
  calc
    s.card ≤ (t.biUnion fun Q => s.filter fun C => Q ⊆ C).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ Q ∈ t, (s.filter fun C => Q ⊆ C).card := Finset.card_biUnion_le
    _ ≤ ∑ Q ∈ t, 2 * M ^ (j - Q.card) := Finset.sum_le_sum hfiber
    _ = 2 * ∑ i ∈ Finset.range j,
        M ^ (j - i) * (inserted.filter fun Q => Q.card = i).card := by
      have h := Finset.sum_fiberwise_eq_sum_filter' inserted (Finset.range j)
        Finset.card (fun i => 2 * M ^ (j - i))
      simp only [Finset.mem_range] at h
      change (∑ Q ∈ inserted.filter (fun Q => Q.card < j), 2 * M ^ (j - Q.card)) = _
      rw [← h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_assoc, mul_comm, mul_left_comm]

end FiniteCharging

/-- The recurrence in source equation `spar-insertions`, indexed from width one. -/
theorem insertion_le (M n k : ℕ) (N : ℕ → ℕ)
    (hrec : ∀ j < k - 1,
      N (j + 1) ≤ 4 * n * M ^ j +
        2 * ∑ i ∈ Finset.range j, M ^ (j - i) * N (i + 1)) :
    ∀ j < k - 1, N (j + 1) ≤ 4 * (3 * M) ^ j * n := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hsum : (∑ i ∈ Finset.range j, M ^ (j - i) * N (i + 1)) ≤
        4 * n * M ^ j * ∑ i ∈ Finset.range j, 3 ^ i := by
      calc
        _ ≤ ∑ i ∈ Finset.range j, M ^ (j - i) * (4 * (3 * M) ^ i * n) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.mul_le_mul_left _
            (ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hj))
        _ = 4 * n * M ^ j * ∑ i ∈ Finset.range j, 3 ^ i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hpow : M ^ (j - i) * M ^ i = M ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hi))]
          rw [mul_pow]
          calc
            _ = 4 * n * (M ^ (j - i) * M ^ i) * 3 ^ i := by ring
            _ = _ := by rw [hpow]
    have hgeom : (∑ i ∈ Finset.range j, 3 ^ i) * 2 + 1 = 3 ^ j :=
      geom_sum_mul_add (2 : ℕ) j
    calc
      N (j + 1) ≤ 4 * n * M ^ j +
          2 * ∑ i ∈ Finset.range j, M ^ (j - i) * N (i + 1) := hrec j hj
      _ ≤ 4 * n * M ^ j +
          2 * (4 * n * M ^ j * ∑ i ∈ Finset.range j, 3 ^ i) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsum) _
      _ = 4 * n * M ^ j * ((∑ i ∈ Finset.range j, 3 ^ i) * 2 + 1) := by ring
      _ = 4 * (3 * M) ^ j * n := by rw [hgeom, mul_pow]; ring

/-- Every edge inserts at least one clause; summing the sharp per-width bounds
therefore bounds a path's number of edges. -/
theorem depth_le (M n k T : ℕ) (N : ℕ → ℕ)
    (hsteps : T ≤ ∑ j ∈ Finset.range (k - 1), N (j + 1))
    (hN : ∀ j < k - 1, N (j + 1) ≤ 4 * (3 * M) ^ j * n) :
    T ≤ depthConstant k M * n := by
  calc
    T ≤ ∑ j ∈ Finset.range (k - 1), N (j + 1) := hsteps
    _ ≤ ∑ j ∈ Finset.range (k - 1), 4 * (3 * M) ^ j * n :=
      Finset.sum_le_sum fun j hj => hN j (Finset.mem_range.mp hj)
    _ = depthConstant k M * n := by
      simp only [depthConstant, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Count B-edges by their petal width. The integral multiplicative form
retains the exact bound without truncating division. -/
theorem right_steps_mul_le (M n k : ℕ) (hM : 0 < M) (b : ℕ → ℕ)
    (hinsert : ∀ j < k - 1, b j * M ^ (j + 1) ≤ 4 * (3 * M) ^ j * n) :
    (∑ j ∈ Finset.range (k - 1), b j) * M ≤ rightConstant k * n := by
  have hwidth : ∀ j < k - 1, b j * M ≤ 4 * 3 ^ j * n := by
    intro j hj
    apply Nat.le_of_mul_le_mul_right (c := M ^ j) _ (pow_pos hM j)
    simpa [pow_succ, mul_pow, mul_assoc, mul_comm, mul_left_comm] using hinsert j hj
  calc
    (∑ j ∈ Finset.range (k - 1), b j) * M =
        ∑ j ∈ Finset.range (k - 1), b j * M := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.range (k - 1), 4 * 3 ^ j * n :=
      Finset.sum_le_sum fun j hj => hwidth j (Finset.mem_range.mp hj)
    _ = rightConstant k * n := by
      simp only [rightConstant, ← Finset.sum_mul, ← Finset.mul_sum]

section Trace

open RemovalCharging

variable {α : Type*} [DecidableEq α] {T : ℕ}

/-- Count actual edges by their insertion events, grouped by positive width. -/
theorem trace_steps_le_insertions (tr : Trace α T) (k : ℕ)
    (hbatch : ∀ t < T, (tr.inserted t).Nonempty)
    (hwidth : ∀ t < T, ∀ C ∈ tr.inserted t, C.card < k) :
    T ≤ ∑ j ∈ Finset.range (k - 1), tr.insertions T (j + 1) := by
  have hsplit : ∀ t < T, (∑ j ∈ Finset.range (k - 1),
      widthCount (tr.inserted t) (j + 1)) = (tr.inserted t).card := by
    intro t ht
    calc
      _ = ∑ j ∈ Finset.Ico 1 k, widthCount (tr.inserted t) j := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm]
      _ = ((tr.inserted t).filter fun C => C.card ∈ Finset.Ico 1 k).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ = (tr.inserted t).card := by
        congr 1
        apply Finset.filter_eq_self.mpr
        intro C hC
        exact Finset.mem_Ico.mpr
          ⟨(tr.inserted_nonempty t ht C hC).card_pos, hwidth t ht C hC⟩
  calc
    T = ∑ _t ∈ Finset.range T, 1 := by simp
    _ ≤ ∑ t ∈ Finset.range T, (tr.inserted t).card :=
      Finset.sum_le_sum fun t ht => (hbatch t (Finset.mem_range.mp ht)).card_pos
    _ = ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range (k - 1),
        widthCount (tr.inserted t) (j + 1) :=
      Finset.sum_congr rfl fun t ht => (hsplit t (Finset.mem_range.mp ht)).symm
    _ = ∑ j ∈ Finset.range (k - 1), tr.insertions T (j + 1) := by
      rw [Finset.sum_comm]
      rfl

/-- Nonempty strict-subset replacements never remove an inserted unit clause. -/
theorem trace_units_le (tr : Trace α T) (U : Finset α)
    (hsupport : ∀ C ∈ tr.live T, C ⊆ U) : tr.insertions T 1 ≤ U.card := by
  have hremoved : tr.removals T 1 = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro C hC
    obtain ⟨hCR, hC1⟩ := Finset.mem_filter.mp hC
    obtain ⟨Q, hQI, hQC⟩ := tr.removed_has_subset (Finset.mem_range.mp ht) hCR
    have hpos := (tr.inserted_nonempty t (Finset.mem_range.mp ht) Q hQI).card_pos
    have hlt := Finset.card_lt_card hQC
    omega
  rw [tr.accounting T 1 le_rfl, hremoved, Nat.add_zero]
  have hdeg : ∀ a, widthLiteralDegree (tr.live T) 1 a ≤ 1 := by
    intro a
    calc
      _ ≤ ({({a} : Finset α)} : Finset (Finset α)).card := by
        apply Finset.card_le_card
        intro C hC
        obtain ⟨_, hC1, ha⟩ := Finset.mem_filter.mp hC
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hC1
        have hab : a = b := Finset.mem_singleton.mp ha
        simp [hab]
      _ = 1 := Finset.card_singleton _
  simpa using widthCount_le_universe_mul (tr.live T) U 1 1
    (tr.live_nonempty T le_rfl) hsupport hdeg

/-- Equation `spar-insertions` for the actual insertion and removal events of
a finite path; the marked-degree hypothesis is supplied by priority. -/
theorem trace_insertion_recurrence (tr : Trace α T) (M n k : ℕ) (U : Finset α)
    (hU : U.card ≤ 2 * n)
    (hsupport : ∀ C ∈ tr.live T, C ⊆ U)
    (hdegree : ∀ t ≤ T, ∀ j < k, ∀ S : Finset α, 0 < S.card → S.card < j →
      ((tr.live t).filter fun C => C.card = j ∧ S ⊆ C).card ≤
        2 * M ^ (j - S.card)) :
    ∀ q < k - 1, tr.insertions T (q + 1) ≤ 4 * n * M ^ q +
      2 * ∑ i ∈ Finset.range q, M ^ (q - i) * tr.insertions T (i + 1) := by
  intro q hq
  cases q with
  | zero =>
    have hu := (trace_units_le tr U hsupport).trans hU
    simpa using hu.trans (show 2 * n ≤ 4 * n by omega)
  | succ q =>
    have hj : q + 1 + 1 < k := by omega
    have hfinal : widthCount (tr.live T) (q + 1 + 1) ≤
        4 * n * M ^ (q + 1) := by
      have hdeg : ∀ a, widthLiteralDegree (tr.live T) (q + 1 + 1) a ≤
          2 * M ^ (q + 1) := by
        intro a
        simpa [widthLiteralDegree] using
          hdegree T le_rfl (q + 1 + 1) hj {a} (by simp) (by simp)
      calc
        _ ≤ (2 * M ^ (q + 1)) * U.card :=
          widthCount_le_universe_mul (tr.live T) U _ _
            (tr.live_nonempty T le_rfl) hsupport hdeg
        _ ≤ (2 * M ^ (q + 1)) * (2 * n) := Nat.mul_le_mul_left _ hU
        _ = 4 * n * M ^ (q + 1) := by ring
    have hrem : tr.removals T (q + 1 + 1) ≤
        2 * ∑ i ∈ Finset.range (q + 1 + 1),
          M ^ (q + 1 + 1 - i) * tr.insertions T i := by
      calc
        _ ≤ ∑ t ∈ Finset.range T,
            2 * ∑ i ∈ Finset.range (q + 1 + 1),
              M ^ (q + 1 + 1 - i) * widthCount (tr.inserted t) i := by
          apply Finset.sum_le_sum
          intro t ht
          apply removed_card_le (tr.live t) (tr.removed t) (tr.inserted t)
          · exact Finset.sdiff_subset
          · exact tr.inserted_nonempty t (Finset.mem_range.mp ht)
          · intro C hC
            exact tr.removed_has_subset (Finset.mem_range.mp ht) hC
          · intro S _ hS hSj
            exact hdegree t (Nat.le_of_lt (Finset.mem_range.mp ht)) _ hj S hS hSj
        _ = 2 * ∑ i ∈ Finset.range (q + 1 + 1),
            M ^ (q + 1 + 1 - i) * tr.insertions T i := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Trace.insertions, Finset.mul_sum]
    rw [Finset.sum_range_succ'] at hrem
    simp only [tr.insertions_zero, Nat.mul_zero, Nat.add_zero,
      Nat.add_sub_add_right] at hrem
    rw [tr.accounting T (q + 1 + 1) le_rfl]
    exact Nat.add_le_add hfinal hrem

/-- The sharp source bound, now applied to an actual finite replacement trace. -/
theorem trace_insertions_le (tr : Trace α T) (M n k : ℕ) (U : Finset α)
    (hU : U.card ≤ 2 * n)
    (hsupport : ∀ C ∈ tr.live T, C ⊆ U)
    (hdegree : ∀ t ≤ T, ∀ j < k, ∀ S : Finset α, 0 < S.card → S.card < j →
      ((tr.live t).filter fun C => C.card = j ∧ S ⊆ C).card ≤
        2 * M ^ (j - S.card)) :
    ∀ j < k - 1, tr.insertions T (j + 1) ≤ 4 * (3 * M) ^ j * n :=
  insertion_le M n k (tr.insertions T)
    (trace_insertion_recurrence tr M n k U hU hsupport hdegree)

/-- The source depth bound counts every edge of the same concrete path. -/
theorem trace_depth_le (tr : Trace α T) (M n k : ℕ) (U : Finset α)
    (hU : U.card ≤ 2 * n)
    (hsupport : ∀ C ∈ tr.live T, C ⊆ U)
    (hbatch : ∀ t < T, (tr.inserted t).Nonempty)
    (hwidth : ∀ t < T, ∀ C ∈ tr.inserted t, C.card < k)
    (hdegree : ∀ t ≤ T, ∀ j < k, ∀ S : Finset α, 0 < S.card → S.card < j →
      ((tr.live t).filter fun C => C.card = j ∧ S ⊆ C).card ≤
        2 * M ^ (j - S.card)) :
    T ≤ depthConstant k M * n :=
  depth_le M n k T (tr.insertions T) (trace_steps_le_insertions tr k hbatch hwidth)
    (trace_insertions_le tr M n k U hU hsupport hdegree)

/-- A B-edge of petal width `w` consumes at least `M^w` actual insertion events. -/
theorem trace_right_steps_mul_le (tr : Trace α T) (M n k : ℕ) (hM : 0 < M)
    (U : Finset α) (hU : U.card ≤ 2 * n)
    (hsupport : ∀ C ∈ tr.live T, C ⊆ U)
    (hdegree : ∀ t ≤ T, ∀ j < k, ∀ S : Finset α, 0 < S.card → S.card < j →
      ((tr.live t).filter fun C => C.card = j ∧ S ⊆ C).card ≤
        2 * M ^ (j - S.card))
    (b : ℕ → Bool) (w : ℕ → ℕ)
    (hwidth : ∀ t < T, b t = true → 0 < w t ∧ w t < k)
    (hbatch : ∀ t < T, b t = true → M ^ w t ≤ widthCount (tr.inserted t) (w t)) :
    ((Finset.range T).filter fun t => b t = true).card * M ≤ rightConstant k * n := by
  let R := (Finset.range T).filter fun t => b t = true
  let counts := fun j => (R.filter fun t => w t = j + 1).card
  have hsplit : R.card = ∑ j ∈ Finset.range (k - 1), counts j := by
    symm
    calc
      _ = ∑ j ∈ Finset.Ico 1 k, (R.filter fun t => w t = j).card := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp [counts, Nat.add_comm]
      _ = (R.filter fun t => w t ∈ Finset.Ico 1 k).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ = R.card := by
        congr 1
        apply Finset.filter_eq_self.mpr
        intro t ht
        obtain ⟨ht, hb⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_Ico.mpr (hwidth t (Finset.mem_range.mp ht) hb)
  change R.card * M ≤ rightConstant k * n
  rw [hsplit]
  apply right_steps_mul_le M n k hM counts
  intro j hj
  apply le_trans _ (trace_insertions_le tr M n k U hU hsupport hdegree j hj)
  calc
    counts j * M ^ (j + 1) = ∑ t ∈ R.filter (fun t => w t = j + 1),
        M ^ (j + 1) := by simp [counts]
    _ ≤ ∑ t ∈ R.filter (fun t => w t = j + 1),
        widthCount (tr.inserted t) (j + 1) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨htR, hw⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht, hb⟩ := Finset.mem_filter.mp htR
      simpa only [hw] using hbatch t (Finset.mem_range.mp ht) hb
    _ ≤ ∑ t ∈ Finset.range T, widthCount (tr.inserted t) (j + 1) :=
      Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))

end Trace

section SelectedTrace

open RemovalCharging DisjointBranch

variable {n T : ℕ}

/-- Priority bounds marked subset degrees at every prefix of a selected path. -/
theorem trace_marked_degree (tr : Trace (SAT.Literal (Fin n)) T) (M : ℕ)
    (hM : 2 ≤ M)
    (hstep : ∀ t < T, ∃ c H,
      SparsePriority.Priority (tr.formula t) M c H ∧
        (tr.inserted t = {H} ∨ tr.inserted t = insertedB (tr.formula t) c H)) :
    ∀ t ≤ T, ∀ (j : ℕ) (S : SAT.Clause (Fin n)), 0 < S.card → S.card < j →
      SparsePriority.degree (tr.live t) j S < 2 * M ^ (j - S.card) := by
  intro t ht
  induction t with
  | zero =>
    intro j S _ _
    change (selected ∅ j S).card < 2 * M ^ (j - S.card)
    simp only [selected, Finset.filter_empty, Finset.card_empty]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  | succ t ih =>
    intro j S hS hSj
    have htT : t < T := by omega
    obtain ⟨c, H, hsel, hA | hB⟩ := hstep t htT
    · apply SparsePriority.Priority.marked_degree_childA hM hsel
        (tr.live_subset_formula t (by omega))
      · intro C hC
        rcases Finset.mem_union.mp hC with hC | hC
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hC).1)
        · exact Finset.mem_union.mpr (Or.inr (hA ▸ hC))
      · exact hS
      · exact hSj
      · exact ih (by omega) j S hS hSj
    · apply SparsePriority.Priority.marked_degree_childB hM hsel
        (tr.live_subset_formula t (by omega))
      · intro C hC
        rcases Finset.mem_union.mp hC with hC | hC
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hC).1)))
        · rw [hB] at hC
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hC).1 with hP | hU
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hP)))
          · exact Finset.mem_union.mpr (Or.inr hU)
      · exact hS
      · exact hSj
      · exact ih (by omega) j S hS hSj

/-- Every actual selected path has the draft's linear depth bound. -/
theorem selected_path_depth_le (F : ℕ → SAT.CNF (Fin n)) (c : ℕ → ℕ)
    (H : ℕ → SAT.Clause (Fin n)) (b : ℕ → Bool) (M k : ℕ) (hM : 2 ≤ M)
    (hselect : ∀ t < T, SparsePriority.Priority (F t) M (c t) (H t))
    (hnext : ∀ t < T, F (t + 1) =
      if b t then childB (F t) (c t) (H t) else childA (F t) (c t) (H t))
    (hanti : SunflowerBranch.Antichain (F 0))
    (hnt : ∀ C ∈ F 0, ¬ C.IsTautology) (hwidth : SAT.WidthAtMost k (F 0)) :
    T ≤ depthConstant k M * n := by
  let tr := selectedTrace F c H b M k hselect hnext hanti hnt hwidth
  have hstep : ∀ t < T, ∃ c H,
      SparsePriority.Priority (tr.formula t) M c H ∧
        (tr.inserted t = {H} ∨ tr.inserted t = insertedB (tr.formula t) c H) := by
    intro t ht
    refine ⟨c t, H t, hselect t ht, ?_⟩
    cases hb : b t <;> simp [tr, selectedTrace, hb]
  apply trace_depth_le tr M n k (literalUniverse (V := Fin n))
  · simpa using (literalUniverse_card_le (V := Fin n))
  · intro C _ a _
    exact mem_literalUniverse a
  · intro t ht
    have hs := (hselect t ht).spec
    have hinv := path_invariants F c H b M k hselect hnext hanti hnt hwidth t (by omega)
    change (if b t then insertedB (F t) (c t) (H t) else {H t}).Nonempty
    cases hb : b t
    · simp
    · simp only [↓reduceIte]
      obtain ⟨C, hCF, hCc, hHC⟩ := hs.1
      refine ⟨C \ H t, petals_subset_insertedB hinv.1 (Finset.card_pos.mp hs.2.1) ?_⟩
      exact Finset.mem_image.mpr ⟨C, mem_selected.mpr ⟨hCF, hCc, hHC⟩, rfl⟩
  · intro t ht Q hQ
    have hs := (hselect t ht).spec
    have hinv := path_invariants F c H b M k hselect hnext hanti hnt hwidth t (by omega)
    obtain ⟨C, hCF, hCc, _⟩ := hs.1
    have hck : c t ≤ k := hCc ▸ hinv.2.2 C hCF
    change Q ∈ (if b t then insertedB (F t) (c t) (H t) else {H t}) at hQ
    cases hb : b t <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hQ
    · rw [Finset.mem_singleton.mp hQ]
      exact hs.2.2.1.trans_le hck
    · exact (insertedB_width_lt (Finset.card_pos.mp hs.2.1) hs.2.2.1 hQ).trans_le hck
  · intro t ht j _ S hS hSj
    simpa [SparsePriority.degree, selected] using
      (trace_marked_degree tr M hM hstep t ht j S hS hSj).le

/-- The B-choice bound for the same actual selected path. -/
theorem selected_path_right_steps_mul_le (F : ℕ → SAT.CNF (Fin n)) (c : ℕ → ℕ)
    (H : ℕ → SAT.Clause (Fin n)) (b : ℕ → Bool) (M k : ℕ) (hM : 2 ≤ M)
    (hselect : ∀ t < T, SparsePriority.Priority (F t) M (c t) (H t))
    (hnext : ∀ t < T, F (t + 1) =
      if b t then childB (F t) (c t) (H t) else childA (F t) (c t) (H t))
    (hanti : SunflowerBranch.Antichain (F 0))
    (hnt : ∀ C ∈ F 0, ¬ C.IsTautology) (hwidth : SAT.WidthAtMost k (F 0)) :
    ((Finset.range T).filter fun t => b t = true).card * M ≤ rightConstant k * n := by
  let tr := selectedTrace F c H b M k hselect hnext hanti hnt hwidth
  have hstep : ∀ t < T, ∃ c H,
      SparsePriority.Priority (tr.formula t) M c H ∧
        (tr.inserted t = {H} ∨ tr.inserted t = insertedB (tr.formula t) c H) := by
    intro t ht
    refine ⟨c t, H t, hselect t ht, ?_⟩
    cases hb : b t <;> simp [tr, selectedTrace, hb]
  refine trace_right_steps_mul_le tr M n k (by omega) (literalUniverse (V := Fin n))
      ?_ ?_ ?_ b (fun t => c t - (H t).card) ?_ ?_
  · simpa using (literalUniverse_card_le (V := Fin n))
  · intro C _ a _
    exact mem_literalUniverse a
  · intro t ht j _ S hS hSj
    simpa [SparsePriority.degree, selected] using
      (trace_marked_degree tr M hM hstep t ht j S hS hSj).le
  · intro t ht _
    have hs := (hselect t ht).spec
    have hinv := path_invariants F c H b M k hselect hnext hanti hnt hwidth t (by omega)
    obtain ⟨C, hCF, hCc, _⟩ := hs.1
    have hck : c t ≤ k := hCc ▸ hinv.2.2 C hCF
    exact ⟨Nat.sub_pos_of_lt hs.2.2.1,
      (Nat.sub_lt (hs.2.1.trans hs.2.2.1) hs.2.1).trans_le hck⟩
  · intro t ht hb
    have hs := (hselect t ht).spec
    have hinv := path_invariants F c H b M k hselect hnext hanti hnt hwidth t (by omega)
    have h := hs.2.2.2.trans
      (selected_card_le_insertedB_width hinv.1 (Finset.card_pos.mp hs.2.1))
    simpa only [tr, selectedTrace, hb, ↓reduceIte, widthCount] using h

theorem SelectedPath.trace_data {M : ℕ} {F G : SAT.CNF (Fin n)} {p : List Bool}
    (hp : SelectedPath M F p G) :
    ∃ (formulas : ℕ → SAT.CNF (Fin n)) (widths : ℕ → ℕ)
      (cores : ℕ → SAT.Clause (Fin n)), formulas 0 = F ∧
      (∀ t < p.length, SparsePriority.Priority (formulas t) M (widths t) (cores t)) ∧
      (∀ t < p.length, formulas (t + 1) = if p.getD t false then
        childB (formulas t) (widths t) (cores t) else
        childA (formulas t) (widths t) (cores t)) := by
  induction hp with
  | nil F =>
    exact ⟨fun _ => F, fun _ => 0, fun _ => ∅, rfl, by simp, by simp⟩
  | @step F G p c H b hs hp ih =>
    obtain ⟨f, w, s, hf, hselect, hnext⟩ := ih
    refine ⟨(fun | 0 => F | t + 1 => f t), (fun | 0 => c | t + 1 => w t),
      (fun | 0 => H | t + 1 => s t), rfl, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => exact hs
      | succ t => exact hselect t (by simpa using ht)
    · intro t ht
      cases t with
      | zero => simpa using hf
      | succ t => simpa using hnext t (by simpa using ht)

theorem SelectedPath.length_le {M k : ℕ} {F G : SAT.CNF (Fin n)} {p : List Bool}
    (hp : SelectedPath M F p G) (hM : 2 ≤ M)
    (hanti : SunflowerBranch.Antichain F)
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) (hwidth : SAT.WidthAtMost k F) :
    p.length ≤ depthConstant k M * n := by
  obtain ⟨f, w, s, hf, hs, hn⟩ := hp.trace_data
  apply selected_path_depth_le f w s (fun t => p.getD t false) M k hM hs hn
  · simpa only [hf] using hanti
  · simpa only [hf] using hnt
  · simpa only [hf] using hwidth

theorem SelectedPath.count_true_mul_le {M k : ℕ} {F G : SAT.CNF (Fin n)} {p : List Bool}
    (hp : SelectedPath M F p G) (hM : 2 ≤ M)
    (hanti : SunflowerBranch.Antichain F)
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) (hwidth : SAT.WidthAtMost k F) :
    p.count true * M ≤ rightConstant k * n := by
  have hpositions : ((Finset.range p.length).filter fun t => p.getD t false = true) =
      BranchTree.bPositions p := by
    ext t
    simp [BranchTree.bPositions, Option.getD_eq_iff]
  obtain ⟨f, w, s, hf, hs, hn⟩ := hp.trace_data
  rw [← BranchTree.card_bPositions_eq_count, ← hpositions]
  apply selected_path_right_steps_mul_le f w s (fun t => p.getD t false) M k hM hs hn
  · simpa only [hf] using hanti
  · simpa only [hf] using hnt
  · simpa only [hf] using hwidth

end SelectedTrace

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCharging
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.absorb_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.normalize_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.forestNodes_cons _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp numerical budgets for disjoint counting sparsification

The frozen counting manuscript, Appendix A, lines 1991–2054. These numerical lemmas do not assert the
existence of a sparsification tree or a primitive implementation.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget

open Finset
open scoped BigOperators

theorem sum_pow_le_twice_last (M : ℕ) (hM : 2 ≤ M) (j : ℕ) :
    ∑ i ∈ range (j + 1), M ^ i ≤ 2 * M ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have hp : 2 * M ^ j ≤ M ^ (j + 1) := by
      rw [pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (M ^ j) hM
    omega

theorem occurrenceCap_le (k M : ℕ) (hk : 0 < k) (hM : 2 ≤ M) :
    occurrenceCap k M ≤ 4 * M ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h := sum_pow_le_twice_last M hM j
  dsimp [occurrenceCap]
  calc
    2 * ∑ i ∈ range (j + 1), M ^ i ≤ 2 * (2 * M ^ j) := Nat.mul_le_mul_left 2 h
    _ = 4 * M ^ (j + 1 - 1) := by simp <;> ring

open SparseCharging

theorem chooseExponent_spec (k a b : ℕ) (ha : 0 < a) :
    parameterTest k a b (chooseExponent k a b ha) = true :=
  Nat.find_spec (exists_parameter k a b ha)

theorem chooseExponent_le (k a b e : ℕ) (ha : 0 < a)
    (he : parameterTest k a b e = true) : chooseExponent k a b ha ≤ e :=
  Nat.find_min' (exists_parameter k a b ha) he

theorem chooseM_spec (k a b : ℕ) (ha : 0 < a) :
    2 ≤ chooseM k a b ha ∧ rightConstant k ≤ chooseM k a b ha ∧
      rightConstant k * Nat.clog 2 (4 * depthConstant k (chooseM k a b ha) *
        chooseM k a b ha) * b ≤ a * chooseM k a b ha := by
  simpa only [parameterTest, chooseM, decide_eq_true_eq] using chooseExponent_spec k a b ha

/-- The first successful candidate inherits the sharp witness bound. Constants
are chosen before the rational budget numerator and denominator. -/
theorem choose_bounds (k : ℕ) :
    ∃ K T : ℕ, ∀ a b (ha : 0 < a),
      chooseM k a b ha ≤ K * inverseIndex a b * (Nat.log 2 (inverseIndex a b) + 1) ∧
      chooseExponent k a b ha ≤ T + 2 * (Nat.log 2 (inverseIndex a b) + 1) := by
  let A := 4 * (k - 1) * 3 ^ (k - 2)
  let q := k - 2
  let T := 2 * (rightConstant k * (A + 2 + 4 * (q + 1) + 1) + 1)
  refine ⟨4 * 2 ^ T, T, ?_⟩
  intro a b ha
  let s := inverseIndex a b
  obtain ⟨T', e, _, hγ, hM, hbudget, hsize, hindex, hT⟩ :=
    dyadic_witness (depthConstant k) A q (rightConstant k) s
      (by exact Nat.zero_lt_succ _) (fun M hM => depthConstant_le k M hM)
  have he : parameterTest k a b e = true := by
    simp only [parameterTest, decide_eq_true_eq]
    refine ⟨hM, hγ, ?_⟩
    calc
      rightConstant k * Nat.clog 2 (4 * depthConstant k (2 ^ e) * 2 ^ e) * b ≤
          rightConstant k * Nat.clog 2 (4 * depthConstant k (2 ^ e) * 2 ^ e) * (a * s) :=
        Nat.mul_le_mul_left _ (inverseIndex_mul a b ha)
      _ = a * (rightConstant k * Nat.clog 2 (4 * depthConstant k (2 ^ e) * 2 ^ e) * s) := by ring
      _ ≤ a * 2 ^ e := Nat.mul_le_mul_left a hbudget
  have hmin := chooseExponent_le k a b e ha he
  have hT' : T' = T := hT
  subst T'
  exact ⟨(Nat.pow_le_pow_right (by decide) hmin).trans hsize, hmin.trans hindex⟩

/-- The ceiling-log test implies the real exponent budget without a numerical
logarithm oracle. -/
theorem chooseM_log_budget (k a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (rightConstant k : ℝ) / chooseM k a b ha *
        Real.logb 2 (4 * (depthConstant k (chooseM k a b ha) : ℝ) * chooseM k a b ha) ≤
      (a : ℝ) / b := by
  let M := chooseM k a b ha
  obtain ⟨hM, _, htest⟩ := chooseM_spec k a b ha
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by dsimp [M]; omega)
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hceil : Real.logb 2 (4 * (depthConstant k M : ℝ) * M) ≤
      (Nat.clog 2 (4 * depthConstant k M * M) : ℝ) := by
    have h := Nat.le_ceil (Real.logb (2 : ℕ) (4 * depthConstant k M * M : ℕ))
    rw [Real.natCeil_logb_natCast 2 (4 * depthConstant k M * M)] at h
    simpa using h
  have ht : (rightConstant k : ℝ) * Nat.clog 2 (4 * depthConstant k M * M) * b ≤
      (a : ℝ) * M := by exact_mod_cast htest
  have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ rightConstant k)
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hMr hbr).mpr
  calc
    (rightConstant k : ℝ) * Real.logb 2 (4 * (depthConstant k M : ℝ) * M) * b ≤
        (rightConstant k : ℝ) * Nat.clog 2 (4 * depthConstant k M * M) * b :=
      mul_le_mul_of_nonneg_right hmul (by positivity)
    _ ≤ (a : ℝ) * M := ht

theorem chooseForSigma_reciprocal (k s : ℕ) (hs : 0 < s)
    (hσ : (0 : ℚ) < 1 / s) :
    chooseForSigma k (1 / s) hσ = chooseM k 1 s (by decide) := by
  have hn : ((1 : ℚ) / s).num = 1 := by
    simpa only [Int.cast_one, Int.cast_natCast] using
      Rat.num_div_eq_of_coprime (a := 1) (b := (s : ℤ))
      (by exact_mod_cast hs) (by simp)
  have hd : ((1 : ℚ) / s).den = s := by
    have hd' : (((1 : ℚ) / s).den : ℤ) = (s : ℤ) := by
      simpa only [Int.cast_one, Int.cast_natCast] using Rat.den_div_eq_of_coprime
        (a := 1) (b := (s : ℤ)) (by exact_mod_cast hs) (by simp)
    exact_mod_cast hd'
  simp only [chooseForSigma, hn, hd, Int.natAbs_one]

theorem chooseForSigma_log_budget (k : ℕ) (σ : ℚ) (hσ : 0 < σ) :
    (rightConstant k : ℝ) / chooseForSigma k σ hσ *
        Real.logb 2 (4 * (depthConstant k (chooseForSigma k σ hσ) : ℝ) *
          chooseForSigma k σ hσ) ≤ (σ : ℝ) := by
  simpa only [chooseForSigma, (rational_data σ hσ).2] using
    chooseM_log_budget k σ.num.natAbs σ.den (rational_data σ hσ).1 σ.pos

/-- The source's explicit node bound for a tree with the charged path budgets.
It applies to an actual finite tree and includes every internal node. -/
theorem nodeCount_le (t : BranchTree.Tree) (C γ n M : ℕ) (σ : ℝ)
    (hC : 1 ≤ C) (hγ : 1 ≤ γ) (hγM : γ ≤ M)
    (hbudget : (γ : ℝ) / M * Real.logb 2 (4 * (C : ℝ) * M) ≤ σ)
    (hdepth : ∀ p ∈ t.paths, p.length ≤ C * n)
    (hB : ∀ p ∈ t.paths, p.count true ≤ γ * n / M) :
    (t.nodeCount : ℝ) ≤ ((C * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (σ * n) := by
  have hpositions : ∀ p ∈ t.paths, (BranchTree.bPositions p).card ≤ γ * n / M := by
    intro p hp
    rw [BranchTree.card_bPositions_eq_count]
    exact hB p hp
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hγpos : (0 : ℝ) < γ := by exact_mod_cast (show 0 < γ by omega)
  have hγone : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hdim : (γ : ℝ) / M ≤ C := by
    have hquot : (γ : ℝ) / M ≤ 1 := (div_le_one hM).mpr (by exact_mod_cast hγM)
    exact hquot.trans (by exact_mod_cast hC)
  by_cases hn : n = 0
  · subst n
    have ht := t.nodeCount_le (C * 0) (γ * 0 / M) hdepth hpositions
    have ht' : t.nodeCount ≤ 1 := by simpa using ht
    simpa using (Nat.cast_le (α := ℝ)).mpr ht'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  let q : ℝ := (γ : ℝ) * n / M
  have hq : 0 < q := by dsimp [q] <;> positivity
  have hD : q ≤ (C * n : ℕ) := by
    have h := mul_le_mul_of_nonneg_right hdim hnpos.le
    simpa [q, Nat.cast_mul, div_mul_eq_mul_div] using h
  have hR : ((γ * n / M : ℕ) : ℝ) ≤ q := by
    simpa [q, Nat.cast_mul] using (Nat.cast_div_le (m := γ * n) (n := M) (α := ℝ))
  have hbase : 4 * ((C * n : ℕ) : ℝ) / q = 4 * (C : ℝ) * M / γ := by
    dsimp [q]
    push_cast
    field_simp
  have hlog : Real.logb 2 (4 * (C : ℝ) * M / γ) ≤ Real.logb 2 (4 * (C : ℝ) * M) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact div_le_self (by positivity) hγone
  have hb : (γ : ℝ) / M * Real.log (4 * (C : ℝ) * M / γ) ≤ Real.log 2 * σ := by
    have hh := (mul_le_mul_of_nonneg_left hlog
      (by positivity : (0 : ℝ) ≤ (γ : ℝ) / M)).trans hbudget
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hh
    simpa [mul_comm] using hh
  have hbudget' : q * Real.log (4 * ((C * n : ℕ) : ℝ) / q) ≤ Real.log 2 * (σ * n) := by
    rw [hbase]
    have hh := mul_le_mul_of_nonneg_right hb hnpos.le
    convert hh using 1 <;> first | (with_reducible_and_instances rfl) | ((try dsimp [q]) <;> ring)
  have ht := BranchTree.card_paths_le_two_rpow t.paths (C * n) (γ * n / M)
    hq hD hR hdepth hpositions hbudget'
  rw [t.card_paths] at ht
  have hquot : γ * n / M ≤ C * n := by
    calc
      γ * n / M ≤ n := Nat.div_le_of_le_mul (by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right n hγM)
      _ ≤ C * n := by nlinarith
  have hquotr : ((γ * n / M : ℕ) : ℝ) + 1 ≤ (C * n : ℕ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hquot 1
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _))
  simpa only [Nat.cast_add, Nat.cast_one, pow_two] using
    mul_le_mul_of_nonneg_left hquotr (by positivity : (0 : ℝ) ≤ (C * n : ℕ) + 1)

theorem four_le_depthConstant (k M : ℕ) (hk : 2 ≤ k) : 4 ≤ depthConstant k M := by
  have hsum : 1 ≤ ∑ j ∈ range (k - 1), (3 * M) ^ j := by
    simpa using (Finset.single_le_sum (f := fun j => (3 * M) ^ j)
      (fun _ _ => Nat.zero_le _) (show 0 ∈ range (k - 1) from mem_range.mpr (by omega)))
  exact Nat.mul_le_mul_left 4 hsum

theorem four_le_rightConstant (k : ℕ) (hk : 2 ≤ k) : 4 ≤ rightConstant k := by
  simpa [depthConstant, rightConstant] using four_le_depthConstant k 1 hk

theorem selected_nodeCount_le (t : BranchTree.Tree) (k n : ℕ) (σ : ℚ)
    (hk : 2 ≤ k) (hσ : 0 < σ)
    (hdepth : ∀ p ∈ t.paths, p.length ≤ depthConstant k (chooseForSigma k σ hσ) * n)
    (hB : ∀ p ∈ t.paths, p.count true ≤ rightConstant k * n / chooseForSigma k σ hσ) :
    (t.nodeCount : ℝ) ≤
      ((depthConstant k (chooseForSigma k σ hσ) * n + 1 : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ ((σ : ℝ) * n) := by
  have hspec := chooseM_spec k σ.num.natAbs σ.den (rational_data σ hσ).1
  exact nodeCount_le t (depthConstant k (chooseForSigma k σ hσ)) (rightConstant k)
    n (chooseForSigma k σ hσ) σ
    (by have := four_le_depthConstant k (chooseForSigma k σ hσ) hk; omega)
    (by have := four_le_rightConstant k hk; omega) hspec.2.1
    (chooseForSigma_log_budget k σ hσ) hdepth hB

/-- Terminality of the actual priority selector gives the sharp occurrence cap.
Unused variables contribute zero occurrences and are retained in the ambient type. -/
theorem leaf_occurrences_le {n : ℕ} (F : SAT.CNF (Fin n)) (k M : ℕ)
    (hM : 2 ≤ M) (hWidth : ∀ C ∈ F, C.card ≤ k)
    (hTerminal : SparsePriority.select F M = none) :
    ∀ v, SAT.occurrences v F ≤ occurrenceCap k M := by
  apply Sunflower.variable_occurrence_le_of_literal_bound F
    (∑ j ∈ range k, M ^ j)
  intro x
  calc
    (F.filter (fun C => x ∈ C)).card ≤
        ∑ j ∈ range (k + 1), if j = 0 then 0 else M ^ (j - 1) := by
      apply Sunflower.literal_total_occurrence_le F k _ x hWidth
      intro j _
      rcases j with _ | j
      · have hempty : F.filter (fun C => C.card = 0 ∧ x ∈ C) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro C hC
          obtain ⟨_, hc, hx⟩ := Finset.mem_filter.mp hC
          rw [Finset.card_eq_zero.mp hc] at hx
          simp at hx
        rw [hempty]
        simp
      · cases j with
        | zero => simpa using Sunflower.unit_literal_occurrence_le F x
        | succ j =>
          have hd := SparsePriority.select_none_degree_lt (F := F) (M := M)
            (c := j + 1 + 1) (H := {x}) (by omega) hTerminal (by simp) (by simp)
          simpa [SparsePriority.degree, DisjointBranch.selected] using hd.le
    _ = ∑ j ∈ range k, M ^ j := by rw [Finset.sum_range_succ']; simp

theorem leaf_occurrences_le_power {n : ℕ} (F : SAT.CNF (Fin n)) (k M : ℕ)
    (hk : 0 < k) (hM : 2 ≤ M) (hWidth : ∀ C ∈ F, C.card ≤ k)
    (hTerminal : SparsePriority.select F M = none) :
    ∀ v, SAT.occurrences v F ≤ 4 * M ^ (k - 1) := by
  intro v
  exact (leaf_occurrences_le F k M hM hWidth hTerminal v).trans (occurrenceCap_le k M hk hM)

theorem inverseIndex_le_denominator (a b : ℕ) (hb : 0 < b) : inverseIndex a b ≤ b := by
  have := Nat.div_le_self (b - 1) a
  dsimp [inverseIndex]
  omega

/-- Search length is logarithmic in the positive rational denominator; candidate
values remain polynomial in it. This exposes the uniform parameter-size budget. -/
theorem choose_encoding_bounds (k : ℕ) :
    ∃ K T : ℕ, ∀ a b (ha : 0 < a), 0 < b →
      chooseM k a b ha ≤ K * b ^ 2 ∧
      chooseExponent k a b ha ≤ T + 2 * (Nat.log 2 b + 1) := by
  obtain ⟨K, T, h⟩ := choose_bounds k
  refine ⟨K, T, ?_⟩
  intro a b ha hb
  have hs := inverseIndex_le_denominator a b hb
  have hlog : Nat.log 2 (inverseIndex a b) + 1 ≤ inverseIndex a b :=
    Nat.succ_le_of_lt (Nat.log_lt_self 2 (by exact Nat.succ_ne_zero _))
  constructor
  · calc
      chooseM k a b ha ≤ K * inverseIndex a b * (Nat.log 2 (inverseIndex a b) + 1) :=
        (h a b ha).1
      _ ≤ K * b * b := Nat.mul_le_mul (Nat.mul_le_mul_left K hs) (hlog.trans hs)
      _ = K * b ^ 2 := by ring
  · exact (h a b ha).2.trans (by have := Nat.log_mono_right (b := 2) hs; omega)

/-- Discharge the numeric path premises from actual priority-selected paths. -/
theorem selectedPaths_nodeCount_le {n : ℕ} (t : BranchTree.Tree)
    (F : SAT.CNF (Fin n)) (k : ℕ) (σ : ℚ) (hk : 2 ≤ k) (hσ : 0 < σ)
    (hanti : SunflowerBranch.Antichain F)
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) (hwidth : SAT.WidthAtMost k F)
    (hpaths : ∀ p ∈ t.paths, ∃ G, SelectedPath (chooseForSigma k σ hσ) F p G) :
    (t.nodeCount : ℝ) ≤
      ((depthConstant k (chooseForSigma k σ hσ) * n + 1 : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ ((σ : ℝ) * n) := by
  have hM : 2 ≤ chooseForSigma k σ hσ :=
    (chooseM_spec k σ.num.natAbs σ.den (rational_data σ hσ).1).1
  apply selected_nodeCount_le t k n σ hk hσ
  · intro p hp
    obtain ⟨G, hG⟩ := hpaths p hp
    exact hG.length_le hM hanti hnt hwidth
  · intro p hp
    obtain ⟨G, hG⟩ := hpaths p hp
    exact (Nat.le_div_iff_mul_le (by omega)).mpr
      (hG.count_true_mul_le hM hanti hnt hwidth)


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_VisitedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Passive absolute-coordinate instrumentation for the primitive machine.
The interval on every tape includes its initial input cells and every visited
head coordinate. The instrumentation never changes a primitive transition. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

open OAI.Algorithms.SubexponentialSAT.Computation
open scoped BigOperators

@[simp] theorem LocatedCfg.monitor_config {machine : PrimitiveMachine}
    (c : LocatedCfg machine) (config : machine.Cfg) :
    (c.monitor config).config = config := by
  cases hs : c.config.state with
  | inl answer => simp [LocatedCfg.monitor, hs]
  | inr q =>
      cases ht : machine.transition q (c.config.tapes (machine.scan q)).head with
      | inl answer => simp [LocatedCfg.monitor, hs, ht]
      | inr result =>
          obtain ⟨next, action⟩ := result
          simp [LocatedCfg.monitor, hs, ht]


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ParserProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-control parsers for the canonical formula encoding

These programs operate on two Boolean stacks and two Boolean registers.
Stack 0 is input; stack 1 accumulates output. Register 0 holds the last data
bit and register 1 records whether the last pop succeeded. Thus register 1
is true on successful delimiter termination and false on malformed input.
All stated running times count actual `BitProgram.step` transitions.
-/

namespace SubexponentialSAT.ParserProgram

open SubexponentialSAT.BitProgram

theorem frame_pop_tag (b v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 0) v p (b :: input) output) =
      some (cfg (some 1) b true input output) := by
  simp [step, cfg, execInstr, readRegs]

theorem frame_present_tag (v : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 1) v true input output) =
      some (cfg (some 2) v true input output) := by
  simp [step, cfg, execInstr]

theorem frame_true_tag (input output : List Bool) :
    step frameProgram (cfg (some 2) true true input output) =
      some (cfg (some 3) true true input output) := by
  simp [step, cfg, execInstr]

theorem frame_pop_data (b v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 3) v p (b :: input) output) =
      some (cfg (some 4) b true input output) := by
  simp [step, cfg, execInstr, readRegs]

theorem frame_present_data (v : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 4) v true input output) =
      some (cfg (some 5) v true input output) := by
  simp [step, cfg, execInstr]

theorem frame_push (b : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 5) b true input output) =
      some (cfg (some 0) b true input (b :: output)) := by
  simp [step, cfg, execInstr]

theorem frame_false_tag (input output : List Bool) :
    step frameProgram (cfg (some 2) false true input output) =
      some (cfg (some 6) false true input output) := by
  simp [step, cfg, execInstr]

theorem frame_halt (v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 6) v p input output) =
      some (cfg none v p input output) := by
  simp [step, cfg, execInstr]

theorem frame_cycle (b v p : Bool) (input output : List Bool) :
    Trace frameProgram 6 (cfg (some 0) v p (true :: b :: input) output)
      (cfg (some 0) b true input (b :: output)) :=
  .cons (frame_pop_tag true v p (b :: input) output)
    (.cons (frame_present_tag true (b :: input) output)
      (.cons (frame_true_tag (b :: input) output)
        (.cons (frame_pop_data b true true input output)
          (.cons (frame_present_data b input output)
            (.cons (frame_push b input output) (.refl _))))))

theorem frame_finish (v p : Bool) (input output : List Bool) :
    Trace frameProgram 4 (cfg (some 0) v p (false :: input) output)
      (cfg none false true input output) :=
  .cons (frame_pop_tag false v p input output)
    (.cons (frame_present_tag false input output)
      (.cons (frame_false_tag input output)
        (.cons (frame_halt false true input output) (.refl _))))

/-- Exact measured execution of the actual parser, preserving the unused suffix. -/
theorem frame_trace (bits rest output : List Bool) (v p : Bool) :
    Trace frameProgram (6 * bits.length + 4)
      (cfg (some 0) v p (Encoding.frame bits ++ rest) output)
      (cfg none false true rest (bits.reverse ++ output)) := by
  induction bits generalizing output v p with
  | nil => simpa [Encoding.frame_nil] using frame_finish v p rest output
  | cons b bits ih =>
      have h := (frame_cycle b v p (Encoding.frame bits ++ rest) output).trans
        (ih (b :: output) b true)
      have ht : 6 + (6 * bits.length + 4) = 6 * (b :: bits).length + 4 := by
        simp only [List.length_cons]
        omega
      simpa only [ht, Encoding.frame_cons, List.cons_append, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.nil_append] using h

/-! ## In-place removal of one escape frame -/

/-! The compiler turns the preceding actual instruction traces into actual
primitive tape executions. Each overhead below belongs to one fixed program. -/

end SubexponentialSAT.ParserProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RecordPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A reusable actual iterator over the project's framed-record representation.
The callback is a fixed structured program, whose executions are measured in the
same semantics as the parser and iterator. It is never an atomic semantic oracle.
-/

namespace SubexponentialSAT.RecordPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem state_eq_self {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool)
    (ht : base.regs p.tag = v) (hp : base.regs p.present = pr)
    (hf : base.regs p.found = f) (hs : base.stacks p.source = src)
    (ho : base.stacks p.payload = out) : state p base v pr f src out = base := by
  cases base with
  | mk regs stk =>
      simp only at ht hp hf hs ho
      simp only [state]
      congr 1
      · funext i
        by_cases hit : i = p.tag <;> by_cases hip : i = p.present <;>
          by_cases hif : i = p.found <;> subst_vars <;>
          simp_all []
      · funext i
        by_cases his : i = p.source <;> by_cases hio : i = p.payload <;>
          subst_vars <;> simp_all []

theorem registerMap_injective {r s : ℕ} (p : Ports r s) : Function.Injective (registerMap p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [registerMap, p.tag_ne_present, Ne.symm p.tag_ne_present]

theorem stackMap_injective {r s : ℕ} (p : Ports r s) : Function.Injective (stackMap p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [stackMap, p.source_ne_payload, Ne.symm p.source_ne_payload]

private theorem extend_pair {α β : Type} [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (a b : β) (base : α → β) :
    Function.extend (ParserProgram.pair x y) (ParserProgram.pair a b) base =
      Function.update (Function.update base x a) y b := by
  classical
  have hinj : Function.Injective (ParserProgram.pair x y) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [ParserProgram.pair, Ne.symm hxy]
  funext z
  by_cases hx : z = x
  · subst z
    have h := hinj.extend_apply (ParserProgram.pair a b) base (0 : Fin 2)
    simpa [ParserProgram.pair, hxy] using h
  · by_cases hy : z = y
    · subst z
      have h := hinj.extend_apply (ParserProgram.pair a b) base (1 : Fin 2)
      simpa [ParserProgram.pair] using h
    · have hout : ¬ ∃ i, ParserProgram.pair x y i = z := by
        rintro ⟨i, hi⟩
        fin_cases i <;> simp [ParserProgram.pair] at hi <;> subst z <;> contradiction
      rw [Function.extend_apply' _ _ _ hout]
      simp [hx, hy]

theorem embed_parserState {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f v' pr' : Bool) (src out src' out' : List Bool) :
    embedState (registerMap p) (stackMap p) (state p base v pr f src out)
      (parserState v' pr' src' out') = state p base v' pr' f src' out' := by
  unfold embedState parserState
  change StructuredProgram.State.mk
    (Function.extend (ParserProgram.pair p.tag p.present) (ParserProgram.pair v' pr') _)
    (Function.extend (ParserProgram.pair p.source p.payload) (ParserProgram.pair src' out') _) = _
  rw [extend_pair _ _ p.tag_ne_present, extend_pair _ _ p.source_ne_payload]
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
      simp_all [state, Function.update_apply, p.found_ne_tag, p.found_ne_present,
        p.tag_ne_present]
  · funext i
    by_cases hs : i = p.source <;> by_cases hp : i = p.payload <;>
      simp_all [state, Function.update_apply]

/-- The callback receives the reversed payload, with every auxiliary port framed. -/
theorem reader_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (bits tail out : List Bool) (v pr f : Bool) :
    Eval (reader p) (6 * bits.length + 4)
      (state p base v pr f (Encoding.frame bits ++ tail) out)
      (state p base false true f tail (bits.reverse ++ out)) := by
  have h := eval_call_lifted ParserProgram.frameProgram (registerMap p) (stackMap p)
    (state p base v pr f (Encoding.frame bits ++ tail) out)
    (registerMap_injective p) (stackMap_injective p)
    (a := parserState v pr (Encoding.frame bits ++ tail) out)
    (b := parserState false true tail (bits.reverse ++ out))
    (ParserProgram.frame_trace bits tail out v pr)
  simpa only [embed_parserState, reader] using h

theorem set_found_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f f' : Bool) (src out : List Bool) :
    Eval (atom (.set p.found f')) 1 (state p base v pr f src out)
      (state p base v pr f' src out) := by
  have h : (StructuredProgram.Atom.set p.found f').eval (state p base v pr f src out) =
      state p base v pr f' src out := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, state]
  rw [← h]
  exact .base (.atom _ _)

theorem set_tag_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f v' : Bool) (src out : List Bool) :
    Eval (atom (.set p.tag v')) 1 (state p base v pr f src out)
      (state p base v' pr f src out) := by
  have h : (StructuredProgram.Atom.set p.tag v').eval (state p base v pr f src out) =
      state p base v' pr f src out := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          state, p.found_ne_tag, p.tag_ne_present,
          Ne.symm p.tag_ne_present]
    · rfl
  rw [← h]
  exact .base (.atom _ _)

theorem pop_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f b : Bool) (src out : List Bool) :
    Eval (atom (.pop p.source p.tag p.present)) 1 (state p base v pr f (b :: src) out)
      (state p base b true f src out) := by
  have h : (StructuredProgram.Atom.pop p.source p.tag p.present).eval
      (state p base v pr f (b :: src) out) = state p base b true f src out := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          readRegs, state, p.found_ne_tag, p.found_ne_present,
          p.tag_ne_present, p.source_ne_payload]
    · funext i
      by_cases hs : i = p.source <;> by_cases hp : i = p.payload <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          state, p.source_ne_payload, Ne.symm p.source_ne_payload]
  rw [← h]
  exact .base (.atom _ _)

theorem pop_list_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (records : List (List Bool)) (suffix : List Bool) (v pr : Bool) :
    Eval (atom (.pop p.source p.tag p.present)) 1
      (state p base v pr false (Encoding.encodeList id records ++ suffix) [])
      (afterTag p base records suffix) := by
  cases records with
  | nil => simpa [Encoding.encodeList, afterTag] using pop_eval p base v pr false false suffix []
  | cons bits rest =>
      simpa [Encoding.encodeList, afterTag, List.append_assoc] using
        pop_eval p base v pr false true
          (Encoding.frame bits ++ (Encoding.encodeList id rest ++ suffix)) []

/-- Measured loop execution, including the final failed loop guard. -/
theorem loop_run {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (contract : CallbackContract p callback test cost invariant)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, hcallback⟩ := contract bits tail base valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) :=
            Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hrest⟩ := ih middle hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

/-- One fixed iterator handles all record counts and payload lengths. The
bound sums genuine callback executions and parser/guard instructions. -/
theorem iterate_run {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (contract : CallbackContract p callback test cost invariant)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hloop⟩ := loop_run p callback test cost invariant contract
    records suffix base valid
  refine ⟨1 + (1 + n), next, by omega, hnext, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

theorem loop_run_with {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (contract : CallbackContractWith p callback test cost invariant effect)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, Visits.nil _, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, heffect, hcallback⟩ := contract bits tail base valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle,
            Visits.hit ht heffect, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hhistory, hrest⟩ := ih middle hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext,
            Visits.miss ht heffect hhistory, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

/-- The effect-sensitive form is useful for map/filter/fold builders. -/
theorem iterate_run_with {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (contract : CallbackContractWith p callback test cost invariant effect)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hhistory, hloop⟩ :=
    loop_run_with p callback test cost invariant effect contract records suffix base valid
  refine ⟨1 + (1 + n), next, by omega, hnext, hhistory, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

theorem loop_run_with_on {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : CallbackContractWithOn p callback test cost invariant effect validPayload)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, Visits.nil _, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, heffect, hcallback⟩ :=
        contract bits tail base (validRecords bits (by simp)) valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle,
            Visits.hit ht heffect, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hhistory, hrest⟩ :=
            ih middle (fun item hi => validRecords item (by simp [hi])) hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext,
            Visits.miss ht heffect hhistory, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

theorem iterate_run_with_on {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : CallbackContractWithOn p callback test cost invariant effect validPayload)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hhistory, hloop⟩ :=
    loop_run_with_on p callback test cost invariant effect validPayload contract
      records suffix base validRecords valid
  refine ⟨1 + (1 + n), next, by omega, hnext, hhistory, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

theorem iterate_run_on {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (validPayload : List Bool → Prop)
    (contract : CallbackContractOn p callback test cost invariant validPayload)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  have hc : CallbackContractWithOn p callback test cost invariant (fun _ _ _ => True) validPayload := by
    intro bits tail state hv hi
    obtain ⟨n, next, hn, hnext, hrun⟩ := contract bits tail state hv hi
    exact ⟨n, next, hn, hnext, trivial, hrun⟩
  obtain ⟨n, next, hn, hnext, _, hrun⟩ := iterate_run_with_on p callback test cost invariant
    (fun _ _ _ => True) validPayload hc records suffix base validRecords valid v pr f
  exact ⟨n, next, hn, hnext, hrun⟩

end SubexponentialSAT.RecordPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpFrontend
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.absorb_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.normalize_set _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Syntactic frontend for the variable-parameter SAT algorithm

The external input declares `n` Boolean coordinates. We first normalize the
finite CNF, then enumerate only its syntactically appearing coordinates in
increasing order. The resulting coordinate set is retained through all later
branching; this frontend is not reapplied at sparsification leaves.

All constructions inspect finite syntax. No satisfiability test, choice of a
satisfying assignment, or noncomputable enumeration is used by `prepare`.
-/

namespace SubexponentialSAT.SubexpFrontend

open SAT

theorem literalCode_negate {n : ℕ} (l : Literal (Fin n)) :
    Encoding.literalCode l.negate = negateCode (Encoding.literalCode l) := by
  rcases l with ⟨v, p⟩
  have hd0 : (2 * v.val) / 2 = v.val := by omega
  have hd1 : (2 * v.val + 1) / 2 = v.val := by omega
  have hm0 : (2 * v.val) % 2 = 0 := by omega
  have hm1 : (2 * v.val + 1) % 2 = 1 := by omega
  cases p <;> simp [Encoding.literalCode, Literal.negate, negateCode,
    hd0, hd1, hm0, hm1]

end SubexponentialSAT.SubexpFrontend

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpPostfixControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Concrete postfix instruction dispatch and literal push

The fixed prefix tags are push `0`, add `10`, and multiply `11`.
A push tag is followed by an `Encoding.frame` coefficient payload. End of
the code stack ends the instruction stream. The base dispatcher exposes
explicit service exits. The linked program implements literal push through
the actual frame parser and a Boolean-stack encoding loop; scalar arithmetic
remains at explicit service boundaries.

Registers: 0 last bit, 1 successful-pop flag, 2 binary-operation flag.
Stacks: 0 serialized code, 1 unary operand depth, 2 framed operand data.
The operand data stack is preserved throughout dispatch. On a successful
dispatch the depth stack has already been adjusted for the pending service.
The linked literal service uses stack 3 as initially empty scratch and returns
to dispatch with that scratch empty and the framed operand list updated.
-/

namespace SubexponentialSAT.SubexpPostfixControl

open BitProgram

/-! ## Serialization of the existing postfix instruction type -/

/-! ## Literal-push service with the framed-list operand ABI -/

theorem escapeBits_append (a b : List Bool) :
    escapeBits (a ++ b) = escapeBits a ++ escapeBits b := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [escapeBits, ih]

theorem frame_eq_escape (bits : List Bool) :
    Encoding.frame bits = escapeBits bits ++ [false] := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [Encoding.frame_cons, escapeBits, ih]

theorem literalService_encode_cycle (b v p op : Bool) (code depth operands scratch : List Bool) :
    Trace literalService 5
      (cfg4 (some 9) v p op code depth operands (b :: scratch))
      (cfg4 (some 9) true true op code depth (true :: b :: operands) scratch) := by
  refine .cons (b := cfg4 (some 10) b true op code depth operands scratch) ?_ ?_
  · simp [step, execInstr, cfg4, triple, quadruple, readRegs]
  refine .cons (b := cfg4 (some 11) b true op code depth operands scratch) ?_ ?_
  · simp [step, execInstr, cfg4, triple, quadruple]
  refine .cons (b := cfg4 (some 12) b true op code depth (b :: operands) scratch) ?_ ?_
  · simp [step, execInstr, cfg4, triple, quadruple]
  refine .cons (b := cfg4 (some 13) true true op code depth (b :: operands) scratch) ?_ ?_
  · simp [step, execInstr, cfg4, triple, quadruple]
  refine .cons ?_ (.refl _)
  simp [step, execInstr, cfg4, triple, quadruple]

theorem literalService_encode_loop (scratch code depth operands : List Bool) (v p op : Bool) :
    Trace literalService (5 * scratch.length + 2)
      (cfg4 (some 9) v p op code depth operands scratch)
      (cfg4 (some 14) false false op code depth (escapeBits scratch.reverse ++ operands) []) := by
  induction scratch generalizing operands v p with
  | nil =>
      refine .cons (b := cfg4 (some 10) false false op code depth operands []) ?_ ?_
      · simp [step, execInstr, cfg4, triple, quadruple, readRegs]
      · refine .cons ?_ (.refl _)
        simp [step, execInstr, cfg4, triple, quadruple, escapeBits]
  | cons b bs ih =>
      have h := (literalService_encode_cycle b v p op code depth operands bs).trans
        (ih (true :: b :: operands) true true)
      have hn : 5 + (5 * bs.length + 2) = 5 * (b :: bs).length + 2 := by
        simp only [List.length_cons]
        omega
      simpa only [hn, List.reverse_cons, escapeBits_append, escapeBits,
        List.append_assoc, List.cons_append, List.nil_append] using h

theorem literalService_encode_trace (bits code depth operands : List Bool) (v p op : Bool) :
    Trace literalService (5 * bits.length + 7)
      (cfg4 (some 7) v p op code depth operands bits.reverse)
      (cfg4 none true false op code depth (true :: (Encoding.frame bits ++ operands)) []) := by
  have init : Trace literalService 2
      (cfg4 (some 7) v p op code depth operands bits.reverse)
      (cfg4 (some 9) false p op code depth (false :: operands) bits.reverse) := by
    refine .cons (b := cfg4 (some 8) false p op code depth operands bits.reverse) ?_ ?_
    · simp [step, execInstr, cfg4, triple, quadruple]
    · refine .cons ?_ (.refl _)
      simp [step, execInstr, cfg4, triple, quadruple]
  have loop := literalService_encode_loop bits.reverse code depth (false :: operands) false p op
  have finish : Trace literalService 3
      (cfg4 (some 14) false false op code depth (Encoding.frame bits ++ operands) [])
      (cfg4 none true false op code depth (true :: (Encoding.frame bits ++ operands)) []) := by
    refine .cons (b := cfg4 (some 15) true false op code depth (Encoding.frame bits ++ operands) []) ?_ ?_
    · simp [step, execInstr, cfg4, triple, quadruple]
    refine .cons (b := cfg4 (some 16) true false op code depth (true :: (Encoding.frame bits ++ operands)) []) ?_ ?_
    · simp [step, execInstr, cfg4, triple, quadruple]
    refine .cons ?_ (.refl _)
    simp [step, execInstr, cfg4, triple, quadruple]
  have loop' : Trace literalService (5 * bits.length + 2)
      (cfg4 (some 9) false p op code depth (false :: operands) bits.reverse)
      (cfg4 (some 14) false false op code depth (Encoding.frame bits ++ operands) []) := by
    simpa [List.length_reverse, List.reverse_reverse, frame_eq_escape,
      List.append_assoc] using loop
  have h := (init.trans loop').trans finish
  have hn : 2 + (5 * bits.length + 2) + 3 = 5 * bits.length + 7 := by omega
  simpa only [hn] using h

end SubexponentialSAT.SubexpPostfixControl

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizeProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Concrete syntax routines for CNF normalization

This module begins the machine implementation of normalization with the
complement-query operation used in tautology testing. `negateProgram` is one
fixed finite instruction table. It scans a unary literal code in pairs and
emits the code with its polarity flipped. Unbounded data stays on the stacks.

The theorems count actual `BitProgram.step` transitions. Full formula
deduplication, tautology filtering, and absorption are separate obligations;
this routine is not presented as the completed normalization algorithm.
-/

namespace SubexponentialSAT.SubexpNormalizeProgram

open BitProgram
open ParserProgram (cfg)

private theorem negate_start (v p : Bool) (input output : List Bool) :
    Trace negateProgram 2 (cfg (some 0) v p input output)
      (cfg (some 2) false p input (false :: output)) := by
  refine .cons (b := cfg (some 1) false p input output) ?_ (.cons ?_ (.refl _)) <;>
    simp [step, cfg, execInstr]

/-- Eight fixed instructions consume one pair of unary marks. -/
theorem negate_pair (v p : Bool) (input output : List Bool) :
    Trace negateProgram 8 (cfg (some 2) v p (true :: true :: input) output)
      (cfg (some 2) true true input (true :: true :: output)) := by
  refine .cons (b := cfg (some 3) true true (true :: input) output) ?_
    (.cons (b := cfg (some 4) true true (true :: input) output) ?_
    (.cons (b := cfg (some 5) true true (true :: input) output) ?_
    (.cons (b := cfg (some 6) true true input output) ?_
    (.cons (b := cfg (some 7) true true input output) ?_
    (.cons (b := cfg (some 8) true true input output) ?_
    (.cons (b := cfg (some 9) true true input (true :: output)) ?_
    (.cons ?_ (.refl _)))))))) <;>
    simp [step, cfg, execInstr, readRegs]

private theorem negate_finish (v p : Bool) (input output : List Bool) :
    Trace negateProgram 3 (cfg (some 12) v p input output)
      (cfg none false false input output) := by
  refine .cons (b := cfg (some 13) false p input output) ?_
    (.cons (b := cfg (some 14) false false input output) ?_
    (.cons ?_ (.refl _))) <;>
    simp [step, cfg, execInstr]

private theorem negate_even_zero (v p : Bool) (input output : List Bool) :
    Trace negateProgram 8 (cfg (some 2) v p (false :: input) output)
      (cfg none false false input (true :: output)) := by
  have h : Trace negateProgram 5 (cfg (some 2) v p (false :: input) output)
      (cfg (some 12) true true input (true :: output)) := by
    refine .cons (b := cfg (some 3) false true input output) ?_
      (.cons (b := cfg (some 4) false true input output) ?_
      (.cons (b := cfg (some 10) false true input output) ?_
      (.cons (b := cfg (some 11) true true input output) ?_
      (.cons ?_ (.refl _))))) <;>
      simp [step, cfg, execInstr, readRegs]
  exact h.trans (negate_finish true true input (true :: output))

private theorem negate_odd_zero (v p : Bool) (input output : List Bool) :
    Trace negateProgram 9 (cfg (some 2) v p (true :: false :: input) output)
      (cfg none false false input output) := by
  have h : Trace negateProgram 6 (cfg (some 2) v p (true :: false :: input) output)
      (cfg (some 12) false true input output) := by
    refine .cons (b := cfg (some 3) true true (false :: input) output) ?_
      (.cons (b := cfg (some 4) true true (false :: input) output) ?_
      (.cons (b := cfg (some 5) true true (false :: input) output) ?_
      (.cons (b := cfg (some 6) false true input output) ?_
      (.cons (b := cfg (some 7) false true input output) ?_
      (.cons ?_ (.refl _)))))) <;>
      simp [step, cfg, execInstr, readRegs]
  exact h.trans (negate_finish false true input output)

private theorem negate_even_loop (n : ℕ) (rest output : List Bool) (v p : Bool) :
    Trace negateProgram (8 * n + 8)
      (cfg (some 2) v p (Encoding.encodeNat (2 * n) ++ rest) output)
      (cfg none false false rest (List.replicate (2 * n + 1) true ++ output)) := by
  induction n generalizing output v p with
  | zero => simpa [Encoding.encodeNat] using negate_even_zero v p rest output
  | succ n ih =>
      have h := (negate_pair v p (Encoding.encodeNat (2 * n) ++ rest) output).trans
        (ih (true :: true :: output) true true)
      have htime : 8 + (8 * n + 8) = 8 * (n + 1) + 8 := by omega
      have hin : Encoding.encodeNat (2 * (n + 1)) ++ rest =
          true :: true :: (Encoding.encodeNat (2 * n) ++ rest) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega]
        simp [Encoding.encodeNat, List.replicate_add, List.append_assoc]
      have hout : List.replicate (2 * n + 1) true ++ true :: true :: output =
          List.replicate (2 * (n + 1) + 1) true ++ output := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
        simp [List.replicate_add, List.append_assoc]
      simpa only [htime, hin, hout] using h

private theorem negate_odd_loop (n : ℕ) (rest output : List Bool) (v p : Bool) :
    Trace negateProgram (8 * n + 9)
      (cfg (some 2) v p (Encoding.encodeNat (2 * n + 1) ++ rest) output)
      (cfg none false false rest (List.replicate (2 * n) true ++ output)) := by
  induction n generalizing output v p with
  | zero => simpa [Encoding.encodeNat] using negate_odd_zero v p rest output
  | succ n ih =>
      have h := (negate_pair v p (Encoding.encodeNat (2 * n + 1) ++ rest) output).trans
        (ih (true :: true :: output) true true)
      have htime : 8 + (8 * n + 9) = 8 * (n + 1) + 9 := by omega
      have hin : Encoding.encodeNat (2 * (n + 1) + 1) ++ rest =
          true :: true :: (Encoding.encodeNat (2 * n + 1) ++ rest) := by
        rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega]
        simp [Encoding.encodeNat, List.replicate_add, List.append_assoc]
      have hout : List.replicate (2 * n) true ++ true :: true :: output =
          List.replicate (2 * (n + 1)) true ++ output := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega]
        simp [List.replicate_add, List.append_assoc]
      simpa only [htime, hin, hout] using h

/-- Actual execution on a valid encoded literal. The input suffix and output
accumulator are preserved exactly, so this is usable as a linked subroutine. -/
theorem negate_trace (c : ℕ) (rest output : List Bool) (v p : Bool) :
    Trace negateProgram (negateSteps c)
      (cfg (some 0) v p (Encoding.encodeNat c ++ rest) output)
      (cfg none false false rest
        (Encoding.encodeNat (SubexpFrontend.negateCode c) ++ output)) := by
  have hmod : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases hmod with hmod | hmod
  · have hc : c = 2 * (c / 2) := by omega
    have hloop := negate_even_loop (c / 2) rest (false :: output) false p
    rw [← show Encoding.encodeNat c = Encoding.encodeNat (2 * (c / 2)) from
      congrArg Encoding.encodeNat hc] at hloop
    have h := (negate_start v p (Encoding.encodeNat c ++ rest) output).trans
      hloop
    have htime : 2 + (8 * (c / 2) + 8) = 8 * (c / 2) + 10 := by omega
    rw [htime] at h
    simpa [negateSteps, SubexpFrontend.negateCode, hmod, Encoding.encodeNat,
      List.append_assoc, Nat.add_assoc] using h
  · have hc : c = 2 * (c / 2) + 1 := by omega
    have hloop := negate_odd_loop (c / 2) rest (false :: output) false p
    rw [← show Encoding.encodeNat c = Encoding.encodeNat (2 * (c / 2) + 1) from
      congrArg Encoding.encodeNat hc] at hloop
    have h := (negate_start v p (Encoding.encodeNat c ++ rest) output).trans
      hloop
    have htime : 2 + (8 * (c / 2) + 9) = 8 * (c / 2) + 11 := by omega
    rw [htime] at h
    simpa [negateSteps, SubexpFrontend.negateCode, hmod, Encoding.encodeNat,
      List.append_assoc, Nat.add_assoc] using h

theorem negateSteps_le (c : ℕ) : negateSteps c ≤ 4 * c + 10 := by
  unfold negateSteps
  omega

/-! ## Actual record-filter output step

The predicate's result occupies register 2. The following fixed callback
consumes the reversed record on stack 3, prepends its framed representation to
stack 2 exactly when selected, and resets the iterator's flags. Its two other
stacks are preserved. Computing the selection bit is a separate operation.
-/

theorem emitRecord_trace (bits source work output : List Bool) (v p selected : Bool) :
    Trace emitRecordProgram (5 * bits.length + 7)
      ((filterState v p selected source work output bits.reverse).withPC
        (some emitRecordProgram.entry))
      ((filterState true false selected source work
        (true :: (Encoding.frame bits ++ output)) []).withPC none) := by
  have hstep : step emitRecordProgram = step SubexpPostfixControl.literalService := by
    funext c
    rfl
  change SubexponentialSAT.Computation.Trace (step emitRecordProgram) _ _ _
  rw [hstep]
  simpa only [emitRecordProgram, step, filterState, StructuredProgram.State.withPC,
    SubexpPostfixControl.cfg4] using
      SubexpPostfixControl.literalService_encode_trace bits source work output v p selected

theorem discardRecord_trace (bits source work output : List Bool) (v p selected : Bool) :
    Trace discardRecordProgram (2 * bits.length + 3)
      ((filterState v p selected source work output bits.reverse).withPC
        (some discardRecordProgram.entry))
      ((filterState false false selected source work output []).withPC none) := by
  have h := StackRoutines.clearProgram_trace (r := 3) (s := 4) 3 0 1
    (SubexpPostfixControl.triple v p selected)
    (SubexpPostfixControl.quadruple source work output bits.reverse)
  have hh := StackRoutines.halt_after_trace (StackRoutines.clearProgram (3 : Fin 4)
    (0 : Fin 3) 1) h 2 rfl rfl
  simpa [discardRecordProgram, StackRoutines.clearProgram, StackRoutines.clearResult,
    StackRoutines.clearStacks, filterState, StructuredProgram.State.withPC,
    readRegs, Nat.add_assoc] using hh

theorem resetFilterFlags_eval (v p selected : Bool)
    (source work output payload : List Bool) :
    StructuredProgram.Eval resetFilterFlags 3
      (filterState v p selected source work output payload)
      (filterState false true false source work output payload) := by
  have h0 : StructuredProgram.Eval (.atom (.set 0 false)) 1
      (filterState v p selected source work output payload)
      (filterState false p selected source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 0 false)
        (filterState v p selected source work output payload)
  have h1 : StructuredProgram.Eval (.atom (.set 1 true)) 1
      (filterState false p selected source work output payload)
      (filterState false true selected source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 1 true)
        (filterState false p selected source work output payload)
  have h2 : StructuredProgram.Eval (.atom (.set 2 false)) 1
      (filterState false true selected source work output payload)
      (filterState false true false source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 2 false)
        (filterState false true selected source work output payload)
  exact .seq h0 (.seq h1 h2)

/-- An actual measured branch: the kept record is encoded, and an omitted
record is consumed. Both paths leave the callback ready for the next record. -/
theorem emitIfSelected_eval (selected : Bool)
    (bits source work output : List Bool) (v p : Bool) :
    StructuredCalls.Eval emitIfSelected (emitIfSelectedSteps selected bits)
      (filterState v p selected source work output bits.reverse)
      (filterState false true false source work
        (if selected then true :: (Encoding.frame bits ++ output) else output) []) := by
  cases selected with
  | false =>
      have hc := StructuredCalls.Eval.call discardRecordProgram
        (discardRecord_trace bits source work output v p false)
      have hi := StructuredCalls.Eval.ite_false (yes := .call emitRecordProgram)
        (test := (2 : Fin 3)) (by rfl) hc
      have hs := hi.seq (StructuredCalls.Eval.base
        (resetFilterFlags_eval false false false source work output []))
      simpa [emitIfSelected, emitIfSelectedSteps, Nat.add_assoc] using hs
  | true =>
      have hc := StructuredCalls.Eval.call emitRecordProgram
        (emitRecord_trace bits source work output v p true)
      have hi := StructuredCalls.Eval.ite_true (no := .call discardRecordProgram)
        (test := (2 : Fin 3)) (by rfl) hc
      have hs := hi.seq (StructuredCalls.Eval.base
        (resetFilterFlags_eval true false true source work
          (true :: (Encoding.frame bits ++ output)) []))
      simpa [emitIfSelected, emitIfSelectedSteps, Nat.add_assoc] using hs

theorem emitIfSelected_trace (selected : Bool)
    (bits source work output : List Bool) (v p : Bool) :
    Trace emitIfSelectedProgram (emitIfSelectedSteps selected bits + 1)
      ((filterState v p selected source work output bits.reverse).withPC
        (some emitIfSelectedProgram.entry))
      ((filterState false true false source work
        (if selected then true :: (Encoding.frame bits ++ output) else output) []).withPC none) :=
  StructuredCalls.compiled_halt_trace
    (emitIfSelected_eval selected bits source work output v p) 3 2

theorem emitIfSelected_steps_le (selected : Bool) (bits : List Bool) :
    emitIfSelectedSteps selected bits + 1 ≤ 5 * bits.length + 12 := by
  unfold emitIfSelectedSteps
  split <;> omega

/-! ## A complete record-order reversal pass

Prepending accepted records reverses their order. This second, unconditional
pass restores the order required by `List.filter` and the executable
sparsifier. It reverses the records, never the bits within a record.
-/

theorem recordState_eq (base : StructuredProgram.State 3 4)
    (v p f : Bool) (source payload : List Bool) :
    RecordPrograms.state filterPorts base v p f source payload =
      filterState v p f source (base.stacks 1) (base.stacks 2) payload := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    fin_cases i <;> simp [ filterPorts,
      SubexpPostfixControl.triple]
  · funext i
    fin_cases i <;> simp [ filterPorts,
      SubexpPostfixControl.quadruple]

theorem emitEveryRecord_eval (bits source work output : List Bool) (v p f : Bool) :
    StructuredCalls.Eval emitEveryRecord (5 * bits.length + 12)
      (filterState v p f source work output bits.reverse)
      (filterState false true false source work
        (true :: (Encoding.frame bits ++ output)) []) := by
  have hset : StructuredProgram.Eval (.atom (.set 2 true)) 1
      (filterState v p f source work output bits.reverse)
      (filterState v p true source work output bits.reverse) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 2 true)
        (filterState v p f source work output bits.reverse)
  have h := (StructuredCalls.Eval.base hset).seq
    (emitIfSelected_eval true bits source work output v p)
  have ht : 1 + emitIfSelectedSteps true bits = 5 * bits.length + 12 := by
    simp only [emitIfSelectedSteps, ite_true, if_true]
    omega
  simpa only [ht, emitEveryRecord, Bool.true_eq, ite_true, if_true] using h

theorem emitEveryRecord_contract :
    RecordPrograms.CallbackContractWith filterPorts emitEveryRecord
      (fun _ => false) (fun bits => 5 * bits.length + 12) (fun _ => True) PrependEffect := by
  intro bits tail base _
  let next : StructuredProgram.State 3 4 :=
    { base with «stacks» :=
        Function.update base.stacks 2 (true :: (Encoding.frame bits ++ base.stacks 2)) }
  refine ⟨5 * bits.length + 12, next, le_rfl, trivial, ?_, ?_⟩
  · simp [PrependEffect, next]
  · rw [recordState_eq, recordState_eq]
    simpa [next] using
      emitEveryRecord_eval bits tail (base.stacks 1) (base.stacks 2) false true false

theorem prependVisits_result {records : List (List Bool)}
    {before after : StructuredProgram.State 3 4}
    (h : RecordPrograms.Visits (fun _ => false) PrependEffect records before after)
    (acc : List (List Bool)) (hacc : before.stacks 2 = Encoding.encodeList id acc) :
    after.stacks 2 = Encoding.encodeList id (records.reverse ++ acc) ∧
      after.stacks 1 = before.stacks 1 := by
  induction h generalizing acc with
  | nil base => simpa using And.intro hacc (Eq.refl (base.stacks 1))
  | hit ht _ => cases ht
  | @miss bits records before middle after _ he _ ih =>
      have hm : middle.stacks 2 = Encoding.encodeList id (bits :: acc) := by
        rw [he.2, hacc]
        rfl
      obtain ⟨hout, hwork⟩ := ih (bits :: acc) hm
      refine ⟨?_, hwork.trans he.1⟩
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hout

theorem reverseRecords_eval (records acc : List (List Bool))
    (suffix work : List Bool) (v p f : Bool) :
    ∃ n, n ≤ 3 + RecordPrograms.budget (fun bits => 5 * bits.length + 12) records ∧
      StructuredCalls.Eval reverseRecordsCmd n
        (filterState v p f (Encoding.encodeList id records ++ suffix) work
          (Encoding.encodeList id acc) [])
        (filterState false true false suffix work
          (Encoding.encodeList id (records.reverse ++ acc)) []) := by
  let base := filterState false true false [] work (Encoding.encodeList id acc) []
  obtain ⟨n, next, hn, _, hhistory, hrun⟩ :=
    RecordPrograms.iterate_run_with filterPorts emitEveryRecord
      (fun _ => false) (fun bits => 5 * bits.length + 12) (fun _ => True) PrependEffect
      emitEveryRecord_contract records suffix base trivial v p f
  obtain ⟨hout, hwork⟩ := prependVisits_result hhistory acc rfl
  rw [recordState_eq, recordState_eq, hout, hwork] at hrun
  have hany : records.any (fun _ => false) = false := by
    induction records <;> simp_all
  refine ⟨n, hn, ?_⟩
  simpa [reverseRecordsCmd, base, filterState, hany] using hrun

theorem reverseRecords_budget (records : List (List Bool)) :
    RecordPrograms.budget (fun bits => 5 * bits.length + 12) records =
      11 * (records.map List.length).sum + 19 * records.length := by
  induction records with
  | nil => rfl
  | cons bits records ih =>
      simp only [RecordPrograms.budget, ih, List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- The entire record reversal pass takes linearly many actual instructions.
It preserves a trailing input suffix and the separate work stack. -/
theorem reverseRecords_runsIn (records acc : List (List Bool))
    (suffix work : List Bool) (v p f : Bool) :
    RunsIn reverseRecordsProgram (10 * (Encoding.encodeList id records).length)
      ((filterState v p f (Encoding.encodeList id records ++ suffix) work
        (Encoding.encodeList id acc) []).withPC (some reverseRecordsProgram.entry))
      ((filterState false true false suffix work
        (Encoding.encodeList id (records.reverse ++ acc)) []).withPC none) := by
  obtain ⟨n, hn, hrun⟩ := reverseRecords_eval records acc suffix work v p f
  refine ⟨n + 1, ?_, StructuredCalls.compiled_halt_trace hrun 0 2⟩
  rw [reverseRecords_budget] at hn
  have hlength := ProgramEncoding.encodeRecords_length records
  change (Encoding.encodeList id records).length = _ at hlength
  omega

/-! ## Exact-order contract for the full normalization filter

The selection callback in the following theorem is a fixed structured
program with measured executions. No procedure is manufactured from the
mathematical predicate. Once that callback is supplied, the theorem tracks
the output of the actual generic record iterator, including record order.
-/

theorem filterVisits_result {r s : ℕ} (output : Fin s) (keep : List Bool → Bool)
    {records : List (List Bool)} {before after : StructuredProgram.State r s}
    (h : RecordPrograms.Visits (fun _ => false) (FilterEffect output keep)
      records before after)
    (acc : List (List Bool)) (hacc : before.stacks output = Encoding.encodeList id acc) :
    after.stacks output = Encoding.encodeList id ((records.filter keep).reverse ++ acc) := by
  induction h generalizing acc with
  | nil base => simpa using hacc
  | hit ht _ => cases ht
  | @miss bits records before middle after _ he _ ih =>
      cases hkeep : keep bits with
      | false =>
          have hm : middle.stacks output = Encoding.encodeList id acc := by
            simpa [FilterEffect, hkeep, hacc] using he
          simpa [List.filter_cons, hkeep] using ih acc hm
      | true =>
          have hm : middle.stacks output = Encoding.encodeList id (bits :: acc) := by
            simpa [FilterEffect, hkeep, hacc, Encoding.encodeList] using he
          simpa [List.filter_cons, hkeep, List.reverse_cons, List.append_assoc] using
            ih (bits :: acc) hm

end SubexponentialSAT.SubexpNormalizeProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseCountProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appendix A: the mathematical depth-first transition and its count invariant.

The transition below specifies a leaf operation by its exact count. It is not a
primitive implementation of that operation, and no bit-time bound is asserted.
The pending list retains the current node and one sibling per branch on the
active path; completed leaves are discarded immediately.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram

open SAT DisjointBranch
open scoped BigOperators

variable {n : ℕ}

theorem Transition.mass_eq {s t : State n} (h : Transition s t) : mass t = mass s := by
  cases h with
  | idle => rfl
  | leaf node rest total => simp [mass, Nat.add_assoc]
  | branch node rest total c H =>
    simp only [mass, List.map_cons, List.sum_cons]
    rw [count_children node.formula c H]
    omega

theorem Transitions.mass_eq {steps : ℕ} {s t : State n}
    (h : Transitions steps s t) : mass t = mass s := by
  induction h with
  | refl => rfl
  | cons hs ht ih => exact ih.trans hs.mass_eq

theorem priority_literalMass_lt {M c : ℕ} {F : CNF (Fin n)} {H : Clause (Fin n)}
    (hM : 2 ≤ M) (hpriority : SparsePriority.Priority F M c H) :
    SunflowerBranch.literalMass (childA F c H) < SunflowerBranch.literalMass F ∧
      SunflowerBranch.literalMass (childB F c H) < SunflowerBranch.literalMass F := by
  obtain ⟨⟨C, hC, hc, hHC⟩, hpos, hproper, hdegree⟩ :=
    hpriority.spec
  have hsel : (selected F c H).Nonempty := ⟨C, mem_selected.mpr ⟨hC, hc, hHC⟩⟩
  have hpow : M ≤ M ^ (c - H.card) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < M)
      (by omega : 1 ≤ c - H.card)
  exact ⟨literalMass_childA_lt hsel hproper,
    literalMass_childB_lt (Finset.card_pos.mp hpos) hproper
      (hM.trans (hpow.trans hdegree))⟩

theorem PriorityDerivation.selectedPaths {M : ℕ} {F : CNF (Fin n)} {tree : BranchTree.Tree}
    (h : PriorityDerivation M F tree) :
    ∀ p ∈ tree.paths, ∃ G, SparseCharging.SelectedPath M F p G := by
  induction h with
  | @leaf F ht =>
    intro p hp
    simp only [BranchTree.Tree.paths, Finset.mem_singleton] at hp
    subst p
    exact ⟨F, .nil F⟩
  | @branch F c H A B hp hA hB ihA ihB =>
    intro p hmem
    simp only [BranchTree.Tree.paths, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image] at hmem
    rcases hmem with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨F, .nil F⟩
    · obtain ⟨G, hG⟩ := ihA q hq
      exact ⟨G, .step false hp hG⟩
    · obtain ⟨G, hG⟩ := ihB q hq
      exact ⟨G, .step true hp hG⟩

theorem PriorityDerivation.nodeCount_bound {F : CNF (Fin n)} {tree : BranchTree.Tree}
    (k : ℕ) (σ : ℚ) (hk : 2 ≤ k) (hσ : 0 < σ)
    (h : PriorityDerivation (SparseBudget.chooseForSigma k σ hσ) F tree)
    (hanti : SunflowerBranch.Antichain F) (hnt : ∀ C ∈ F, ¬ C.IsTautology)
    (hwidth : WidthAtMost k F) :
    (tree.nodeCount : ℝ) ≤
      ((SparseCharging.depthConstant k (SparseBudget.chooseForSigma k σ hσ) * n + 1 : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ ((σ : ℝ) * n) :=
  SparseBudget.selectedPaths_nodeCount_le tree F k σ hk hσ hanti hnt hwidth h.selectedPaths

theorem formulaBitLength_le (F : CNF (Fin n)) (k : ℕ) (hF : WidthAtMost k F) :
    Encoding.formulaBitLength F ≤ formulaBound n k :=
  (Encoding.formulaBitLength_upper F hF).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (SparsePriority.clause_card_le F k hF)) _)

theorem encodeBody_length_le (F : RawCNF n) (k : ℕ)
    (hC : ∀ C ∈ F, C.Nodup) (hF : (F.map ExecCNF.clauseSet).Nodup)
    (hwidth : WidthAtMost k (ExecCNF.formulaSet F)) :
    (encodeBody F).length ≤ formulaBound n k := by
  have h := formulaBitLength_le (ExecCNF.formulaSet F) k hwidth
  rw [Encoding.formulaBitLength_eq] at h
  rw [encodeBody, encodeRawCNFBody_length_eq F hC hF]
  omega

theorem selectedPath_invariants {M k : ℕ} {F G : CNF (Fin n)}
    {bits : List Bool} (hp : SparseCharging.SelectedPath M F bits G)
    (hanti : SunflowerBranch.Antichain F)
    (hnt : ∀ C ∈ F, ¬ C.IsTautology) (hwidth : WidthAtMost k F) :
    SunflowerBranch.Antichain G ∧ (∀ C ∈ G, ¬ C.IsTautology) ∧ WidthAtMost k G := by
  revert hanti hnt hwidth
  induction hp with
  | nil F => exact fun ha hn hw => ⟨ha, hn, hw⟩
  | @step F G bits c H b hpriority hp ih =>
    intro ha hn hw
    obtain ⟨⟨C, hC, hc, hHC⟩, hpos, hproper, _⟩ := hpriority.spec
    have hsel : (selected F c H).Nonempty := ⟨C, mem_selected.mpr ⟨hC, hc, hHC⟩⟩
    cases b with
    | false =>
      apply ih (childA_antichain F c H) (childA_not_tautological hn hsel)
      exact childA_widthAtMost hw hsel hproper
    | true =>
      apply ih (childB_antichain F c H) (childB_not_tautological hn)
      exact childB_widthAtMost hw hsel (Finset.card_pos.mp hpos) hproper


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramStateFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Reusable data projection and framing for genuine finite subroutine calls.
The projection/embedding functions specify states; executable code uses only
the fixed instruction-port relocation already proved by ProgramLinking. -/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

@[simp] theorem embedState_project {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (d : State R S)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    embedState register stack d (projectState register stack d) = d := by
  apply embedState_eq_of_ports register stack d d _ hr hs
  · intro i; rfl
  · intro i hi; rfl
  · intro i; rfl
  · intro i hi; rfl

@[simp] theorem projectState_embed {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    projectState register stack (embedState register stack frame d) = d := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    exact embedState_register register stack frame d hr i
  · funext i
    exact embedState_stack register stack frame d hs i

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticExpressionSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.ArithmeticExpressionSupport

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem pushWord_eval {S : ℕ} (dst : Fin S) (bits : List Bool) (d : Data S) :
    ∃ rf : Fin 8 → Bool, Eval (pushWord dst bits) (2 * bits.length) d
      ⟨rf, Function.update d.stacks dst (bits ++ d.stacks dst)⟩ := by
  induction bits generalizing d with
  | nil =>
      refine ⟨d.regs, ?_⟩
      have hs : Function.update d.stacks dst (d.stacks dst) = d.stacks :=
        Function.update_eq_self dst d.stacks
      simpa [pushWord, hs] using Eval.base (StructuredProgram.Eval.skip d)
  | cons b bs ih =>
      obtain ⟨rf, h⟩ := ih d
      let middle : Data S := ⟨rf, Function.update d.stacks dst (bs ++ d.stacks dst)⟩
      have hset := Eval.base (StructuredProgram.Eval.atom (.set (0 : Fin 8) b) middle)
      have hpush := Eval.base (StructuredProgram.Eval.atom (.push dst (0 : Fin 8))
        ((StructuredProgram.Atom.set 0 b).eval middle))
      refine ⟨Function.update rf 0 b, ?_⟩
      simpa [pushWord, atom, middle, StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg,
        StructuredProgram.State.withPC, execInstr, Nat.mul_add, Nat.add_assoc] using
        Eval.seq h (Eval.seq hset hpush)

theorem bits_value (n : ℕ) : BinaryArithmetic.toNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp []
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      cases b <;> simp [BinaryArithmetic.toNat, ih, Nat.bit, Nat.add_comm]

end SubexponentialSAT.ArithmeticExpressionSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Explicit costs for the executable clause loops

These routines return their result together with the number of charged events
in the displayed recursive execution. A recursive list-case inspection costs
one event; a literal equality test costs one further event. These are list-loop
and comparison units, **not** primitive bit-machine transitions. In particular,
`DecidableEq α` is an equality interface, not a unit-cost bit implementation.
No cost is attached to an arbitrary uninstrumented function.
-/

namespace SubexponentialSAT.ExecClauseCost

universe u v
variable {α : Type u} {β : Type v}

open SubexponentialSAT.BitProgram

theorem bitEquality_nil_nil (r : Fin 5 → Bool) :
    Trace bitEqualityProgram 7 (bitEqualityStart r [] [])
      (bitEqualityEnd (poppedRegs r none none) [] [] true) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_nil (r : Fin 5 → Bool) (x : Bool) (xs : List Bool) :
    Trace bitEqualityProgram 6 (bitEqualityStart r (x :: xs) [])
      (bitEqualityEnd (poppedRegs r (some x) none) xs [] false) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_nil_cons (r : Fin 5 → Bool) (y : Bool) (ys : List Bool) :
    Trace bitEqualityProgram 6 (bitEqualityStart r [] (y :: ys))
      (bitEqualityEnd (poppedRegs r none (some y)) [] ys false) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_eq (r : Fin 5 → Bool) (x : Bool) (xs ys : List Bool) :
    Trace bitEqualityProgram 7 (bitEqualityStart r (x :: xs) (x :: ys))
      (bitEqualityStart (Function.update (poppedRegs r (some x) (some x)) 4 false) xs ys) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_ne (r : Fin 5 → Bool) (x y : Bool) (xs ys : List Bool)
    (h : x ≠ y) :
    Trace bitEqualityProgram 9 (bitEqualityStart r (x :: xs) (y :: ys))
      (bitEqualityEnd (poppedRegs r (some x) (some y)) xs ys false) := by
  have hxor : (x ^^ y) = true := by cases x <;> cases y <;> simp_all
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks, hxor]
  funext i
  fin_cases i <;> simp [bitStacks]


/-- A genuine instruction trace. Comparison destroys the inspected prefixes;
it may leave residual tails on an early mismatch. -/
theorem bitEquality_runs (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ n ≤ 9 * (xs.length + 1), ∃ c : Cfg 5 2 10,
      Trace bitEqualityProgram n (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) := by
  induction xs generalizing r ys with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨7, by simp, bitEqualityEnd (poppedRegs r none none) [] [] true,
        bitEquality_nil_nil r, rfl, ?_⟩
      simp [bitEqualityEnd]
    | cons y ys =>
      refine ⟨6, by simp, bitEqualityEnd (poppedRegs r none (some y)) [] ys false,
        bitEquality_nil_cons r y ys, rfl, ?_⟩
      simp [bitEqualityEnd]
  | cons x xs ih =>
    cases ys with
    | nil =>
      refine ⟨6, by simp; omega,
        bitEqualityEnd (poppedRegs r (some x) none) xs [] false,
        bitEquality_cons_nil r x xs, rfl, ?_⟩
      simp [bitEqualityEnd]
    | cons y ys =>
      by_cases hxy : x = y
      · subst y
        obtain ⟨n, hn, c, hc, hpc, hout⟩ :=
          ih (Function.update (poppedRegs r (some x) (some x)) 4 false) ys
        refine ⟨7 + n, ?_, c, (bitEquality_cons_eq r x xs ys).trans hc, hpc, ?_⟩
        · simp only [List.length_cons]
          omega
        · simpa using hout
      · refine ⟨9, by simp,
          bitEqualityEnd (poppedRegs r (some x) (some y)) xs ys false,
          bitEquality_cons_ne r x y xs ys hxy, rfl, ?_⟩
        simp [bitEqualityEnd, hxy]

theorem bitEquality_runsIn (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ c : Cfg 5 2 10,
      RunsIn bitEqualityProgram (9 * (xs.length + 1)) (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) := by
  obtain ⟨n, hn, c, hc, hpc, hout⟩ := bitEquality_runs r xs ys
  exact ⟨c, ⟨n, hn, hc⟩, hpc, hout⟩


theorem bitEquality_step_length_le {c c' : Cfg 5 2 10}
    (h : step bitEqualityProgram c = some c') (i : Fin 2) :
    (c'.stacks i).length ≤ (c.stacks i).length := by
  cases hpc : c.pc with
  | none => simp [step, hpc] at h
  | some q =>
    have he : execInstr (bitEqualityProgram.code q) c = c' := by
      simpa [step, hpc] using h
    subst c'
    fin_cases q <;> simp [ execInstr]
    all_goals
      simp only [Function.update_apply]
      split <;> simp_all [List.length_tail]

theorem bitEquality_trace_length_le {c c' : Cfg 5 2 10} {n : ℕ}
    (h : Trace bitEqualityProgram n c c') (i : Fin 2) :
    (c'.stacks i).length ≤ (c.stacks i).length := by
  induction h with
  | refl => exact le_rfl
  | cons hs ht ih => exact ih.trans (bitEquality_step_length_le hs i)

/-- The additional size postcondition permits the caller to charge cleanup. -/
theorem bitEquality_runsIn_bounded (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ c : Cfg 5 2 10,
      RunsIn bitEqualityProgram (9 * (xs.length + 1)) (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) ∧
      (c.stacks 0).length ≤ xs.length ∧ (c.stacks 1).length ≤ ys.length := by
  obtain ⟨c, ⟨n, hn, ht⟩, hpc, hout⟩ := bitEquality_runsIn r xs ys
  refine ⟨c, ⟨n, hn, ht⟩, hpc, hout, ?_, ?_⟩
  · simpa [bitEqualityStart, bitStacks] using bitEquality_trace_length_le ht 0
  · simpa [bitEqualityStart, bitStacks] using bitEquality_trace_length_le ht 1


end SubexponentialSAT.ExecClauseCost

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseCost39Lift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms
namespace SubexponentialSAT.ExecClauseCost
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem membershipEqReg_injective : Function.Injective membershipEqReg := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 7 => x.val) h

theorem membershipEqStack_injective : Function.Injective membershipEqStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [membershipEqStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stkValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

/-- The actual comparator call framed in the membership routine's fixed ports.
Unassigned data is preserved, and the inspected stacks retain bounded tails. -/
theorem membershipEq_eval (d : State 7 5) :
    ∃ n ≤ 9 * ((d.stacks 1).length + 1), ∃ e : State 7 5,
      Eval (.call membershipEqProgram) n d e ∧
      e.regs 4 = decide (d.stacks 1 = d.stacks 3) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 2 = d.stacks 2 ∧ e.stacks 4 = d.stacks 4 ∧
      (e.stacks 1).length ≤ (d.stacks 1).length ∧
      (e.stacks 3).length ≤ (d.stacks 3).length ∧
      e.regs 5 = d.regs 5 ∧ e.regs 6 = d.regs 6 := by
  let a : State 5 2 := ⟨d.regs ∘ membershipEqReg, d.stacks ∘ membershipEqStack⟩
  obtain ⟨c, ⟨n, hn, ht⟩, hpc, hout, hleft, hright⟩ :=
    bitEquality_runsIn_bounded (d.regs ∘ membershipEqReg) (d.stacks 1) (d.stacks 3)
  have ha : a.withPC (some bitEqualityProgram.entry) =
      bitEqualityStart (d.regs ∘ membershipEqReg) (d.stacks 1) (d.stacks 3) := by
    unfold a SubexponentialSAT.StructuredProgram.State.withPC bitEqualityStart bitEqualityProgram
    congr 1
    funext i
    fin_cases i <;> rfl
  have hc : (SubexponentialSAT.StructuredProgram.State.ofCfg c).withPC (none : Option (Fin 10)) = c := by
    cases c
    simp_all [SubexponentialSAT.StructuredProgram.State.ofCfg, SubexponentialSAT.StructuredProgram.State.withPC]
  have htrace : Trace bitEqualityProgram n (a.withPC (some bitEqualityProgram.entry))
      ((SubexponentialSAT.StructuredProgram.State.ofCfg c).withPC none) := by
    rw [ha, hc]
    exact ht
  have heval := eval_call_lifted bitEqualityProgram membershipEqReg membershipEqStack d
    membershipEqReg_injective membershipEqStack_injective htrace
  have hstart : embedState membershipEqReg membershipEqStack d a = d :=
    embed_restricted _ _ membershipEqReg_injective membershipEqStack_injective d
  rw [hstart] at heval
  let e := embedState membershipEqReg membershipEqStack d (SubexponentialSAT.StructuredProgram.State.ofCfg c)
  refine ⟨n, hn, e, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e.regs (membershipEqReg 4) = _
    rw [embedState_register _ _ _ _ membershipEqReg_injective]
    exact hout
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · change (e.stacks (membershipEqStack 0)).length ≤ _
    rw [embedState_stack _ _ _ _ membershipEqStack_injective]
    exact hleft
  · change (e.stacks (membershipEqStack 1)).length ≤ _
    rw [embedState_stack _ _ _ _ membershipEqStack_injective]
    exact hright
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

end SubexponentialSAT.ExecClauseCost

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFMembership
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Encoded CNF membership building blocks

Fixed ports: source 0, reversed current payload 1, preserved reversed query 2,
query copy 3, and temporary stack 4. Register 4 is the answer; registers 5 and
6 are the outer-list tag and presence flag. Registers 0--3 are work bits.
-/

namespace SubexponentialSAT.ExecCNFMembership

open SubexponentialSAT.BitProgram
open SubexponentialSAT.StructuredCalls

theorem copyQuery_eval (d : Data) (htmp : d.stacks 4 = []) :
    Eval copyQuery (7 * (d.stacks 2).length + 5) d (copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 7) (s := 5)
    2 3 4 0 1 (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp
  have hh : step copyQueryProgram
      (StackRoutines.copyResult 7 2 3 0 1 d.regs d.stacks) =
      some ((copied d).withPC none) := by
    simp [step, StackRoutines.copyResult,
      copied, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  change Computation.Trace (step copyQueryProgram) (7 * (d.stacks 2).length + 5)
    (d.withPC (some 0)) ((copied d).withPC none)
  exact h.trans (.cons hh (.refl _))

theorem clear_eval (port : Fin 5) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace (r := 7) (s := 5) port 0 1 d.regs d.stacks
  have hh : step (clearProgram port)
      (StackRoutines.clearResult 2 port 0 1 d.regs d.stacks) =
      some ((cleared port d).withPC none) := by
    simp [step, StackRoutines.clearResult,
      cleared, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  change Computation.Trace (step (clearProgram port)) (2 * (d.stacks port).length + 3)
    (d.withPC (some 0)) ((cleared port d).withPC none)
  exact h.trans (.cons hh (.refl _))

/-- Actual call traces, not a semantic equality instruction, implement the
callback. The preserved query and source suffix make another iteration safe. -/
theorem callback_eval (d : Data) (hcopy : d.stacks 3 = []) (htmp : d.stacks 4 = []) :
    ∃ n ≤ 20 * ((d.stacks 1).length + (d.stacks 2).length + 1), ∃ e : Data,
      Eval callback n d e ∧
      e.regs 4 = decide (d.stacks 1 = d.stacks 2) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧ e.stacks 2 = d.stacks 2 ∧
      e.stacks 3 = [] ∧ e.stacks 4 = [] ∧
      e.regs 5 = d.regs 5 ∧ e.regs 6 = d.regs 6 := by
  obtain ⟨n, hn, e, heval, hanswer, hsource, hquery, htemp, hleft, hright, htag, hpresent⟩ :=
    SubexponentialSAT.ExecClauseCost.membershipEq_eval (copied d)
  simp only [copied_stack_zero, copied_stack_one, copied_stack_two, copied_stack_three,
    copied_stack_four, copied_reg_five, copied_reg_six, hcopy, List.append_nil]
      at hn hanswer hsource hquery htemp hleft hright htag hpresent
  let result := cleared 3 (cleared 1 e)
  let steps := (7 * (d.stacks 2).length + 5) +
    (n + ((2 * (e.stacks 1).length + 3) + (2 * (e.stacks 3).length + 3)))
  refine ⟨steps, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [steps]
    omega
  · apply Eval.seq (copyQuery_eval d htmp)
    apply Eval.seq heval
    apply Eval.seq (clear_eval 1 e)
    simpa [result, cleared, StackRoutines.clearStacks] using clear_eval 3 (cleared 1 e)
  · simpa [result] using hanswer
  · simpa [result, cleared, StackRoutines.clearStacks] using hsource
  · simp [result, cleared, StackRoutines.clearStacks]
  · simpa [result, cleared, StackRoutines.clearStacks] using hquery
  · simp [result]
  · simpa [result, cleared, StackRoutines.clearStacks, htmp] using htemp
  · simpa [result] using htag
  · simpa [result] using hpresent


theorem callback_contract (query : List Bool) :
    RecordPrograms.CallbackContract ports callback (fun bits => decide (bits = query))
      (perRecordCost query) (invariant query) := by
  intro bits tail base hbase
  rcases hbase with ⟨hquery, hcopy, htmp⟩
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  have hd0 : d.stacks 0 = tail := by simp [d, RecordPrograms.state ]
  have hd1 : d.stacks 1 = bits.reverse := by simp [d, RecordPrograms.state ]
  have hd2 : d.stacks 2 = query.reverse := by simp [d, RecordPrograms.state, hquery]
  have hd3 : d.stacks 3 = [] := by simp [d, RecordPrograms.state, hcopy]
  have hd4 : d.stacks 4 = [] := by simp [d, RecordPrograms.state, htmp]
  have hd5 : d.regs 5 = false := by simp [d, RecordPrograms.state ]
  have hd6 : d.regs 6 = true := by simp [d, RecordPrograms.state ]
  obtain ⟨n, hn, e, he, ha, hs, hp, hq, hc, ht, hv, hpr⟩ := callback_eval d hd3 hd4
  have heq : e.regs 4 = decide (bits = query) := by simpa [hd1, hd2] using ha
  have es : e.stacks 0 = tail := hs.trans hd0
  have ev : e.regs 5 = false := hv.trans hd5
  have epr : e.regs 6 = true := hpr.trans hd6
  have eState : RecordPrograms.state ports e false true (decide (bits = query)) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ ev epr heq es hp
  refine ⟨n, e, ?_, ⟨hq.trans hd2, hc, ht⟩, ?_⟩
  · simpa [perRecordCost, hd1, hd2] using hn
  · rw [eState]
    exact he

/-- Coarse polynomial bound for the iterator's complete per-record budget. -/
theorem budget_le (query : List Bool) (records : List (List Bool)) :
    3 + RecordPrograms.budget (perRecordCost query) records ≤
      (20 * query.length + 30) * (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]
  | cons bits rest ih =>
    have hstep : 6 * bits.length + perRecordCost query bits + 7 ≤
        (20 * query.length + 30) * (2 * bits.length + 2) := by
      simp only [perRecordCost, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    simp only [RecordPrograms.budget, Encoding.length_encodeList_cons, id_eq]
    calc
      3 + (6 * bits.length + perRecordCost query bits + 7 +
          RecordPrograms.budget (perRecordCost query) rest)
          = (6 * bits.length + perRecordCost query bits + 7) +
              (3 + RecordPrograms.budget (perRecordCost query) rest) := by omega
      _ ≤ (20 * query.length + 30) * (2 * bits.length + 2) +
          (20 * query.length + 30) * (Encoding.encodeList id rest).length :=
        Nat.add_le_add hstep ih
      _ = (20 * query.length + 30) *
          (2 * bits.length + 2 + (Encoding.encodeList id rest).length) := by
        simp [Nat.mul_add, Nat.add_assoc]


theorem any_eq_membership (query : List Bool) (records : List (List Bool)) :
    records.any (fun bits => decide (bits = query)) = decide (query ∈ records) := by
  induction records with
  | nil => simp
  | cons bits rest ih =>
      rw [List.any_cons, ih]
      simp [eq_comm]

theorem emit_eval (base : Data) (answer : Bool) (source : List Bool) :
    Eval (RecordPrograms.atom (.push 1 4)) 1
      (RecordPrograms.state ports base false true answer source [])
      (RecordPrograms.state ports base false true answer source [answer]) := by
  have h : (StructuredProgram.Atom.push (r := 7) (s := 5) 1 4).eval
      (RecordPrograms.state ports base false true answer source []) =
      RecordPrograms.state ports base false true answer source [answer] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state ]
  rw [← h]
  exact .base (.atom _ _)

theorem membership_eval (query : List Bool) (records : List (List Bool))
    (suffix : List Bool) (base : Data) (valid : invariant query base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data), n ≤ 4 + RecordPrograms.budget (perRecordCost query) records ∧
      invariant query next ∧
      Eval membership n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id records ++ suffix) [])
        (RecordPrograms.state ports next false true (decide (query ∈ records))
          (RecordPrograms.unread (fun bits => decide (bits = query)) records suffix)
          [decide (query ∈ records)]) := by
  obtain ⟨n, next, hn, hnext, he⟩ := RecordPrograms.iterate_run ports callback
    (fun bits => decide (bits = query)) (perRecordCost query) (invariant query)
    (callback_contract query) records suffix base valid v pr f
  rw [any_eq_membership] at he
  exact ⟨n + 1, next, by omega, hnext, Eval.seq he (emit_eval _ _ _)⟩

theorem membership_runsIn (query : List Bool) (records : List (List Bool))
    (suffix : List Bool) (base : Data) (valid : invariant query base) (v pr f : Bool) :
    ∃ next : Data, invariant query next ∧
      RunsIn membershipProgram
        ((20 * query.length + 30) * (Encoding.encodeList id records).length + 2)
        ((RecordPrograms.state ports base v pr f
          (Encoding.encodeList id records ++ suffix) []).withPC (some membershipProgram.entry))
        ((RecordPrograms.state ports next false true (decide (query ∈ records))
          (RecordPrograms.unread (fun bits => decide (bits = query)) records suffix)
          [decide (query ∈ records)]).withPC none) := by
  obtain ⟨n, next, hn, hnext, he⟩ := membership_eval query records suffix base valid v pr f
  refine ⟨next, hnext, n + 1, ?_, compiled_halt_trace he 0 1⟩
  have hbudget := budget_le query records
  omega


end SubexponentialSAT.ExecCNFMembership

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFSubset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded clause subset testing

The fixed program uses ten Boolean registers and eight Boolean stacks. The
source clause is scanned destructively on stack 0. Stack 2 preserves the entire
encoded target clause. All comparisons use the proved encoded membership
program, after a real preserving copy of the target.
-/
namespace SubexponentialSAT.ExecCNFSubset
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem copyTarget_eval (d : Data) (htmp : d.stacks 7 = []) :
    Eval copyTarget (7 * (d.stacks 2).length + 5) d (copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 10) (s := 8)
    2 3 7 0 1 (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp
  have hh : step copyTargetProgram
      (StackRoutines.copyResult 7 2 3 0 1 d.regs d.stacks) =
      some ((copied d).withPC none) := by
    simp [step, StackRoutines.copyResult, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  simpa [copyTargetProgram, copied, StructuredProgram.State.withPC, Nat.add_assoc] using
    h.trans (.cons hh (.refl _))

theorem clear_eval (port : Fin 8) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace (r := 10) (s := 8) port 0 1 d.regs d.stacks
  have hh : step (clearProgram port)
      (StackRoutines.clearResult 2 port 0 1 d.regs d.stacks) =
      some ((cleared port d).withPC none) := by
    simp [step, StackRoutines.clearResult, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  simpa [clearProgram, cleared, StructuredProgram.State.withPC, Nat.add_assoc] using
    h.trans (.cons hh (.refl _))

theorem memberReg_injective : Function.Injective memberReg := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun i : Fin 10 => i.val) h

theorem memberStack_injective : Function.Injective memberStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [memberStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stkValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem unread_length_le (test : List Bool → Bool) (records : List (List Bool)) :
    (RecordPrograms.unread test records []).length ≤ (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp [RecordPrograms.unread, Encoding.encodeList]
  | cons x xs ih =>
    cases h : test x <;>
      simp [RecordPrograms.unread, h, Encoding.length_encodeList_cons] ; omega

/-- The real membership program lifted into the subset caller. Only its assigned
ports change; its output bit and residual sizes are explicit. -/
theorem memberCall_eval (query : List Bool) (records : List (List Bool)) (d : Data)
    (hsrc : d.stacks 3 = Encoding.encodeList id records)
    (hquery : d.stacks 1 = query.reverse) (hout : d.stacks 4 = [])
    (hcopy : d.stacks 5 = []) (htmp : d.stacks 6 = []) :
    ∃ n ≤ (20 * query.length + 30) * (Encoding.encodeList id records).length + 2,
      ∃ e : Data, Eval memberCall n d e ∧
      e.regs 4 = decide (query ∈ records) ∧
      (e.stacks 3).length ≤ (Encoding.encodeList id records).length ∧
      e.stacks 4 = [decide (query ∈ records)] ∧ e.stacks 1 = query.reverse ∧
      e.stacks 5 = [] ∧ e.stacks 6 = [] ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 2 = d.stacks 2 ∧ e.stacks 7 = d.stacks 7 ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a : State 7 5 := ⟨d.regs ∘ memberReg, d.stacks ∘ memberStack⟩
  have hvalid : ExecCNFMembership.invariant query a := by
    exact ⟨hquery, hcopy, htmp⟩
  have hstart : RecordPrograms.state ExecCNFMembership.ports a
      (a.regs 5) (a.regs 6) (a.regs 4) (Encoding.encodeList id records ++ []) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [a, memberStack] using hsrc
    · exact hout
  obtain ⟨next, hnext, n, hn, ht⟩ := ExecCNFMembership.membership_runsIn
    query records [] a hvalid (a.regs 5) (a.regs 6) (a.regs 4)
  rw [hstart] at ht
  let b := RecordPrograms.state ExecCNFMembership.ports next false true
    (decide (query ∈ records)) (RecordPrograms.unread (fun bits => decide (bits = query)) records [])
    [decide (query ∈ records)]
  have heval := eval_call_lifted ExecCNFMembership.membershipProgram memberReg memberStack d
    memberReg_injective memberStack_injective ht
  have hea : embedState memberReg memberStack d a = d :=
    embed_restricted _ _ memberReg_injective memberStack_injective d
  rw [hea] at heval
  let e := embedState memberReg memberStack d b
  have hstack (i : Fin 5) : e.stacks (memberStack i) = b.stacks i :=
    embedState_stack _ _ _ _ memberStack_injective i
  have hreg (i : Fin 7) : e.regs (memberReg i) = b.regs i :=
    embedState_register _ _ _ _ memberReg_injective i
  refine ⟨n, hn, e, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e.regs (memberReg 4) = _
    rw [hreg]
    simp [b, RecordPrograms.state ]
  · change (e.stacks (memberStack 0)).length ≤ _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using
      unread_length_le (fun bits => decide (bits = query)) records
  · change e.stacks (memberStack 1) = _
    rw [hstack]
    simp [b, RecordPrograms.state ]
  · change e.stacks (memberStack 2) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.1
  · change e.stacks (memberStack 3) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.2.1
  · change e.stacks (memberStack 4) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.2.2
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem mark_eval (d : Data) :
    Eval (RecordPrograms.atom (.bnot 9 4)) 1 d (mark d) := by
  have h : (StructuredProgram.Atom.bnot (r := 10) (s := 8) 9 4).eval d = mark d := by
    rfl
  rw [← h]
  exact .base (.atom _ _)

theorem callback_eval (query : List Bool) (records : List (List Bool)) (d : Data)
    (hquery : d.stacks 1 = query.reverse) (valid : invariant records d) :
    ∃ n ≤ perRecordCost records query, ∃ e : Data,
      Eval callback n d e ∧ invariant records e ∧
      e.regs 9 = !decide (query ∈ records) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 := by
  rcases valid with ⟨htarget, hsource, hout, hcopy, htemp, hcopyTemp⟩
  have hsrc : (copied d).stacks 3 = Encoding.encodeList id records := by
    simp [ StackRoutines.copyStacks, htarget, hsource]
  have hq : (copied d).stacks 1 = query.reverse := by
    simpa [copied, StackRoutines.copyStacks] using hquery
  have ho : (copied d).stacks 4 = [] := by
    simpa [copied, StackRoutines.copyStacks] using hout
  have hc : (copied d).stacks 5 = [] := by
    simpa [copied, StackRoutines.copyStacks] using hcopy
  have ht : (copied d).stacks 6 = [] := by
    simpa [copied, StackRoutines.copyStacks] using htemp
  obtain ⟨n, hn, e, he, ha, hs, hp, hq, hc, ht, hzero, htwo, hseven, hr7, hr8, hr9⟩ :=
    memberCall_eval query records (copied d) hsrc hq ho hc ht
  let result := cleared 1 (cleared 4 (cleared 3 (mark e)))
  let steps := (7 * (d.stacks 2).length + 5) +
    (n + (1 + ((2 * (e.stacks 3).length + 3) +
      ((2 * (e.stacks 4).length + 3) + (2 * (e.stacks 1).length + 3)))))
  refine ⟨steps, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [steps, perRecordCost]
    rw [htarget, hp, hq]
    simp only [List.length_cons, List.length_nil, List.length_reverse]
    nlinarith
  · apply Eval.seq (copyTarget_eval d hcopyTemp)
    apply Eval.seq he
    apply Eval.seq (mark_eval e)
    apply Eval.seq (clear_eval 3 (mark e))
    apply Eval.seq (clear_eval 4 (cleared 3 (mark e)))
    simpa [result, cleared, StackRoutines.clearStacks, mark] using
      clear_eval 1 (cleared 4 (cleared 3 (mark e)))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
        StackRoutines.copyStacks, htarget] using htwo
    · simp [result, StackRoutines.clearStacks ]
    · simp [result, StackRoutines.clearStacks ]
    · simpa [result, cleared, StackRoutines.clearStacks, mark] using hc
    · simpa [result, cleared, StackRoutines.clearStacks, mark] using ht
    · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
        StackRoutines.copyStacks, hcopyTemp] using hseven
  · simp [result, readRegs, ha]
  · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
      StackRoutines.copyStacks] using hzero
  · simp [result, StackRoutines.clearStacks]
  · simpa [result, cleared, readRegs, mark, copied] using hr7
  · simpa [result, cleared, readRegs, mark, copied] using hr8

theorem callback_contract (records : List (List Bool)) :
    RecordPrograms.CallbackContract ports callback (fun bits => !decide (bits ∈ records))
      (perRecordCost records) (invariant records) := by
  intro bits tail base hbase
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  have hd0 : d.stacks 0 = tail := by simp [d, RecordPrograms.state, ports]
  have hd1 : d.stacks 1 = bits.reverse := by simp [d, RecordPrograms.state, ports]
  have hd7 : d.regs 7 = false := by simp [d, RecordPrograms.state, ports]
  have hd8 : d.regs 8 = true := by simp [d, RecordPrograms.state, ports]
  have hv : invariant records d := by
    simpa [invariant, d, RecordPrograms.state, ports] using hbase
  obtain ⟨n, hn, e, he, hv, ha, hs, hp, h7, h8⟩ := callback_eval bits records d hd1 hv
  have eState : RecordPrograms.state ports e false true (!decide (bits ∈ records)) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ (h7.trans hd7) (h8.trans hd8)
      ha (hs.trans hd0) hp
  refine ⟨n, e, hn, hv, ?_⟩
  rw [eState]
  exact he

theorem contains_eq_decide (bits : List Bool) (records : List (List Bool)) :
    ExecCNF.contains bits records = decide (bits ∈ records) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem not_any_missing (source target : List (List Bool)) :
    (!(source.any (fun bits => !decide (bits ∈ target)))) = ExecCNF.subset source target := by
  induction source with
  | nil => rfl
  | cons bits rest ih =>
    simp only [List.any_cons, Bool.not_or, Bool.not_not, ExecCNF.subset,
      contains_eq_decide, ih]

theorem finish_eval (base : Data) (missing : Bool) (source : List Bool) :
    Eval finish 2 (RecordPrograms.state ports base false true missing source [])
      (RecordPrograms.state ports base false true (!missing) source [!missing]) := by
  have h1 : (StructuredProgram.Atom.bnot (r := 10) (s := 8) 9 9).eval
      (RecordPrograms.state ports base false true missing source []) =
      RecordPrograms.state ports base false true (!missing) source [] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state, ports]
  have h2 : (StructuredProgram.Atom.push (r := 10) (s := 8) 1 9).eval
      (RecordPrograms.state ports base false true (!missing) source []) =
      RecordPrograms.state ports base false true (!missing) source [!missing] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state, ports]
  have he1 : Eval (RecordPrograms.atom (.bnot 9 9)) 1
      (RecordPrograms.state ports base false true missing source [])
      (RecordPrograms.state ports base false true (!missing) source []) := by
    rw [← h1]
    exact .base (.atom _ _)
  have he2 : Eval (RecordPrograms.atom (.push 1 9)) 1
      (RecordPrograms.state ports base false true (!missing) source [])
      (RecordPrograms.state ports base false true (!missing) source [!missing]) := by
    rw [← h2]
    exact .base (.atom _ _)
  exact Eval.seq he1 he2

theorem subset_eval (source target : List (List Bool)) (suffix : List Bool)
    (base : Data) (valid : invariant target base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data),
      n ≤ 5 + RecordPrograms.budget (perRecordCost target) source ∧
      invariant target next ∧
      Eval subset n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id source ++ suffix) [])
        (RecordPrograms.state ports next false true (ExecCNF.subset source target)
          (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
          [ExecCNF.subset source target]) := by
  obtain ⟨n, next, hn, hnext, he⟩ := RecordPrograms.iterate_run ports callback
    (fun bits => !decide (bits ∈ target)) (perRecordCost target) (invariant target)
    (callback_contract target) source suffix base valid v pr f
  have hf := finish_eval next (source.any (fun bits => !decide (bits ∈ target)))
    (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
  rw [not_any_missing] at hf
  exact ⟨n + 2, next, by omega, hnext, Eval.seq he hf⟩

/-- The bound accounts for every parsed bit, target copy, membership scan,
cleanup instruction, and loop test in the fixed subset program. -/
theorem budget_le (source target : List (List Bool)) :
    3 + RecordPrograms.budget (perRecordCost target) source ≤
      64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length := by
  induction source with
  | nil => simp only [RecordPrograms.budget, Encoding.encodeList, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.add_zero, Nat.mul_one]; omega
  | cons bits rest ih =>
    have hstep : 6 * bits.length + perRecordCost target bits + 7 ≤
        64 * ((Encoding.encodeList id target).length + 1) * (2 * bits.length + 2) := by
      dsimp [perRecordCost]
      nlinarith
    simp only [RecordPrograms.budget, Encoding.length_encodeList_cons, id_eq]
    calc
      3 + (6 * bits.length + perRecordCost target bits + 7 +
          RecordPrograms.budget (perRecordCost target) rest)
          = (6 * bits.length + perRecordCost target bits + 7) +
              (3 + RecordPrograms.budget (perRecordCost target) rest) := by omega
      _ ≤ 64 * ((Encoding.encodeList id target).length + 1) * (2 * bits.length + 2) +
          64 * ((Encoding.encodeList id target).length + 1) *
            (Encoding.encodeList id rest).length := Nat.add_le_add hstep ih
      _ = _ := by ring

theorem subset_runsIn (source target : List (List Bool)) (suffix : List Bool)
    (base : Data) (valid : invariant target base) (v pr f : Bool) :
    ∃ next : Data, invariant target next ∧
      RunsIn subsetProgram
        (64 * ((Encoding.encodeList id target).length + 1) *
          (Encoding.encodeList id source).length + 3)
        ((RecordPrograms.state ports base v pr f
          (Encoding.encodeList id source ++ suffix) []).withPC (some subsetProgram.entry))
        ((RecordPrograms.state ports next false true (ExecCNF.subset source target)
          (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
          [ExecCNF.subset source target]).withPC none) := by
  obtain ⟨n, next, hn, hnext, he⟩ := subset_eval source target suffix base valid v pr f
  refine ⟨next, hnext, n + 1, ?_, compiled_halt_trace he 0 1⟩
  have hb := budget_le source target
  omega

theorem subset_call (source target : List (List Bool)) (d : Data)
    (hsource : d.stacks 0 = Encoding.encodeList id source) (hout : d.stacks 1 = [])
    (valid : invariant target d) :
    ∃ n ≤ 64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length + 3, ∃ e : Data,
      Eval (.call subsetProgram) n d e ∧ invariant target e ∧
      e.regs 9 = ExecCNF.subset source target ∧
      e.stacks 1 = [ExecCNF.subset source target] ∧
      (e.stacks 0).length ≤ (Encoding.encodeList id source).length := by
  obtain ⟨next, hnxt, n, hn, ht⟩ := subset_runsIn source target [] d valid
    (d.regs 7) (d.regs 8) (d.regs 9)
  have hs : RecordPrograms.state ports d (d.regs 7) (d.regs 8) (d.regs 9)
      (Encoding.encodeList id source ++ []) [] = d := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [ports] using hsource
    · exact hout
  rw [hs] at ht
  refine ⟨n, hn, _, Eval.call subsetProgram ht, ?_, ?_, ?_, ?_⟩
  · simpa [invariant, RecordPrograms.state, ports] using hnxt
  · simp [RecordPrograms.state, ports]
  · simp [RecordPrograms.state, ports]
  · simpa [RecordPrograms.state, ports] using
      unread_length_le (fun bits => !decide (bits ∈ target)) source

end SubexponentialSAT.ExecCNFSubset

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationsProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving encoded clause relations

Two invocations of the concrete subset tester compute equivalence and strict
inclusion. The original encoded clauses occupy stacks 8 and 9 throughout;
stacks 0 through 7 are empty workspace at both boundaries. Registers 10 and
11 return equivalence and strict inclusion, respectively.
-/

namespace SubexponentialSAT.ExecClauseRelationsProgram

open BitProgram StructuredCalls

theorem regPort_injective : Function.Injective regPort := Fin.castAdd_injective 10 2
theorem stackPort_injective : Function.Injective stackPort := Fin.castAdd_injective 8 2

private theorem embed_restrict (d : Data) :
    embedState regPort stackPort d (restrict d) = d := by
  cases d with
  | mk regs stk =>
    unfold embedState restrict
    congr 1
    · funext i
      by_cases h : ∃ j, regPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact regPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stackPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact stackPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

/-- The subset routine has an actual trace. Its lifted call preserves the two
original clauses and the caller's two saved Boolean flags. -/
theorem subset_eval (source target : List (List Bool)) (d : Data)
    (hs : d.stacks 0 = Encoding.encodeList id source) (ho : d.stacks 1 = [])
    (hv : ExecCNFSubset.invariant target (restrict d)) :
    ∃ n ≤ 64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length + 3, ∃ e : Data,
      Eval (.call subsetProgram) n d e ∧
      ExecCNFSubset.invariant target (restrict e) ∧
      e.regs 9 = ExecCNF.subset source target ∧
      e.stacks 1 = [ExecCNF.subset source target] ∧
      (e.stacks 0).length ≤ (Encoding.encodeList id source).length ∧
      (∀ i : Fin 2, e.stacks (original i) = d.stacks (original i)) ∧
      e.regs 10 = d.regs 10 ∧ e.regs 11 = d.regs 11 := by
  obtain ⟨n, hn, b, he, hb, hr, hout, hlen⟩ :=
    ExecCNFSubset.subset_call source target (restrict d) hs ho hv
  have ht : Trace ExecCNFSubset.subsetProgram n
      ((restrict d).withPC (some ExecCNFSubset.subsetProgram.entry)) (b.withPC none) := by
    cases he with
    | call _ h => exact h
  have heval := eval_call_lifted ExecCNFSubset.subsetProgram regPort stackPort d
    regPort_injective stackPort_injective ht
  rw [embed_restrict] at heval
  let e := embedState regPort stackPort d b
  have hstack (i : Fin 8) : e.stacks (stackPort i) = b.stacks i :=
    embedState_stack _ _ _ _ stackPort_injective i
  have hreg (i : Fin 10) : e.regs (regPort i) = b.regs i :=
    embedState_register _ _ _ _ regPort_injective i
  have hre : restrict e = b := by
    cases b
    unfold restrict
    congr 1
    · funext i; exact hreg i
    · funext i; exact hstack i
  refine ⟨n, hn, e, heval, hre.symm ▸ hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hreg 9).trans hr
  · exact (hstack 1).trans hout
  · exact (congrArg List.length (hstack 0)).trans_le hlen
  · intro i
    apply embedState_stack_frame
    fin_cases i <;> decide
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem copy_eval (src dst : Fin 10) (d : Data)
    (hsd : src ≠ dst) (hst : src ≠ 7) (htd : (7 : Fin 10) ≠ dst)
    (htmp : d.stacks 7 = []) :
    Eval (copy src dst) (7 * (d.stacks src).length + 5) d (copied src dst d) := by
  have h := StackRoutines.copyProgram_trace src dst 7 (0 : Fin 12) 1
    hsd hst htd (by decide) d.regs d.stacks htmp
  have hh := StackRoutines.halt_after_trace _ h 7 rfl rfl
  apply Eval.call
  simpa [copied, StackRoutines.copyResult, StructuredProgram.State.withPC,
    StackRoutines.copyProgram, Nat.add_assoc] using hh

theorem clear_eval (port : Fin 10) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace port (0 : Fin 12) 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 2 rfl rfl
  apply Eval.call
  simpa [cleared, StackRoutines.clearResult, StructuredProgram.State.withPC,
    StackRoutines.clearProgram, Nat.add_assoc] using hh

/-- A complete directional comparison restores all workspace, so the same
fixed routine can be invoked with the clause ports interchanged. -/
theorem compare_eval (source target : List (List Bool)) (i j : Fin 2) (d : Data)
    (hs : d.stacks (original i) = Encoding.encodeList id source)
    (ht : d.stacks (original j) = Encoding.encodeList id target) (hc : clean d) :
    ∃ n ≤ compareBound source target, ∃ e : Data,
      Eval (compare i j) n d e ∧ clean e ∧
      e.regs 9 = ExecCNF.subset source target ∧
      (∀ k : Fin 2, e.stacks (original k) = d.stacks (original k)) ∧
      e.regs 10 = d.regs 10 ∧ e.regs 11 = d.regs 11 := by
  have hi0 : original i ≠ 0 := by fin_cases i <;> decide
  have hi7 : original i ≠ 7 := by fin_cases i <;> decide
  have hj2 : original j ≠ 2 := by fin_cases j <;> decide
  have hj7 : original j ≠ 7 := by fin_cases j <;> decide
  have hj0 : original j ≠ 0 := by fin_cases j <;> decide
  let a := copied (original i) 0 d
  let b := copied (original j) 2 a
  have hc0 : d.stacks 0 = [] := hc 0
  have hc1 : d.stacks 1 = [] := hc 1
  have hc2 : d.stacks 2 = [] := hc 2
  have hc7 : d.stacks 7 = [] := hc 7
  have ha7 : a.stacks 7 = [] := by simpa [a, copied, StackRoutines.copyStacks] using hc7
  have haj : a.stacks (original j) = Encoding.encodeList id target := by
    simpa [a, copied, StackRoutines.copyStacks, hj0] using ht
  have hb0 : b.stacks 0 = Encoding.encodeList id source := by
    simp [b, a, copied, StackRoutines.copyStacks, hs, hc0]
  have hb1 : b.stacks 1 = [] := by
    simpa [b, a, copied, StackRoutines.copyStacks] using hc1
  have hbv : ExecCNFSubset.invariant target (restrict b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [restrict, stackPort, b, a, copied, StackRoutines.copyStacks, hj0, ht, hc2]
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 3
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 4
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 5
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 6
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 7
  obtain ⟨m, hm, e, he, hv, hr, hout, hlen, hframe, h10, h11⟩ :=
    subset_eval source target b hb0 hb1 hbv
  let result := cleared 2 (cleared 1 (cleared 0 e))
  let count := (7 * (d.stacks (original i)).length + 5) +
    ((7 * (a.stacks (original j)).length + 5) +
      (m + ((2 * (e.stacks 0).length + 3) +
        ((2 * (e.stacks 1).length + 3) + (2 * (e.stacks 2).length + 3)))))
  have he2 : e.stacks 2 = Encoding.encodeList id target := hv.1
  refine ⟨count, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [count, compareBound]
    rw [hs, haj, hout, he2]
    simp only [List.length_cons, List.length_nil]
    nlinarith
  · apply Eval.seq (copy_eval _ _ d hi0 hi7 (by decide) hc7)
    apply Eval.seq (copy_eval _ _ a hj2 hj7 (by decide) ha7)
    apply Eval.seq he
    apply Eval.seq (clear_eval 0 e)
    apply Eval.seq (clear_eval 1 (cleared 0 e))
    simpa [result, cleared, StackRoutines.clearStacks] using
      clear_eval 2 (cleared 1 (cleared 0 e))
  · intro k
    fin_cases k
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.2.2
  · simpa [result, cleared, readRegs] using hr
  · intro k
    have hk0 : original k ≠ 0 := by fin_cases k <;> decide
    have hk1 : original k ≠ 1 := by fin_cases k <;> decide
    have hk2 : original k ≠ 2 := by fin_cases k <;> decide
    simpa [result, cleared, StackRoutines.clearStacks, b, a, copied,
      StackRoutines.copyStacks, hk0, hk1, hk2] using hframe k
  · simpa [result, cleared, readRegs, b, a, copied] using h10
  · simpa [result, cleared, readRegs, b, a, copied] using h11

theorem save_eval (d : Data) : Eval save 1 d (saved d) :=
  .base (.atom _ _)

theorem combine_eval (d : Data) : Eval combine 3 d (combined d) :=
  .seq (.base (.atom _ _)) (.seq (.base (.atom _ _)) (.base (.atom _ _)))

/-- The same execution also exposes the reverse-inclusion failure bit, used
to reject a proposed core that is not contained in a candidate clause. -/
theorem command_eval_all (source target : List (List Bool)) (d : Data)
    (hs : d.stacks 8 = Encoding.encodeList id source)
    (ht : d.stacks 9 = Encoding.encodeList id target) (hc : clean d) :
    ∃ n, n + 1 ≤ bound source target ∧ ∃ e : Data,
      Eval command n d e ∧ clean e ∧
      e.regs 10 = ExecCNF.equivalent source target ∧
      e.regs 11 = ExecCNF.strictSubset source target ∧
      (∀ i : Fin 2, e.stacks (original i) = d.stacks (original i)) ∧
      e.regs 9 = !(ExecCNF.subset target source) := by
  obtain ⟨n, hn, e, he, hclean, hforward, hframe, h10, h11⟩ :=
    compare_eval source target 0 1 d hs ht hc
  have hs' : (saved e).stacks (original 1) = Encoding.encodeList id target :=
    (hframe 1).trans ht
  have ht' : (saved e).stacks (original 0) = Encoding.encodeList id source :=
    (hframe 0).trans hs
  obtain ⟨m, hm, f, hf, hclean', hbackward, hframe', h10', h11'⟩ :=
    compare_eval target source 1 0 (saved e) hs' ht' hclean
  have hremember : f.regs 11 = ExecCNF.subset source target := by
    simpa [saved, hforward] using h11'
  refine ⟨n + (1 + (m + 3)), ?_, combined f,
    Eval.seq he (Eval.seq (save_eval e) (Eval.seq hf (combine_eval f))), ?_, ?_, ?_, ?_, ?_⟩
  · have hle : n + (1 + (m + 3)) + 1 ≤
        compareBound source target + compareBound target source + 5 := by omega
    calc
      n + (1 + (m + 3)) + 1 ≤
          compareBound source target + compareBound target source + 5 := hle
      _ ≤ bound source target := by
        dsimp [bound, compareBound]
        ring_nf
        omega
  · exact hclean'
  · simp [hremember, hbackward, ExecCNF.equivalent]
  · simp [hremember, hbackward, ExecCNF.strictSubset]
  · intro i
    exact (hframe' i).trans (hframe i)
  · simp [hbackward]

theorem program_runsIn_all (source target : List (List Bool)) (d : Data)
    (hs : d.stacks 8 = Encoding.encodeList id source)
    (ht : d.stacks 9 = Encoding.encodeList id target) (hc : clean d) :
    ∃ e : Data, RunsIn program (bound source target)
      (d.withPC (some program.entry)) (e.withPC none) ∧ clean e ∧
      e.regs 10 = ExecCNF.equivalent source target ∧
      e.regs 11 = ExecCNF.strictSubset source target ∧
      (∀ i : Fin 2, e.stacks (original i) = d.stacks (original i)) ∧
      e.regs 9 = !(ExecCNF.subset target source) := by
  obtain ⟨n, hn, e, he, hclean, heq, hstrict, hframe, hreverse⟩ :=
    command_eval_all source target d hs ht hc
  exact ⟨e, ⟨n + 1, hn, compiled_halt_trace he 8 0⟩, hclean, heq, hstrict, hframe, hreverse⟩

theorem encodeList_id_map {α : Type*} (enc : α → List Bool) (xs : List α) :
    Encoding.encodeList id (xs.map enc) = Encoding.encodeList enc xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Encoding.encodeList, ih]

end SubexponentialSAT.ExecClauseRelationsProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_BinaryCompareProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Minimal actual binary comparison, extracted from SubexpGuardProgram.
Only the concrete Boolean borrow operation and fixed comparison machine are retained.
The source map and hashes are recorded in verification/counting-draft/worker04/extraction.json. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram

open OAI.Algorithms.SubexponentialSAT.BitProgram OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

namespace Compare

/-- The final borrow is the strict comparison, even for unequal word lengths. -/
theorem carry_iff (xs ys : List Bool) (c : Bool) :
    carry c xs ys = true ↔ BinaryArithmetic.toNat xs < BinaryArithmetic.toNat ys + bitVal c := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [carry, bitVal]
    | cons b ys ih =>
      rw [carry, ih]
      cases b <;> cases c <;>
        simp [borrowBit, bitVal, BinaryArithmetic.toNat]
  | cons a xs ih =>
    cases ys with
    | nil =>
      rw [carry, ih]
      cases a <;> cases c <;>
        simp [borrowBit, bitVal, BinaryArithmetic.toNat]
    | cons b ys =>
      rw [carry, ih]
      cases a <;> cases b <;> cases c <;>
        simp [borrowBit, bitVal, BinaryArithmetic.toNat] <;> omega

private theorem update_left (xs ys zs : List Bool) :
    Function.update (operandStacks xs ys) 0 zs = operandStacks zs ys := by
  funext i
  fin_cases i <;> simp [operandStacks]

private theorem update_right (xs ys zs : List Bool) :
    Function.update (operandStacks xs ys) 1 zs = operandStacks xs zs := by
  funext i
  fin_cases i <;> simp [operandStacks]

theorem roundRegs_borrow (regs : Fin 8 → Bool) (a b : Option Bool) :
    roundRegs regs a b 0 = borrowBit (a.getD false) (b.getD false) (regs 0) := by
  simp only [roundRegs, Function.update_self]
  cases ha : a.getD false <;> cases hb : b.getD false <;> cases hc : regs 0 <;>
    simp [borrowBit]

private theorem round_nil_cons (regs : Fin 8 → Bool) (b : Bool) (ys : List Bool) :
    Trace program 10 (cfg (some 1) regs [] (b :: ys))
      (cfg (some 1) (roundRegs regs none (some b)) [] ys) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, execInstr, cfg,
    read, roundRegs, readRegs, update_left, update_right, Function.update_apply]

private theorem round_cons_nil (regs : Fin 8 → Bool) (a : Bool) (xs : List Bool) :
    Trace program 10 (cfg (some 1) regs (a :: xs) [])
      (cfg (some 1) (roundRegs regs (some a) none) xs []) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, execInstr, cfg,
    read, roundRegs, readRegs, update_left, update_right, Function.update_apply]

private theorem round_cons_cons (regs : Fin 8 → Bool) (a b : Bool) (xs ys : List Bool) :
    Trace program 10 (cfg (some 1) regs (a :: xs) (b :: ys))
      (cfg (some 1) (roundRegs regs (some a) (some b)) xs ys) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, execInstr, cfg,
    read, roundRegs, readRegs, update_left, update_right, Function.update_apply]

/-- A concrete nonterminal round, including its branch instruction. -/
theorem round_trace (regs : Fin 8 → Bool) (xs ys : List Bool)
    (hne : xs ≠ [] ∨ ys ≠ []) :
    Trace program 10 (cfg (some 1) regs xs ys)
      (cfg (some 1) (roundRegs regs xs.head? ys.head?) xs.tail ys.tail) := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at hne
    | cons b ys => exact round_nil_cons regs b ys
  | cons a xs =>
    cases ys with
    | nil => exact round_cons_nil regs a xs
    | cons b ys => exact round_cons_cons regs a b xs ys

theorem exit_trace (regs : Fin 8 → Bool) :
    Trace program 5 (cfg (some 1) regs [] []) (cfg none (exitRegs regs) [] []) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, execInstr, cfg,
    read, exitRegs, readRegs, update_left, update_right,
    Function.update_apply]

/-- Exact instruction count for the data-dependent loop. -/
theorem loop_trace (regs : Fin 8 → Bool) (xs ys : List Bool) :
    ∃ rf : Fin 8 → Bool,
      Trace program (10 * max xs.length ys.length + 5)
        (cfg (some 1) regs xs ys) (cfg none rf [] []) ∧
      rf 0 = carry (regs 0) xs ys := by
  induction xs generalizing ys regs with
  | nil =>
    induction ys generalizing regs with
    | nil =>
      exact ⟨exitRegs regs, by simpa using exit_trace regs, by simp [carry]⟩
    | cons b ys ih =>
      obtain ⟨rf, hr, hb⟩ := ih (roundRegs regs none (some b))
      refine ⟨rf, ?_, ?_⟩
      · have h := (round_trace regs [] (b :: ys) (by simp)).trans hr
        simpa [cfg, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · simpa [carry, roundRegs_borrow] using hb
  | cons a xs ih =>
    cases ys with
    | nil =>
      obtain ⟨rf, hr, hb⟩ := ih (roundRegs regs (some a) none) []
      refine ⟨rf, ?_, ?_⟩
      · have h := (round_trace regs (a :: xs) [] (by simp)).trans hr
        simpa [cfg, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · simpa [carry, roundRegs_borrow] using hb
    | cons b ys =>
      obtain ⟨rf, hr, hb⟩ := ih (roundRegs regs (some a) (some b)) ys
      refine ⟨rf, ?_, ?_⟩
      · have h := (round_trace regs (a :: xs) (b :: ys) (by simp)).trans hr
        simpa [cfg, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · simpa [carry, roundRegs_borrow] using hb

/-- Complete comparator contract. Leading zero bits and unequal widths are allowed. -/
theorem run (regs : Fin 8 → Bool) (xs ys : List Bool) :
    ∃ rf : Fin 8 → Bool,
      Trace program (10 * max xs.length ys.length + 6)
        (cfg (some program.entry) regs xs ys) (cfg none rf [] []) ∧
      (rf 0 = true ↔ BinaryArithmetic.toNat xs < BinaryArithmetic.toNat ys) := by
  obtain ⟨rf, hr, hb⟩ := loop_trace (Function.update regs 0 false) xs ys
  refine ⟨rf, ?_, ?_⟩
  · have he : Trace program 1 (cfg (some program.entry) regs xs ys)
        (cfg (some 1) (Function.update regs 0 false) xs ys) := by
      exact .cons (by rfl) (.refl _)
    convert he.trans hr using 1
    all_goals try with_reducible_and_instances rfl
    omega
  · rw [hb]
    simpa only [Function.update_self, bitVal_false, Nat.add_zero] using carry_iff xs ys false

end Compare

open StructuredProgram

private theorem extend_restrict {α β γ : Type} (f : α → β) (hf : Function.Injective f)
    (g : β → γ) : Function.extend f (g ∘ f) g = g := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hb

private theorem embed_restrict {R S : ℕ} (register : Fin 8 → Fin R) (stack : Fin 2 → Fin S)
    (hr : Function.Injective register) (hs : Function.Injective stack) (a : State R S) :
    StructuredCalls.embedState register stack a (restrictState register stack a) = a := by
  unfold StructuredCalls.embedState restrictState
  change State.mk (Function.extend register (a.regs ∘ register) a.regs)
    (Function.extend stack (a.stacks ∘ stack) a.stacks) = a
  rw [extend_restrict register hr, extend_restrict stack hs]

private theorem pair_eta (f : Fin 2 → List Bool) : Compare.operandStacks (f 0) (f 1) = f := by
  funext i
  fin_cases i <;> rfl

/-- A measured comparison call on fixed injective ports, with every other
caller register and stack preserved. -/
theorem compare_call {R S : ℕ} (register : Fin 8 → Fin R) (stack : Fin 2 → Fin S)
    (hr : Function.Injective register) (hs : Function.Injective stack) (a : State R S) :
    ∃ b : State R S,
      StructuredCalls.Eval (.call (ProgramLinking.liftProgram Compare.program register stack))
        (10 * max (a.stacks (stack 0)).length (a.stacks (stack 1)).length + 6) a b ∧
      (b.regs (register 0) = true ↔
        BinaryArithmetic.toNat (a.stacks (stack 0)) <
          BinaryArithmetic.toNat (a.stacks (stack 1))) ∧
      (∀ i, (¬ ∃ j, register j = i) → b.regs i = a.regs i) ∧
      (∀ i, (¬ ∃ j, stack j = i) → b.stacks i = a.stacks i) ∧
      (∀ j, b.stacks (stack j) = []) := by
  obtain ⟨rf, hrun, hcmp⟩ := Compare.run (fun i => a.regs (register i))
    (a.stacks (stack 0)) (a.stacks (stack 1))
  have hstack := pair_eta (fun i => a.stacks (stack i))
  have hempty : Compare.operandStacks [] [] = (fun _ : Fin 2 => []) := by
    simpa using pair_eta (fun _ : Fin 2 => [])
  simp only [Compare.cfg, hstack, hempty] at hrun
  let localOut : State 8 2 := ⟨rf, fun _ => []⟩
  let b := StructuredCalls.embedState register stack a localOut
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · have h := StructuredCalls.eval_call_lifted Compare.program register stack a hr hs
      (a := restrictState register stack a) (b := localOut) hrun
    rw [embed_restrict register stack hr hs a] at h
    exact h
  · simpa only [b, StructuredCalls.embedState_register register stack a localOut hr,
      localOut] using hcmp
  · exact fun i hi => StructuredCalls.embedState_register_frame register stack a localOut i hi
  · exact fun i hi => StructuredCalls.embedState_stack_frame register stack a localOut i hi
  · exact fun j => StructuredCalls.embedState_stack register stack a localOut hs j


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete components of the sharp clause/core search from Appendix A.
The guard counts actual framed literals and executes the preserving subset tester.
The complete search and its polynomial resource bound are developed separately below. -/


namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram

open OAI.Algorithms.SubexponentialSAT.BitProgram OAI.Algorithms.SubexponentialSAT.StructuredCalls

theorem selectedRaw_subset {α : Type*} [DecidableEq α]
    (F : List (List α)) (c : ℕ) (H : List α) : selectedRaw F c H ⊆ F :=
  List.filter_sublist.subset

theorem selectedRaw_set {V : Type*} [DecidableEq V]
    (F : List (List (SAT.Literal V))) (c : ℕ) (H : List (SAT.Literal V))
    (hF : ∀ C ∈ F, C.Nodup) :
    ExecCNF.formulaSet (selectedRaw F c H) =
      DisjointBranch.selected (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) := by
  ext D
  simp only [ExecCNF.mem_formulaSet, DisjointBranch.mem_selected]
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨hCF, htest⟩ := List.mem_filter.mp hC
    obtain ⟨hc, hsub⟩ := Bool.and_eq_true_iff.mp htest
    have hcard := List.toFinset_card_of_nodup (hF C hCF)
    exact ⟨⟨C, hCF, rfl⟩, hcard.trans (of_decide_eq_true hc),
      (ExecCNF.subset_true H C).mp hsub⟩
  · rintro ⟨⟨C, hCF, rfl⟩, hc, hsub⟩
    refine ⟨C, List.mem_filter.mpr ⟨hCF, ?_⟩, rfl⟩
    apply Bool.and_eq_true_iff.mpr
    have hcard := List.toFinset_card_of_nodup (hF C hCF)
    exact ⟨decide_eq_true (hcard.symm.trans hc), (ExecCNF.subset_true H C).mpr hsub⟩

theorem selectedRaw_length {V : Type*} [DecidableEq V]
    (F : List (List (SAT.Literal V))) (c : ℕ) (H : List (SAT.Literal V))
    (hF : ∀ C ∈ F, C.Nodup) (hdistinct : (F.map ExecCNF.clauseSet).Nodup) :
    (selectedRaw F c H).length =
      SparsePriority.degree (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) := by
  have hn : ((selectedRaw F c H).map ExecCNF.clauseSet).Nodup :=
    (List.Sublist.map ExecCNF.clauseSet List.filter_sublist).nodup hdistinct
  have hc := List.toFinset_card_of_nodup hn
  change (ExecCNF.formulaSet (selectedRaw F c H)).card = _ at hc
  rw [selectedRaw_set F c H hF, List.length_map] at hc
  exact hc.symm

theorem masked_sublist {α : Type*} (mask : List Bool) (C : List α) :
    (masked mask C).Sublist C := by
  induction C generalizing mask with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [masked]
    split
    · exact .cons_cons x (ih mask.tail)
    · exact .cons x (ih mask.tail)

theorem masked_membership {α : Type*} [DecidableEq α] (C : List α) (H : Finset α)
    (suffix : List Bool) :
    masked (C.map (fun x => decide (x ∈ H)) ++ suffix) C = C.filter (fun x => decide (x ∈ H)) := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ∈ H <;> simp [masked, hx, ih]

theorem exists_masked {α : Type*} [DecidableEq α] (k : ℕ) (C : List α) (H : Finset α)
    (hC : C.length ≤ k) (hH : H ⊆ C.toFinset) :
    ∃ mask ∈ masks k, (masked mask C).toFinset = H := by
  let mask := C.map (fun x => decide (x ∈ H)) ++ List.replicate (k - C.length) false
  refine ⟨mask, (mem_masks mask k).mpr ?_, ?_⟩
  · simp [mask, Nat.add_sub_of_le hC]
  · rw [show masked mask C = C.filter (fun x => decide (x ∈ H)) from masked_membership C H _]
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨by simpa using hH h, h⟩⟩

theorem rawCandidates_complete {α : Type*} [DecidableEq α]
    (k : ℕ) (F : List (List α)) (C : List α) (H : Finset α)
    (hC : C ∈ F) (hwidth : C.length ≤ k) (hH : H ⊆ C.toFinset) :
    ∃ core, (C.length, core) ∈ rawCandidates k F ∧ core.toFinset = H ∧ core.Sublist C := by
  obtain ⟨mask, hm, he⟩ := exists_masked k C H hwidth hH
  refine ⟨masked mask C, ?_, he, masked_sublist mask C⟩
  exact List.mem_flatMap.mpr ⟨C, hC, List.mem_map.mpr ⟨mask, hm, rfl⟩⟩

theorem rawCandidate_spec {α : Type*} (k : ℕ) (F : List (List α)) (c : ℕ) (H : List α)
    (h : (c, H) ∈ rawCandidates k F) :
    ∃ C ∈ F, C.length = c ∧ H.Sublist C := by
  obtain ⟨C, hC, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨mask, _, hp⟩ := List.mem_map.mp hm
  obtain ⟨hc, hH⟩ := Prod.mk.inj hp
  exact ⟨C, hC, hc, hH ▸ masked_sublist mask C⟩

theorem represent_core {n : ℕ} (k : ℕ) (F : List (List (SAT.Literal (Fin n))))
    (c : ℕ) (H : SAT.Clause (Fin n))
    (hwidth : ∀ C ∈ F, C.length ≤ k) (hnodup : ∀ C ∈ F, C.Nodup)
    (hdegree : 0 < SparsePriority.degree (ExecCNF.formulaSet F) c H) :
    ∃ core, (c, core) ∈ rawCandidates k F ∧ ExecCNF.clauseSet core = H ∧ core.length = H.card := by
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hdegree
  obtain ⟨hCF, hc, hH⟩ := DisjointBranch.mem_selected.mp hC
  obtain ⟨rawC, hrawC, rfl⟩ := ExecCNF.mem_formulaSet.mp hCF
  have hrawlen : rawC.length = c :=
    (List.toFinset_card_of_nodup (hnodup rawC hrawC)).symm.trans hc
  obtain ⟨core, hcore, he, hsub⟩ :=
    rawCandidates_complete k F rawC H hrawC (hwidth rawC hrawC) hH
  have hnodupCore := hsub.nodup (hnodup rawC hrawC)
  refine ⟨core, hrawlen ▸ hcore, he, ?_⟩
  exact (List.toFinset_card_of_nodup hnodupCore).symm.trans (congrArg Finset.card he)

theorem RawPriority.toPriority {n : ℕ} {k : ℕ} {F : List (List (SAT.Literal (Fin n)))}
    {M c : ℕ} {H : List (SAT.Literal (Fin n))} (h : RawPriority k F M c H) (hM : 0 < M)
    (hwidth : ∀ C ∈ F, C.length ≤ k) (hnodup : ∀ C ∈ F, C.Nodup)
    (hdistinct : (F.map ExecCNF.clauseSet).Nodup) :
    SparsePriority.Priority (ExecCNF.formulaSet F) M c (ExecCNF.clauseSet H) := by
  obtain ⟨C, hCF, hc, hsub⟩ := rawCandidate_spec k F c H h.candidate
  have hHnodup := hsub.nodup (hnodup C hCF)
  have hHcard : (ExecCNF.clauseSet H).card = H.length := List.toFinset_card_of_nodup hHnodup
  have hCcard : (ExecCNF.clauseSet C).card = c :=
    (List.toFinset_card_of_nodup (hnodup C hCF)).trans hc
  refine ⟨⟨ExecCNF.clauseSet C, ExecCNF.mem_formulaSet.mpr ⟨C, hCF, rfl⟩, hCcard, ?_⟩,
    hHcard.symm ▸ h.core_nonempty, hHcard.symm ▸ h.core_proper, ?_, ?_, ?_⟩
  · intro l hl
    exact ExecCNF.mem_clauseSet.mpr (hsub.subset (ExecCNF.mem_clauseSet.mp hl))
  · simpa only [hHcard, selectedRaw_length F c H hnodup hdistinct] using h.threshold
  · intro d S hS hSd hdc
    by_cases hz : SparsePriority.degree (ExecCNF.formulaSet F) d S = 0
    · rw [hz]; exact pow_pos hM _
    obtain ⟨core, hcore, he, hlen⟩ := represent_core k F d S hwidth hnodup (Nat.pos_of_ne_zero hz)
    have hf := h.minimum d core hcore (by omega) (by omega) hdc
    simpa only [selectedRaw_length F d core hnodup hdistinct, he, hlen] using hf
  · intro S hHS hSc
    by_cases hz : SparsePriority.degree (ExecCNF.formulaSet F) c S = 0
    · rw [hz]; exact pow_pos hM _
    obtain ⟨core, hcore, he, hlen⟩ := represent_core k F c S hwidth hnodup (Nat.pos_of_ne_zero hz)
    have hf := h.maximum core hcore (by omega) (by omega)
    simpa only [selectedRaw_length F c core hnodup hdistinct, he, hlen] using hf

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RecordMappedPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual record iteration over encoded logical values

The instruction sequence is `RecordPrograms.iterate`. The contract below is
required only for payloads emitted by the supplied encoder. It does not ask a
callback for correct behavior on malformed encodings, and it does not install
the encoder, test, or cost function as a machine instruction.
-/

namespace SubexponentialSAT.RecordMappedPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls SubexponentialSAT.RecordPrograms

variable {α : Type*} {r s : ℕ}

theorem pop_list_eval (p : Ports r s) (enc : α → List Bool) (base : State r s)
    (values : List α) (suffix : List Bool) (v pr : Bool) :
    Eval (atom (.pop p.source p.tag p.present)) 1
      (state p base v pr false (Encoding.encodeList enc values ++ suffix) [])
      (afterTag p enc base values suffix) := by
  cases values with
  | nil =>
      simpa [Encoding.encodeList, afterTag] using
        RecordPrograms.pop_eval p base v pr false false suffix []
  | cons a rest =>
      simpa [Encoding.encodeList, afterTag, List.append_assoc] using
        RecordPrograms.pop_eval p base v pr false true
          (Encoding.frame (enc a) ++ (Encoding.encodeList enc rest ++ suffix)) []

theorem loop_run (p : Ports r s) (callback : Cmd r s) (enc : α → List Bool)
    (test : α → Bool) (cost : α → ℕ) (invariant : State r s → Prop)
    (contract : Contract p callback enc test cost invariant)
    (values : List α) (suffix : List Bool) (base : State r s)
    (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget enc cost values ∧ invariant next ∧
      Eval (RecordPrograms.loop p callback) n (afterTag p enc base values suffix)
        (state p next false true (values.any test) (unread enc test values suffix) []) := by
  induction values generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons a rest ih =>
      let tail := Encoding.encodeList enc rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, hcallback⟩ := contract a tail base valid
      have hreader : Eval (reader p) (6 * (enc a).length + 4)
          (afterTag p enc base (a :: rest) suffix)
          (state p base false true false tail (enc a).reverse) := by
        simpa [afterTag, tail] using reader_eval p base (enc a) tail [] true true false
      have hguard : (afterTag p enc base (a :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test a with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test a) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (RecordPrograms.loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * (enc a).length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle, ?_⟩
          · simp only [budget]
            omega
          · simpa [RecordPrograms.loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test a) tail [])
              (afterTag p enc middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p enc middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hrest⟩ := ih middle hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * (enc a).length + 4 + (n + 2)) + m + 1, next, ?_, hnext, ?_⟩
          · simp only [budget]
            omega
          · simpa [RecordPrograms.loop, body, unread, ht] using hrun

/-- Genuine execution of one fixed iterator over any list of encodable values.
The encoder appears only in the input/output specification and bound. -/
theorem iterate_run (p : Ports r s) (callback : Cmd r s) (enc : α → List Bool)
    (test : α → Bool) (cost : α → ℕ) (invariant : State r s → Prop)
    (contract : Contract p callback enc test cost invariant)
    (values : List α) (suffix : List Bool) (base : State r s)
    (valid : invariant base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget enc cost values ∧ invariant next ∧
      Eval (RecordPrograms.iterate p callback) n
        (state p base v pr f (Encoding.encodeList enc values ++ suffix) [])
        (state p next false true (values.any test) (unread enc test values suffix) []) := by
  obtain ⟨n, next, hn, hnext, hloop⟩ := loop_run p callback enc test cost invariant contract
    values suffix base valid
  refine ⟨1 + (1 + n), next, by omega, hnext, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p enc base values suffix v pr) hloop)

theorem unread_length_le (enc : α → List Bool) (test : α → Bool)
    (values : List α) (suffix : List Bool) :
    (unread enc test values suffix).length ≤
      (Encoding.encodeList enc values).length + suffix.length := by
  induction values with
  | nil => simp [unread, Encoding.encodeList]
  | cons a rest ih =>
      cases h : test a <;>
        simp [unread, h, Encoding.length_encodeList_cons] ; omega

/-- A linear bound in the actual encoded input length, provided the callback
bound is linear in its current encoded payload length. -/
theorem program_budget_le_input (enc : α → List Bool) (cost : α → ℕ)
    (values : List α) (a b : ℕ)
    (hcost : ∀ x ∈ values, cost x ≤ a * (enc x).length + b) :
    4 + budget enc cost values ≤
      (a + b + 17) * ((Encoding.encodeList enc values).length + 1) := by
  induction values with
  | nil => simp [budget, Encoding.encodeList]; omega
  | cons x xs ih =>
      have hx := hcost x (by simp)
      have ht := ih (fun y hy => hcost y (by simp [hy]))
      simp only [budget, Encoding.length_encodeList_cons]
      nlinarith

end SubexponentialSAT.RecordMappedPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseFiltersProgram.decodeClause_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseFiltersProgram.keep_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual clause-relation scans over encoded formulas

All modes use a fixed finite Boolean program. An outer record iterator parses
each encoded clause, then invokes the concrete preserving clause-relation
program. The query clause is preserved for callers that subsequently emit it.
-/
namespace SubexponentialSAT.ExecClauseRelationScan
open BitProgram StructuredCalls

theorem regPort_injective : Function.Injective regPort := Fin.castAdd_injective 12 3
theorem stackPort_injective : Function.Injective stackPort := Fin.castAdd_injective 10 2

private theorem embed_restrict (d : Data) :
    embedState regPort stackPort d (restrict d) = d := by
  cases d with
  | mk regs stk =>
    unfold embedState restrict
    congr 1
    · funext i
      by_cases h : ∃ j, regPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact regPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stackPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact stackPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem relation_eval (C Q : Clause) (d : Data)
    (hc : d.stacks 8 = encodeClause C) (hq : d.stacks 9 = encodeClause Q)
    (hw : clean d) :
    ∃ n ≤ ExecClauseRelationsProgram.bound C Q, ∃ e : Data,
      Eval (.call relationProgram) n d e ∧ clean e ∧
      (∀ mode, e.regs (resultRegister mode) = test mode C Q) ∧
      e.stacks 8 = d.stacks 8 ∧ e.stacks 9 = d.stacks 9 ∧
      e.stacks 10 = d.stacks 10 ∧ e.stacks 11 = d.stacks 11 ∧
      e.regs 12 = d.regs 12 ∧ e.regs 13 = d.regs 13 ∧ e.regs 14 = d.regs 14 := by
  have hclean : ExecClauseRelationsProgram.clean (restrict d) := hw
  obtain ⟨b, ⟨n, hn, ht⟩, hb, heq, hstrict, hframe, hreverse⟩ :=
    ExecClauseRelationsProgram.program_runsIn_all C Q (restrict d) hc hq hclean
  have heval := eval_call_lifted ExecClauseRelationsProgram.program regPort stackPort d
    regPort_injective stackPort_injective ht
  rw [embed_restrict] at heval
  let e := embedState regPort stackPort d b
  have hstack (i : Fin 10) : e.stacks (stackPort i) = b.stacks i :=
    embedState_stack _ _ _ _ stackPort_injective i
  have hreg (i : Fin 12) : e.regs (regPort i) = b.regs i :=
    embedState_register _ _ _ _ regPort_injective i
  refine ⟨n, hn, e, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hstack (Fin.castAdd 2 i)).trans (hb i)
  · intro mode
    cases mode with
    | equivalent => exact (hreg 10).trans heq
    | strictSubset => exact (hreg 11).trans hstrict
    | missingCore => exact (hreg 9).trans hreverse
  · exact (hstack 8).trans (hframe 0)
  · exact (hstack 9).trans (hframe 1)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem transfer_eval (d : Data) :
    Eval transfer (3 * (d.stacks 11).length + 3) d (transferred d) := by
  have h := StackRoutines.transferProgram_trace (r := 15) (s := 12)
    11 8 0 1 (by decide) (by decide) d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 3 rfl rfl
  apply Eval.call
  simpa [transferred, transferProgram, StackRoutines.transferResult,
    StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem clearCandidate_eval (d : Data) :
    Eval clearCandidate (2 * (d.stacks 8).length + 3) d (cleared d) := by
  have h := StackRoutines.clearProgram_trace (r := 15) (s := 12) 8 0 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 2 rfl rfl
  apply Eval.call
  simpa [cleared, StackRoutines.clearResult, StructuredProgram.State.withPC,
    StackRoutines.clearProgram, Nat.add_assoc] using hh

theorem mark_eval (mode : Mode) (d : Data) :
    Eval (RecordPrograms.atom (.copy 14 (resultRegister mode))) 1 d (marked mode d) :=
  .base (.atom _ _)

theorem callback_eval (mode : Mode) (C Q : Clause) (d : Data)
    (hp : d.stacks 11 = (encodeClause C).reverse) (valid : invariant Q d) :
    ∃ n ≤ perClauseCost Q (encodeClause C), ∃ e : Data,
      Eval (callback mode) n d e ∧ invariant Q e ∧ e.regs 14 = test mode C Q ∧
      e.stacks 10 = d.stacks 10 ∧ e.stacks 11 = [] ∧
      e.regs 12 = d.regs 12 ∧ e.regs 13 = d.regs 13 := by
  obtain ⟨hq, hw⟩ := valid
  have h8 : d.stacks 8 = [] := hw 8
  have hc : (transferred d).stacks 8 = encodeClause C := by
    simp [transferred, StackRoutines.transferStacks, hp, h8]
  have hq' : (transferred d).stacks 9 = encodeClause Q := by
    simpa [transferred, StackRoutines.transferStacks] using hq
  have hw' : clean (transferred d) := by
    intro i
    have h := hw (Fin.castAdd 1 i)
    have hcast : Fin.castAdd 3 (Fin.castAdd 1 i) = Fin.castAdd 4 i := Fin.ext rfl
    rw [hcast] at h
    have hi8 : Fin.castAdd 4 i ≠ (8 : Fin 12) := by
      intro h
      have hv : i.val = 8 := congrArg Fin.val h
      omega
    have hi11 : Fin.castAdd 4 i ≠ (11 : Fin 12) := by
      intro h
      have hv : i.val = 11 := congrArg Fin.val h
      omega
    simpa [transferred, StackRoutines.transferStacks, hi8, hi11] using h
  obtain ⟨n, hn, e, he, hclean, hanswer, h8e, h9e, h10e, h11e, h12e, h13e, h14e⟩ :=
    relation_eval C Q (transferred d) hc hq' hw'
  let result := cleared (marked mode e)
  let count := (3 * (d.stacks 11).length + 3) +
    (n + (1 + (2 * (e.stacks 8).length + 3)))
  refine ⟨count, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [count, perClauseCost]
    rw [hp, h8e, hc]
    simp only [List.length_reverse]
    dsimp [ExecClauseRelationsProgram.bound, encodeClause] at hn ⊢
    have hfactor : (Encoding.encodeList id C).length + 1 ≤
        ((Encoding.encodeList id C).length + 1) *
          ((Encoding.encodeList id Q).length + 1) := by
      calc
        (Encoding.encodeList id C).length + 1 =
            ((Encoding.encodeList id C).length + 1) * 1 := by omega
        _ ≤ ((Encoding.encodeList id C).length + 1) *
            ((Encoding.encodeList id Q).length + 1) := by
          exact Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_assoc] at hn ⊢
    omega
  · exact Eval.seq (transfer_eval d)
      (Eval.seq he (Eval.seq (mark_eval mode e) (clearCandidate_eval (marked mode e))))
  · refine ⟨?_, ?_⟩
    · simpa [result, cleared, marked, StackRoutines.clearStacks] using h9e.trans hq'
    · intro i
      by_cases hi : i.val = 8
      · have hi' : Fin.castAdd 3 i = (8 : Fin 12) := Fin.ext hi
        simp [hi', result, cleared, StackRoutines.clearStacks]
      · have hil : i.val < 8 := by omega
        have h := hclean ⟨i.val, hil⟩
        have hcast : Fin.castAdd 4 (⟨i.val, hil⟩ : Fin 8) =
            Fin.castAdd 3 i := Fin.ext rfl
        rw [hcast] at h
        have hi8 : Fin.castAdd 3 i ≠ (8 : Fin 12) := by
          intro h
          have hv : i.val = 8 := congrArg Fin.val h
          omega
        simpa [result, cleared, marked, StackRoutines.clearStacks, hi8] using h
  · simpa [result, cleared, readRegs, marked] using hanswer mode
  · simpa [result, cleared, marked, StackRoutines.clearStacks, transferred,
      StackRoutines.transferStacks] using h10e
  · simpa [result, cleared, marked, StackRoutines.clearStacks, transferred,
      StackRoutines.transferStacks] using h11e
  · simpa [result, cleared, marked, readRegs, transferred] using h12e
  · simpa [result, cleared, marked, readRegs, transferred] using h13e

theorem callback_contract (mode : Mode) (Q : Clause) :
    RecordMappedPrograms.Contract ports (callback mode) encodeClause
      (fun C => test mode C Q) (fun C => perClauseCost Q (encodeClause C)) (invariant Q) := by
  intro C tail base hbase
  let d := RecordPrograms.state ports base false true false tail (encodeClause C).reverse
  have hd10 : d.stacks 10 = tail := by simp [d, RecordPrograms.state, ports]
  have hd11 : d.stacks 11 = (encodeClause C).reverse := by
    simp [d, RecordPrograms.state, ports]
  have hd12 : d.regs 12 = false := by simp [d, RecordPrograms.state, ports]
  have hd13 : d.regs 13 = true := by simp [d, RecordPrograms.state, ports]
  have hv : invariant Q d := by
    refine ⟨?_, ?_⟩
    · simpa [d, RecordPrograms.state, ports] using hbase.1
    · intro i
      have hi10 : Fin.castAdd 3 i ≠ (10 : Fin 12) := by
        intro h
        have hv : i.val = 10 := congrArg Fin.val h
        omega
      have hi11 : Fin.castAdd 3 i ≠ (11 : Fin 12) := by
        intro h
        have hv : i.val = 11 := congrArg Fin.val h
        omega
      simpa [d, RecordPrograms.state, ports, hi10, hi11] using hbase.2 i
  obtain ⟨n, hn, e, he, hv, ha, h10, h11, h12, h13⟩ := callback_eval mode C Q d hd11 hv
  have heState : RecordPrograms.state ports e false true (test mode C Q) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ (h12.trans hd12) (h13.trans hd13)
      ha (h10.trans hd10) h11
  refine ⟨n, e, hn, hv, ?_⟩
  rw [heState]
  exact he

theorem emit_eval (base : Data) (answer : Bool) (source : List Bool) :
    Eval (RecordPrograms.atom (.push 11 14)) 1
      (RecordPrograms.state ports base false true answer source [])
      (RecordPrograms.state ports base false true answer source [answer]) := by
  have h : (StructuredProgram.Atom.push (r := 15) (s := 12) 11 14).eval
      (RecordPrograms.state ports base false true answer source []) =
      RecordPrograms.state ports base false true answer source [answer] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state, ports]
  rw [← h]
  exact .base (.atom _ _)

theorem command_eval (mode : Mode) (F : Formula) (Q : Clause) (suffix : List Bool)
    (base : Data) (valid : invariant Q base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data),
      n ≤ 4 + RecordMappedPrograms.budget encodeClause
        (fun C => perClauseCost Q (encodeClause C)) F ∧ invariant Q next ∧
      Eval (command mode) n
        (RecordPrograms.state ports base v pr f (encodeFormula F ++ suffix) [])
        (RecordPrograms.state ports next false true (F.any (fun C => test mode C Q))
          (RecordMappedPrograms.unread encodeClause (fun C => test mode C Q) F suffix)
          [F.any (fun C => test mode C Q)]) := by
  obtain ⟨n, next, hn, hnext, he⟩ := RecordMappedPrograms.iterate_run ports (callback mode)
    encodeClause (fun C => test mode C Q) (fun C => perClauseCost Q (encodeClause C))
    (invariant Q) (callback_contract mode Q) F suffix base valid v pr f
  exact ⟨n + 1, next, by omega, hnext, Eval.seq he (emit_eval _ _ _)⟩

theorem budget_le (F : Formula) (Q : Clause) :
    4 + RecordMappedPrograms.budget encodeClause
        (fun C => perClauseCost Q (encodeClause C)) F ≤
      400 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) := by
  have hb := RecordMappedPrograms.program_budget_le_input encodeClause
    (fun C => perClauseCost Q (encodeClause C)) F
    (180 * ((encodeClause Q).length + 1)) (180 * ((encodeClause Q).length + 1)) (by
      intro C _
      dsimp [perClauseCost]
      nlinarith)
  dsimp [encodeFormula] at ⊢
  nlinarith

theorem program_call (mode : Mode) (F : Formula) (Q : Clause) (d : Data)
    (hs : d.stacks 10 = encodeFormula F) (hp : d.stacks 11 = [])
    (hv : invariant Q d) :
    ∃ n ≤ bound F Q, ∃ e : Data,
      Eval (.call (program mode)) n d e ∧ invariant Q e ∧
      e.regs 14 = F.any (fun C => test mode C Q) ∧
      e.stacks 11 = [F.any (fun C => test mode C Q)] ∧
      (e.stacks 10).length ≤ (encodeFormula F).length := by
  obtain ⟨n, next, hn, hnext, he⟩ := command_eval mode F Q [] d hv
    (d.regs 12) (d.regs 13) (d.regs 14)
  have hstart : RecordPrograms.state ports d (d.regs 12) (d.regs 13) (d.regs 14)
      (encodeFormula F ++ []) [] = d := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · rw [show ports.source = (10 : Fin 12) from rfl]
      simpa only [List.append_nil] using hs
    · exact hp
  rw [hstart] at he
  have ht := compiled_halt_trace he 10 11
  refine ⟨n + 1, ?_, _, Eval.call (program mode) ht, ?_, ?_, ?_, ?_⟩
  · have hb := budget_le F Q
    dsimp [bound]
    omega
  · refine ⟨?_, ?_⟩
    · simpa [RecordPrograms.state, ports] using hnext.1
    · intro i
      have hi10 : Fin.castAdd 3 i ≠ (10 : Fin 12) := by
        intro h
        have hv : i.val = 10 := congrArg Fin.val h
        omega
      have hi11 : Fin.castAdd 3 i ≠ (11 : Fin 12) := by
        intro h
        have hv : i.val = 11 := congrArg Fin.val h
        omega
      simpa [RecordPrograms.state, ports, hi10, hi11] using hnext.2 i
  · simp [RecordPrograms.state, ports]
  · simp [RecordPrograms.state, ports]
  · simpa [RecordPrograms.state, ports, encodeFormula] using
      RecordMappedPrograms.unread_length_le encodeClause (fun C => test mode C Q) F []

end SubexponentialSAT.ExecClauseRelationScan

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScanPreserve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseFiltersProgram.decodeClause_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseFiltersProgram.keep_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A preserving wrapper for repeated clause-vs-formula scans. A real copy of
the full formula is scanned, and its residual copy is explicitly cleared. -/
namespace SubexponentialSAT.ExecClauseRelationScan.Preserving
open BitProgram StructuredCalls

theorem stackPort_injective : Function.Injective stackPort := Fin.castAdd_injective 12 1

private theorem embed_restrict (d : Data) :
    embedState id stackPort d (restrict d) = d := by
  cases d with
  | mk regs stk =>
    unfold embedState restrict
    congr 1
    · funext i
      exact Function.injective_id.extend_apply _ _ i
    · funext i
      by_cases h : ∃ j, stackPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact stackPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem scan_eval (mode : Mode) (F : Formula) (Q : Clause) (d : Data)
    (hs : d.stacks 10 = encodeFormula F) (hp : d.stacks 11 = [])
    (hv : ExecClauseRelationScan.invariant Q (restrict d)) :
    ∃ n ≤ ExecClauseRelationScan.bound F Q, ∃ e : Data,
      Eval (.call (scanner mode)) n d e ∧
      ExecClauseRelationScan.invariant Q (restrict e) ∧
      e.regs 14 = F.any (fun C => test mode C Q) ∧
      e.stacks 11 = [F.any (fun C => test mode C Q)] ∧
      (e.stacks 10).length ≤ (encodeFormula F).length ∧
      e.stacks 12 = d.stacks 12 := by
  obtain ⟨n, hn, b, he, hb, hr, hout, hlen⟩ :=
    ExecClauseRelationScan.program_call mode F Q (restrict d) hs hp hv
  have ht : Trace (ExecClauseRelationScan.program mode) n
      ((restrict d).withPC (some (ExecClauseRelationScan.program mode).entry))
      (b.withPC none) := by
    cases he with
    | call _ h => exact h
  have heval := eval_call_lifted (ExecClauseRelationScan.program mode) id stackPort d
    Function.injective_id stackPort_injective ht
  rw [embed_restrict] at heval
  let e := embedState id stackPort d b
  have hstack (i : Fin 12) : e.stacks (stackPort i) = b.stacks i :=
    embedState_stack _ _ _ _ stackPort_injective i
  have hreg (i : Fin 15) : e.regs i = b.regs i :=
    embedState_register _ _ _ _ Function.injective_id i
  have hre : restrict e = b := by
    cases b
    unfold restrict
    congr 1
    · funext i; exact hreg i
    · funext i; exact hstack i
  exact ⟨n, hn, e, heval, hre.symm ▸ hb, (hreg 14).trans hr,
    (hstack 11).trans hout, (congrArg List.length (hstack 10)).trans_le hlen,
    embedState_stack_frame _ _ _ _ _ (by decide)⟩

theorem copyFormula_eval (d : Data) (htmp : d.stacks 8 = []) :
    Eval copyFormula (7 * (d.stacks 12).length + 5) d (copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 15) (s := 13)
    12 10 8 0 1 (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp
  have hh := StackRoutines.halt_after_trace _ h 7 rfl rfl
  apply Eval.call
  simpa [copied, StackRoutines.copyResult, StructuredProgram.State.withPC,
    StackRoutines.copyProgram, Nat.add_assoc] using hh

theorem clearSource_eval (d : Data) :
    Eval clearSource (2 * (d.stacks 10).length + 3) d (cleared d) := by
  have h := StackRoutines.clearProgram_trace (r := 15) (s := 13) 10 0 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 2 rfl rfl
  apply Eval.call
  simpa [cleared, StackRoutines.clearResult, StructuredProgram.State.withPC,
    StackRoutines.clearProgram, Nat.add_assoc] using hh

/-- Both the original formula and query survive the scan. Only the output
singleton must be consumed before invoking another preserving scan. -/
theorem command_eval (mode : Mode) (F : Formula) (Q : Clause) (d : Data)
    (valid : invariant F Q d) (hout : d.stacks 11 = []) :
    ∃ n, n + 1 ≤ bound F Q ∧ ∃ e : Data,
      Eval (command mode) n d e ∧ invariant F Q e ∧
      e.regs 14 = F.any (fun C => test mode C Q) ∧
      e.stacks 11 = [F.any (fun C => test mode C Q)] := by
  obtain ⟨hformula, hbase, hsource⟩ := valid
  have htmp : d.stacks 8 = [] := hbase.2 8
  have hs : (copied d).stacks 10 = encodeFormula F := by
    simp [copied, StackRoutines.copyStacks, hformula, hsource]
  have hp : (copied d).stacks 11 = [] := by
    simpa [copied, StackRoutines.copyStacks] using hout
  have hv : ExecClauseRelationScan.invariant Q (restrict (copied d)) := by
    refine ⟨?_, ?_⟩
    · simpa [restrict, stackPort, copied, StackRoutines.copyStacks] using hbase.1
    · intro i
      have hi10 : stackPort (Fin.castAdd 3 i) ≠ (10 : Fin 13) := by
        intro h
        have hv : i.val = 10 := congrArg Fin.val h
        omega
      simpa [restrict, copied, StackRoutines.copyStacks, hi10] using hbase.2 i
  obtain ⟨n, hn, e, he, hv, hr, hp, hlen, hf⟩ := scan_eval mode F Q (copied d) hs hp hv
  let result := cleared e
  let count := (7 * (d.stacks 12).length + 5) + (n + (2 * (e.stacks 10).length + 3))
  refine ⟨count, ?_, result, Eval.seq (copyFormula_eval d htmp) (Eval.seq he (clearSource_eval e)),
    ?_, ?_, ?_⟩
  · dsimp [count, bound]
    rw [hformula]
    dsimp [ExecClauseRelationScan.bound] at hn
    have hmargin :
        400 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) +
            9 * (encodeFormula F).length + 10 ≤
          512 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) := by
      nlinarith only [Nat.zero_le (encodeClause Q).length,
        Nat.zero_le (encodeFormula F).length]
    calc
      7 * (encodeFormula F).length + 5 + (n + (2 * (e.stacks 10).length + 3)) + 1 ≤
          400 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) +
            9 * (encodeFormula F).length + 10 := by omega
      _ ≤ 512 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) := hmargin
  · refine ⟨?_, ?_, ?_⟩
    · simpa [result, cleared, copied, StackRoutines.clearStacks,
        StackRoutines.copyStacks, hformula] using hf
    · refine ⟨?_, ?_⟩
      · simpa [restrict, stackPort, result, cleared, StackRoutines.clearStacks] using hv.1
      · intro i
        have hi10 : stackPort (Fin.castAdd 3 i) ≠ (10 : Fin 13) := by
          intro h
          have hv : i.val = 10 := congrArg Fin.val h
          omega
        simpa [restrict, result, cleared, StackRoutines.clearStacks, hi10] using hv.2 i
    · simp [result, cleared, StackRoutines.clearStacks]
  · simpa [result, cleared, readRegs] using hr
  · simpa [result, cleared, StackRoutines.clearStacks] using hp

theorem program_runsIn (mode : Mode) (F : Formula) (Q : Clause) (d : Data)
    (valid : invariant F Q d) (hout : d.stacks 11 = []) :
    ∃ e : Data, RunsIn (program mode) (bound F Q)
      (d.withPC (some (program mode).entry)) (e.withPC none) ∧ invariant F Q e ∧
      e.regs 14 = F.any (fun C => test mode C Q) ∧
      e.stacks 11 = [F.any (fun C => test mode C Q)] := by
  obtain ⟨n, hn, e, he, hv, hr, hp⟩ := command_eval mode F Q d valid hout
  exact ⟨e, ⟨n + 1, hn, compiled_halt_trace he 12 11⟩, hv, hr, hp⟩

end SubexponentialSAT.ExecClauseRelationScan.Preserving

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScanEncoding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Exact natural-code interfaces for the fixed encoded relation scanner. -/
namespace SubexponentialSAT.ExecClauseRelationScan
open BitProgram StructuredCalls

theorem encodeClause_codes (C : List ℕ) :
    encodeClause (codeClause C) = Encoding.encodeList Encoding.encodeNat C :=
  ExecClauseRelationsProgram.encodeList_id_map _ _

theorem encodeFormula_codes (F : List (List ℕ)) :
    encodeFormula (codeFormula F) =
      Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    simp only [encodeFormula, codeFormula, List.map_cons, Encoding.encodeList,
      encodeClause_codes]
    exact congrArg (fun tail => true :: Encoding.frame
      (Encoding.encodeList Encoding.encodeNat C) ++ tail) ih

end SubexponentialSAT.ExecClauseRelationScan

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseFilterReverse
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Shared actual record reversal for the clause-filter storage layout. -/

namespace SubexponentialSAT.ExecClauseFilterReverse

open BitProgram StructuredCalls

theorem flags_self (regs : Regs) : flags regs (regs 0) (regs 1) (regs 14) = regs := by
  funext i
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h14 : i = 14 <;>
    simp_all [flags ]

theorem regPort_injective : Function.Injective regPort := by decide
theorem stackPort_injective : Function.Injective stackPort := by decide

private theorem embed_reverse (regs : Regs) (value present found : Bool)
    (source0 output0 payload0 source output payload : List Bool) :
    embedState regPort stackPort (state regs source0 output0 payload0)
      (SubexpNormalizeProgram.filterState value present found source [] output payload) =
      state (flags regs value present found) output source payload := by
  apply embedState_eq_of_ports regPort stackPort _ _ _ regPort_injective stackPort_injective
  · intro i
    fin_cases i <;> simp [regPort, flags, state, SubexpNormalizeProgram.filterState,
      SubexpPostfixControl.triple]
  · intro i hi
    have h0 : i ≠ 0 := fun h => hi ⟨0, h.symm⟩
    have h1 : i ≠ 1 := fun h => hi ⟨1, h.symm⟩
    have h14 : i ≠ 14 := fun h => hi ⟨2, h.symm⟩
    simp [state, flags, h0, h1, h14]
  · intro i
    fin_cases i <;> rfl
  · intro i hi
    have h14 : i ≠ 14 := fun h => hi ⟨0, h.symm⟩
    have h9 : i ≠ 9 := fun h => hi ⟨1, h.symm⟩
    have h13 : i ≠ 13 := fun h => hi ⟨2, h.symm⟩
    have h15 : i ≠ 15 := fun h => hi ⟨3, h.symm⟩
    fin_cases i <;> simp_all [state]

/-- Reverse whole records from stack 14 onto the encoded accumulator in
stack 13. All thirteen work stacks and payload stack 15 finish empty. -/
theorem reverse_eval (records acc : List (List Bool)) (regs : Regs) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length,
      Eval command n
        (state regs (Encoding.encodeList id acc) (Encoding.encodeList id records) [])
        (state (flags regs false true false)
          (Encoding.encodeList id (records.reverse ++ acc)) [] []) := by
  obtain ⟨n, hn, ht⟩ := SubexpNormalizeProgram.reverseRecords_runsIn records acc [] []
    (regs 0) (regs 1) (regs 14)
  simp only [List.append_nil] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.reverseRecordsProgram regPort stackPort
    (state regs (Encoding.encodeList id acc) (Encoding.encodeList id records) [])
    regPort_injective stackPort_injective ht
  refine ⟨n, hn, ?_⟩
  simpa only [embed_reverse, flags_self, command, program] using he

end SubexponentialSAT.ExecClauseFilterReverse

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFSemanticHelpers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.check_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_difference _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_intersection _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.core_nonempty_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupClauses_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupLiterals_length _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Exact list identities used when composing executable CNF filters. -/
namespace SubexponentialSAT.Encoding
universe u

/-- Filtering discards complete frames; this bound needs no property of the
payload encoder. -/
theorem length_encodeList_filter_le {α : Type u} (enc : α → List Bool)
    (keep : α → Bool) (values : List α) :
    (encodeList enc (values.filter keep)).length ≤ (encodeList enc values).length := by
  induction values with
  | nil => simp
  | cons a values ih =>
    cases h : keep a with
    | false =>
      simp [ h, length_encodeList_cons] ; omega
    | true =>
      simp [ h, length_encodeList_cons] ; omega

end SubexponentialSAT.Encoding

namespace SubexponentialSAT.ExecCNF
universe u
variable {α : Type u} [DecidableEq α]

theorem any_strictSubset_dedupClauses (F : Formula α) (C : Clause α) :
    (dedupClauses F).any (fun D => strictSubset D C) =
      F.any (fun D => strictSubset D C) := by
  apply Bool.eq_iff_iff.mpr
  simp only [any_strictSubset_true, formulaSet_dedupClauses]

/-- An implementation may first remove duplicate clauses, then use that same
list as the scan master, without changing the exact ordered output of absorb. -/
theorem absorb_eq_filter_dedup (F : Formula α) :
    absorb F = (dedupClauses F).filter
      (fun C => !((dedupClauses F).any (fun D => strictSubset D C))) := by
  simp only [absorb, any_strictSubset_dedupClauses]

/-- Clause deduplication retains a subsequence of the original payloads. -/
theorem length_encodeList_dedupClauses_le (enc : Clause α → List Bool) (F : Formula α) :
    (Encoding.encodeList enc (dedupClauses F)).length ≤
      (Encoding.encodeList enc F).length := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    by_cases h : F.any (fun D => equivalent C D) = true
    · simp [dedupClauses, h, Encoding.length_encodeList_cons] ; omega
    · simp [dedupClauses, h, Encoding.length_encodeList_cons] ; omega

end SubexponentialSAT.ExecCNF

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseFiltersProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Exact-order clause filters on encoded formulas

The relation scanner occupies stacks 0--12. The outer record pass uses stack
13 for unread records, stack 14 for the reversed output record list, and stack
15 for the reversed current payload. Two stack transfers put a clause into the
scanner and return it to the existing frame emitter.
-/


namespace SubexponentialSAT.ExecClauseFiltersProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula Mode encodeClause encodeFormula test)

theorem scanStack_injective : Function.Injective scanStack := Fin.castAdd_injective 13 3

private theorem embed_smallState (frameRegs regs : Regs)
    (query0 answer0 master0 query answer master source output payload : List Bool) :
    embedState id scanStack (state frameRegs query0 answer0 master0 source output payload)
      (smallState regs query answer master) = state regs query answer master source output payload := by
  apply embedState_eq_of_ports id scanStack _ _ _ Function.injective_id scanStack_injective
  · intro i; rfl
  · intro i hi; exact (hi ⟨i, rfl⟩).elim
  · intro i; fin_cases i <;> rfl
  · intro i hi
    have hlo : 13 ≤ i.val := by
      by_contra h
      have hil : i.val < 13 := by omega
      exact hi ⟨⟨i.val, hil⟩, Fin.ext rfl⟩
    fin_cases i <;> simp_all [state]

theorem scan_eval (mode : Mode) (F : Formula) (Q : Clause) (regs : Regs)
    (source output : List Bool) :
    ∃ (n : ℕ) (rf : Regs), n ≤ ExecClauseRelationScan.Preserving.bound F Q ∧
      rf 14 = F.any (fun C => test mode C Q) ∧
      Eval (scan mode) n
        (state regs (encodeClause Q) [] (encodeFormula F) source output [])
        (state rf (encodeClause Q) [F.any (fun C => test mode C Q)]
          (encodeFormula F) source output []) := by
  let start := smallState regs (encodeClause Q) [] (encodeFormula F)
  have hv : ExecClauseRelationScan.Preserving.invariant F Q start := by
    refine ⟨rfl, ⟨rfl, ?_⟩, rfl⟩
    intro i
    fin_cases i <;> rfl
  obtain ⟨e, ⟨n, hn, htrace⟩, he, hr, ho⟩ :=
    ExecClauseRelationScan.Preserving.program_runsIn mode F Q start hv rfl
  have heq : e = smallState e.regs (encodeClause Q)
      [F.any (fun C => test mode C Q)] (encodeFormula F) := by
    have hs : e.stacks = (smallState e.regs (encodeClause Q)
        [F.any (fun C => test mode C Q)] (encodeFormula F)).stacks := by
      funext i
      fin_cases i
      · exact he.2.1.2 0
      · exact he.2.1.2 1
      · exact he.2.1.2 2
      · exact he.2.1.2 3
      · exact he.2.1.2 4
      · exact he.2.1.2 5
      · exact he.2.1.2 6
      · exact he.2.1.2 7
      · exact he.2.1.2 8
      · exact he.2.1.1
      · exact he.2.2
      · exact ho
      · exact he.1
    cases e
    cases hs
    rfl
  have hcall := eval_call_lifted (ExecClauseRelationScan.Preserving.program mode)
    id scanStack (state regs (encodeClause Q) [] (encodeFormula F) source output [])
    Function.injective_id scanStack_injective htrace
  rw [heq] at hcall
  change Eval (scan mode) n
    (embedState id scanStack _ (smallState regs (encodeClause Q) [] (encodeFormula F))) _ at hcall
  rw [embed_smallState, embed_smallState] at hcall
  exact ⟨n, e.regs, hn, hr, hcall⟩

theorem transfer_eval (source target : Fin 16) (d : Data) (hne : source ≠ target) :
    Eval (transfer source target) (3 * (d.stacks source).length + 3)
      d (transferred source target d) :=
  .call _ (ListRegisterProgram.transfer_run source target 0 1 hne (by decide) d.regs d.stacks)

theorem clear_eval (port : Fin 16) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) :=
  .call _ (ListRegisterProgram.clear_run port 0 1 d.regs d.stacks)

theorem transfer_into_query (regs : Regs) (bits master source output : List Bool) :
    Eval (transfer 15 9) (3 * bits.length + 3)
      (state regs [] [] master source output bits.reverse)
      (state (reset regs) bits [] master source output []) := by
  have heq : transferred 15 9 (state regs [] [] master source output bits.reverse) =
      state (reset regs) bits [] master source output [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.transferStacks]
  have h := transfer_eval 15 9 (state regs [] [] master source output bits.reverse) (by decide)
  rw [heq] at h
  simpa [state] using h

theorem transfer_from_query (regs : Regs) (bits master source output : List Bool) :
    Eval (transfer 9 15) (3 * bits.length + 3)
      (state regs bits [] master source output [])
      (state (reset regs) [] [] master source output bits.reverse) := by
  have heq : transferred 9 15 (state regs bits [] master source output []) =
      state (reset regs) [] [] master source output bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.transferStacks]
  have h := transfer_eval 9 15 (state regs bits [] master source output []) (by decide)
  rw [heq] at h
  simpa [state] using h

theorem clear_answer (regs : Regs) (answer : Bool) (query master source output : List Bool) :
    Eval (clear 11) 5
      (state regs query [answer] master source output [])
      (state (reset regs) query [] master source output []) := by
  have heq : cleared 11 (state regs query [answer] master source output []) =
      state (reset regs) query [] master source output [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.clearStacks]
  have h := clear_eval 11 (state regs query [answer] master source output [])
  rw [heq] at h
  simpa [state] using h

theorem emitRegs_injective : Function.Injective emitRegs := by decide
theorem emitStacks_injective : Function.Injective emitStacks := by decide

private theorem embed_emit (regs : Regs) (value present selected : Bool)
    (query0 source0 output0 payload0 query source output payload answer master : List Bool) :
    embedState emitRegs emitStacks (state regs query0 answer master source0 output0 payload0)
      (SubexpNormalizeProgram.filterState value present selected source query output payload) =
      state (flags regs value present selected) query answer master source output payload := by
  apply embedState_eq_of_ports emitRegs emitStacks _ _ _ emitRegs_injective emitStacks_injective
  · intro i
    fin_cases i <;> simp [emitRegs, flags, state, SubexpNormalizeProgram.filterState,
      SubexpPostfixControl.triple]
  · intro i hi
    have h0 : i ≠ 0 := fun h => hi ⟨0, h.symm⟩
    have h1 : i ≠ 1 := fun h => hi ⟨1, h.symm⟩
    have h14 : i ≠ 14 := fun h => hi ⟨2, h.symm⟩
    simp [state, flags, h0, h1, h14]
  · intro i
    fin_cases i <;> rfl
  · intro i hi
    have h13 : i ≠ 13 := fun h => hi ⟨0, h.symm⟩
    have h9 : i ≠ 9 := fun h => hi ⟨1, h.symm⟩
    have h14 : i ≠ 14 := fun h => hi ⟨2, h.symm⟩
    have h15 : i ≠ 15 := fun h => hi ⟨3, h.symm⟩
    fin_cases i <;> simp_all [state]

theorem emit_eval (regs : Regs) (bits master source output : List Bool) :
    Eval emit (SubexpNormalizeProgram.emitIfSelectedSteps (regs 14) bits + 1)
      (state regs [] [] master source output bits.reverse)
      (state (flags regs false true false) [] [] master source
        (if regs 14 then true :: (Encoding.frame bits ++ output) else output) []) := by
  have h := eval_call_lifted SubexpNormalizeProgram.emitIfSelectedProgram emitRegs emitStacks
    (state regs [] [] master source output bits.reverse) emitRegs_injective emitStacks_injective
    (SubexpNormalizeProgram.emitIfSelected_trace (regs 14) bits source [] output (regs 0) (regs 1))
  simpa only [embed_emit, flags_self, emit] using h

/-- A complete encoded clause-selection callback, including the actual
relation scan, result cleanup, and framed output emission. -/
theorem callback_eval (mode : Mode) (F : Formula) (Q : Clause) (regs : Regs)
    (source output : List Bool) :
    ∃ (n : ℕ) (rf : Regs), n ≤ callbackBound F Q ∧
      rf 0 = false ∧ rf 1 = true ∧ rf 14 = false ∧
      Eval (callback mode) n
        (state regs [] [] (encodeFormula F) source output (encodeClause Q).reverse)
        (state rf [] [] (encodeFormula F) source
          (if !(F.any (fun C => test mode C Q)) then
            true :: (Encoding.frame (encodeClause Q) ++ output) else output) []) := by
  obtain ⟨n, scanned, hn, hflag, hscan⟩ :=
    scan_eval mode F Q (reset regs) source output
  let restored := reset (reset scanned)
  let flipped := Function.update restored 14 (!(restored 14))
  have hflip : Eval (.base (.atom (.bnot 14 14))) 1
      (state restored [] [] (encodeFormula F) source output (encodeClause Q).reverse)
      (state flipped [] [] (encodeFormula F) source output (encodeClause Q).reverse) := by
    exact .base (.atom _ _)
  have hselected : flipped 14 = !(F.any (fun C => test mode C Q)) := by
    simp [flipped, restored, reset, readRegs, hflag]
  have hemit := emit_eval flipped (encodeClause Q) (encodeFormula F) source output
  rw [hselected] at hemit
  have hfull := (transfer_into_query regs (encodeClause Q) (encodeFormula F) source output).seq
    (hscan.seq ((clear_answer scanned (F.any (fun C => test mode C Q))
      (encodeClause Q) (encodeFormula F) source output).seq
      ((transfer_from_query (reset scanned) (encodeClause Q) (encodeFormula F) source output).seq
        (hflip.seq hemit))))
  refine ⟨_, flags flipped false true false, ?_, ?_, ?_, ?_, hfull⟩
  · have hcost := SubexpNormalizeProgram.emitIfSelected_steps_le
      (!(F.any (fun C => test mode C Q))) (encodeClause Q)
    unfold callbackBound
    omega
  · simp [flags]
  · simp [flags]
  · simp [flags]

theorem record_state (regs : Regs) (query answer master source output payload tail bits : List Bool)
    (v p f : Bool) :
    RecordPrograms.state ports (state regs query answer master source output payload)
      v p f tail bits = state (flags regs v p f) query answer master tail output bits := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [ ports, state]

theorem state_invariant (F : Formula) (regs : Regs) (source output payload : List Bool) :
    invariant F (state regs [] [] (encodeFormula F) source output payload) :=
  ⟨regs, source, output, payload, rfl⟩

theorem callbackBound_le (F : Formula) (Q : Clause) :
    callbackBound F Q ≤ perClauseCost F (encodeClause Q) := by
  unfold callbackBound perClauseCost ExecClauseRelationScan.Preserving.bound
  nlinarith

theorem callback_contract (mode : Mode) (F : Formula) :
    RecordPrograms.CallbackContractWithOn ports (callback mode) (fun _ => false)
      (perClauseCost F) (invariant F) (SubexpNormalizeProgram.FilterEffect 14 (keep mode F))
      ClausePayload := by
  intro bits tail base hbits hbase
  obtain ⟨Q, rfl⟩ := hbits
  obtain ⟨regs, source, output, payload, rfl⟩ := hbase
  obtain ⟨n, rf, hn, h0, h1, h14, he⟩ :=
    callback_eval mode F Q (flags regs false true false) tail output
  let newOutput := if !(F.any (fun C => test mode C Q)) then
    true :: (Encoding.frame (encodeClause Q) ++ output) else output
  let next := state rf [] [] (encodeFormula F) [] newOutput []
  have hflags : flags rf false true false = rf := by
    simpa only [h0, h1, h14] using flags_self rf
  refine ⟨n, next, hn.trans (callbackBound_le F Q), state_invariant _ _ _ _ _, ?_, ?_⟩
  · simp [SubexpNormalizeProgram.FilterEffect, next, newOutput, state]
  · simpa only [next, record_state, hflags] using he

theorem encodeFormula_records (F : Formula) :
    encodeFormula F = Encoding.encodeList id (formulaRecords F) := by
  induction F with
  | nil => rfl
  | cons C F ih => simpa [encodeFormula, formulaRecords, Encoding.encodeList] using ih

theorem valid_formulaRecords (F : Formula) :
    ∀ bits ∈ formulaRecords F, ClausePayload bits := by
  intro bits hb
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hb
  exact ⟨C, rfl⟩

theorem filtered_formulaRecords (mode : Mode) (master F : Formula) :
    (formulaRecords F).filter (keep mode master) = formulaRecords (filtered mode master F) := by
  induction F with
  | nil => rfl
  | cons Q F ih =>
    simp only [formulaRecords, filtered] at ih
    cases h : !(master.any (fun C => test mode C Q)) <;>
      simp [formulaRecords, filtered, h, ih]

theorem filtered_length_le (mode : Mode) (master F : Formula) :
    (encodeFormula (filtered mode master F)).length ≤ (encodeFormula F).length :=
  Encoding.length_encodeList_filter_le encodeClause
    (fun Q => !(master.any (fun C => test mode C Q))) F

theorem filter_budget_le (master : Formula) (records : List (List Bool)) :
    3 + RecordPrograms.budget (perClauseCost master) records ≤
      620 * ((encodeFormula master).length + 1) *
        ((Encoding.encodeList id records).length + 1) := by
  induction records with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]; omega
  | cons bits records ih =>
    simp only [RecordPrograms.budget, perClauseCost, Encoding.length_encodeList_cons, id_eq]
    nlinarith

theorem encoded_reverse_length (records : List (List Bool)) :
    (Encoding.encodeList id records.reverse).length = (Encoding.encodeList id records).length := by
  change (ProgramEncoding.encodeRecords records.reverse).length =
    (ProgramEncoding.encodeRecords records).length
  simp [ProgramEncoding.encodeRecords_length, List.map_reverse]

theorem filterScan_eval (mode : Mode) (master F : Formula) (acc : List (List Bool)) (regs : Regs) :
    ∃ n ≤ 620 * ((encodeFormula master).length + 1) * ((encodeFormula F).length + 1),
      ∃ rf : Regs, Eval (filterScan mode) n
        (state regs [] [] (encodeFormula master) (encodeFormula F) (Encoding.encodeList id acc) [])
        (state rf [] [] (encodeFormula master) []
          (Encoding.encodeList id ((formulaRecords (filtered mode master F)).reverse ++ acc)) []) := by
  let d := state regs [] [] (encodeFormula master) (encodeFormula F) (Encoding.encodeList id acc) []
  obtain ⟨n, next, hn, hnext, hhistory, he⟩ := RecordPrograms.iterate_run_with_on
    ports (callback mode) (fun _ => false) (perClauseCost master) (invariant master)
    (SubexpNormalizeProgram.FilterEffect 14 (keep mode master)) ClausePayload
    (callback_contract mode master) (formulaRecords F) [] d (valid_formulaRecords F)
    (state_invariant _ _ _ _ _) (regs 0) (regs 1) (regs 14)
  have hout := SubexpNormalizeProgram.filterVisits_result 14 (keep mode master) hhistory acc
    (show d.stacks 14 = Encoding.encodeList id acc from rfl)
  obtain ⟨rf, source, output, payload, rfl⟩ := hnext
  have hany : (formulaRecords F).any (fun _ => false) = false := by simp
  have hout' : output = Encoding.encodeList id
      ((formulaRecords (filtered mode master F)).reverse ++ acc) := by
    change output = Encoding.encodeList id
      (((formulaRecords F).filter (keep mode master)).reverse ++ acc) at hout
    simpa only [filtered_formulaRecords] using hout
  refine ⟨n, ?_, flags rf false true false, ?_⟩
  · exact hn.trans (by simpa only [← encodeFormula_records] using filter_budget_le master (formulaRecords F))
  · simpa only [d, List.append_nil, record_state, flags_self, ← encodeFormula_records,
      hany, SubexpNormalizeProgram.unread_false, hout'] using he

theorem copyMaster_eval (regs : Regs) (source output payload : List Bool) :
    Eval copyMaster (7 * source.length + 5)
      (state regs [] [] [] source output payload)
      (state (reset regs) [] [] source source output payload) := by
  have h := ListRegisterProgram.copy_run (13 : Fin 16) 12 9 (0 : Fin 15) 1
    (by decide) (by decide) (by decide) (by decide)
    regs (state regs [] [] [] source output payload).stacks rfl
  have hs : StackRoutines.copyStacks 13 12
      (state regs [] [] [] source output payload).stacks =
      (state (reset regs) [] [] source source output payload).stacks := by
    funext i
    fin_cases i <;> simp [StackRoutines.copyStacks, state]
  rw [hs] at h
  apply Eval.call
  simpa [copyMaster, ListRegisterProgram.Run, reset, state] using h

theorem clearMaster_eval (regs : Regs) (master source output payload : List Bool) :
    Eval (clear 12) (2 * master.length + 3)
      (state regs [] [] master source output payload)
      (state (reset regs) [] [] [] source output payload) := by
  have hs : cleared 12 (state regs [] [] master source output payload) =
      state (reset regs) [] [] [] source output payload := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.clearStacks]
  have h := clear_eval 12 (state regs [] [] master source output payload)
  rw [hs] at h
  simpa [state] using h

theorem pushFalse_eval (stack : Fin 16) (d : Data) : Eval (pushFalse stack) 2 d (pushed stack d) := by
  let middle : Data := ⟨Function.update d.regs 0 false, d.stacks⟩
  have h1 : Eval (RecordPrograms.atom (.set 0 false)) 1 d middle := by
    exact .base (.atom _ _)
  have h2 : Eval (RecordPrograms.atom (.push stack 0)) 1 middle (pushed stack d) := by
    apply Eval.base
    simpa [middle, pushed, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 15) (s := 16) stack 0) middle
  exact h1.seq h2

theorem pushOutput_eval (regs : Regs) (master source output payload : List Bool) :
    Eval (pushFalse 14) 2
      (state regs [] [] master source output payload)
      (state (Function.update regs 0 false) [] [] master source (false :: output) payload) := by
  have hs : pushed 14 (state regs [] [] master source output payload) =
      state (Function.update regs 0 false) [] [] master source (false :: output) payload := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state]
  simpa only [hs] using pushFalse_eval 14 (state regs [] [] master source output payload)

theorem pushSource_eval (regs : Regs) (master source output payload : List Bool) :
    Eval (pushFalse 13) 2
      (state regs [] [] master source output payload)
      (state (Function.update regs 0 false) [] [] master (false :: source) output payload) := by
  have hs : pushed 13 (state regs [] [] master source output payload) =
      state (Function.update regs 0 false) [] [] master (false :: source) output payload := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state]
  simpa only [hs] using pushFalse_eval 13 (state regs [] [] master source output payload)

end SubexponentialSAT.ExecClauseFiltersProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseSelfFilterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Complete fixed-master clause filtering

This wrapper performs the actual initial copy, record scan, cleanup, and
record-order restoration. Its input and output are on stack 13; every other
stack is empty at both boundaries.
-/

namespace SubexponentialSAT.ExecClauseFiltersProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula Mode encodeClause encodeFormula test)


/-- A complete finite-program execution; the master copy and all temporary
records have been consumed when the ordered output is returned. -/
theorem selfFilter_eval (mode : Mode) (F : Formula) (regs : Regs) :
    ∃ n ≤ 999 * ((encodeFormula F).length + 1) ^ 2, ∃ rf : Regs,
      Eval (selfFilter mode) n
        (state regs [] [] [] (encodeFormula F) [] [])
        (state rf [] [] [] (encodeFormula (filtered mode F F)) [] []) := by
  let firstRegs := Function.update (reset regs) 0 false
  obtain ⟨n, hn, rf, hscan⟩ := filterScan_eval mode F F [] firstRegs
  simp only [List.append_nil] at hscan
  let finalRegs := Function.update (reset rf) 0 false
  obtain ⟨m, hm, hreverse⟩ := ExecClauseFilterReverse.reverse_eval
    (formulaRecords (filtered mode F F)).reverse [] finalRegs
  change Eval ExecClauseFilterReverse.command m
    (state finalRegs [] [] [] (Encoding.encodeList id [])
      (Encoding.encodeList id (formulaRecords (filtered mode F F)).reverse) [])
    (state (flags finalRegs false true false) [] [] []
      (Encoding.encodeList id ((formulaRecords (filtered mode F F)).reverse.reverse ++ [])) [] [])
    at hreverse
  simp only [List.reverse_reverse, List.append_nil, ← encodeFormula_records] at hreverse
  rw [encoded_reverse_length, ← encodeFormula_records] at hm
  have hlength := filtered_length_le mode F F
  have hfull := (copyMaster_eval regs (encodeFormula F) [] []).seq
    ((pushOutput_eval (reset regs) (encodeFormula F) (encodeFormula F) [] []).seq
      (hscan.seq ((clearMaster_eval rf (encodeFormula F) []
        (Encoding.encodeList id (formulaRecords (filtered mode F F)).reverse) []).seq
        ((pushSource_eval (reset rf) [] []
          (Encoding.encodeList id (formulaRecords (filtered mode F F)).reverse) []).seq hreverse))))
  refine ⟨_, ?_, flags finalRegs false true false, hfull⟩
  nlinarith

theorem state_ready (regs : Regs) (source : List Bool) :
    Ready (state regs [] [] [] source [] []) := by
  intro i hi
  fin_cases i <;> simp_all [state]

theorem ready_eq_state (d : Data) (hready : Ready d) :
    d = state d.regs [] [] [] (d.stacks 13) [] [] := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  by_cases hi : i = 13
  · subst i
    rfl
  · rw [hready i hi]
    fin_cases i <;> simp_all []

/-- The concrete in-place filter returns exactly the selected ordered list,
with no hidden callback or external execution premise. -/
theorem selfFilter_runsIn (mode : Mode) (F : Formula) (d : Data)
    (hsource : d.stacks 13 = encodeFormula F) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 13 = encodeFormula (filtered mode F F) ∧
      RunsIn (selfFilterProgram mode) (1000 * ((encodeFormula F).length + 1) ^ 2)
        (d.withPC (some (selfFilterProgram mode).entry)) (e.withPC none) := by
  obtain ⟨n, hn, rf, he⟩ := selfFilter_eval mode F d.regs
  have hd : d = state d.regs [] [] [] (encodeFormula F) [] [] := by
    simpa only [hsource] using ready_eq_state d hready
  refine ⟨state rf [] [] [] (encodeFormula (filtered mode F F)) [] [],
    state_ready _ _, rfl, n + 1, ?_, ?_⟩
  · have hpos : 0 < ((encodeFormula F).length + 1) ^ 2 := pow_pos (by omega) _
    omega
  · have ht := compiled_halt_trace he 13 13
    change Trace (selfFilterProgram mode) (n + 1)
      ((state d.regs [] [] [] (encodeFormula F) [] []).withPC
        (some (selfFilterProgram mode).entry)) _ at ht
    simpa only [← hd] using ht

end SubexponentialSAT.ExecClauseFiltersProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecSparsifyWorklist
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Executable depth-first worklist traversal for sparsification

The traversal manipulates a list of pending inputs explicitly. It never builds
the specification tree while running. A decreasing mass supplies a finite fuel
bound; the fuel loop halts as soon as the worklist is empty. The specification
tree is used only to prove the exact number of visited nodes.
-/

namespace SubexponentialSAT.ExecSparsifyWorklist

variable {α : Type*}

section ExecutableSelection

variable {n : ℕ}

@[simp] theorem normalizedInput_set (F : Formula n) :
    ExecCNF.formulaSet (normalizedInput F) = SAT.normalize (ExecCNF.formulaSet F) := by
  simp only [normalizedInput, cleanLiterals_set, ExecCNF.normalize_set]

end ExecutableSelection

end SubexponentialSAT.ExecSparsifyWorklist

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecQuantitativeSparsify
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Quantitative bounds for the executable list sparsifier

This module instantiates the actual list search and depth-first worklist at the
arithmetically selected inverse budget. The finite-set view of each output is
used only for SAT semantics. Node visits are counted by the actual worklist;
they are not presented as primitive bit-machine transitions.
-/

namespace SubexponentialSAT.ExecQuantitativeSparsify

open SAT

variable {n : ℕ}

theorem literalList_codes (C : Clause (Fin n)) :
    (literalList C).map Encoding.literalCode = Encoding.clauseNumbers C := by
  let r := fun a b : Literal (Fin n) => Encoding.literalCode a ≤ Encoding.literalCode b
  let _ : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let _ : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.literalCode_injective (le_antisymm h h')⟩
  unfold literalList Encoding.clauseNumbers
  let e : Literal (Fin n) ↪ ℕ := ⟨Encoding.literalCode, Encoding.literalCode_injective⟩
  have he : C.map e = C.image Encoding.literalCode := Finset.map_eq_image e C
  rw [← he]
  change (C.val.sort _).map Encoding.literalCode = (C.val.map Encoding.literalCode).sort _
  apply Multiset.map_sort
  intro a ha b hb
  rfl

theorem orderedClauses_codes (F : CNF (Fin n)) :
    (orderedClauses F).map Encoding.clauseNumbers = Encoding.cnfNumbers F := by
  let r := fun C D : Clause (Fin n) => Encoding.clauseNumbers C ≤ Encoding.clauseNumbers D
  let _ : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let _ : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.clauseNumbers_injective (le_antisymm h h')⟩
  unfold orderedClauses Encoding.cnfNumbers
  let e : Clause (Fin n) ↪ List ℕ :=
    ⟨Encoding.clauseNumbers, Encoding.clauseNumbers_injective⟩
  have he : F.map e = F.image Encoding.clauseNumbers := Finset.map_eq_image e F
  rw [← he]
  change (F.val.sort _).map Encoding.clauseNumbers = (F.val.map Encoding.clauseNumbers).sort _
  apply Multiset.map_sort
  intro a ha b hb
  rfl

/-- The numerical payload of the executable input is exactly the canonical
payload specified by `Encoding`, including both sorting conventions. -/
theorem formulaList_codes (F : CNF (Fin n)) :
    (formulaList F).map (List.map Encoding.literalCode) = Encoding.cnfNumbers F := by
  simp only [formulaList, List.map_map, Function.comp_def, literalList_codes]
  exact orderedClauses_codes F

theorem encode_formulaList (F : CNF (Fin n)) :
    encodeRawFormula (formulaList F) = Encoding.encodeCNFBody F := by
  rw [encodeRawFormula, formulaList_codes]
  rfl

theorem formulaList_width (F : CNF (Fin n)) (k : ℕ) (hF : WidthAtMost k F) :
    ExecSunflowerSearch.RawWidthAtMost k (formulaList F) := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  simpa only [literalList_length] using hF D ((mem_orderedClauses F D).mp hD)

end SubexponentialSAT.ExecQuantitativeSparsify

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFCodeTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Exact list transport through literal codes

These equalities preserve clause order and the last-occurrence conventions.
They connect the encoded normalization programs to the typed executable CNF
operations, rather than identifying only their finite-set semantics.
-/

namespace SubexponentialSAT.ExecCNFCodeTransport

open ExecCNF

universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
private theorem filter_map_comm (f : α → β) (p : α → Bool) (q : β → Bool)
    (h : ∀ x, q (f x) = p x) (L : List α) :
    (L.map f).filter q = (L.filter p).map f := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [ h, hx, ih]

@[simp] theorem removeTautologies_map (f : α → β) (hf : Function.Injective f)
    (negα : α → α) (negβ : β → β) (hn : ∀ x, f (negα x) = negβ (f x))
    (F : Formula α) : removeTautologies negβ (F.map (List.map f)) =
      (removeTautologies negα F).map (List.map f) := by
  apply filter_map_comm (List.map f)
  intro C
  simp only [tautology_map f hf negα negβ hn]

@[simp] theorem absorb_map (f : α → β) (hf : Function.Injective f)
    (F : Formula α) : absorb (F.map (List.map f)) = (absorb F).map (List.map f) := by
  unfold absorb
  rw [dedupClauses_map f hf]
  apply filter_map_comm (List.map f)
  intro C
  simp only [List.any_map, Function.comp_def, strictSubset_map f hf]

@[simp] theorem normalize_map (f : α → β) (hf : Function.Injective f)
    (negα : α → α) (negβ : β → β) (hn : ∀ x, f (negα x) = negβ (f x))
    (F : Formula α) : ExecCNF.normalize negβ (F.map (List.map f)) =
      (ExecCNF.normalize negα F).map (List.map f) := by
  simp only [ExecCNF.normalize, cleanLiterals_map f hf,
    removeTautologies_map f hf negα negβ hn, absorb_map f hf]

@[simp] theorem eraseClauses_map (f : α → β) (hf : Function.Injective f)
    (F S : Formula α) : eraseClauses (F.map (List.map f)) (S.map (List.map f)) =
      (eraseClauses F S).map (List.map f) := by
  apply filter_map_comm (List.map f)
  intro C
  simp only [List.any_map, Function.comp_def, equivalent_map f hf]

theorem dedupLiterals_eq_of_nodup (C : Clause α) (hC : C.Nodup) : dedupLiterals C = C := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hC
      have h : ¬ contains x xs = true := by simpa only [contains_true] using hx
      simp only [dedupLiterals, ite_eq_right h, ih hxs]

theorem cleanLiterals_eq_of_nodup (F : Formula α) (hF : ∀ C ∈ F, C.Nodup) :
    cleanLiterals F = F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
      simp only [cleanLiterals, List.map_cons]
      rw [dedupLiterals_eq_of_nodup C (hF C (by simp))]
      congr 1
      exact ih (fun D hD => hF D (by simp [hD]))

@[simp] theorem cleanLiterals_normalize (neg : α → α) (F : Formula α) :
    cleanLiterals (normalize neg F) = normalize neg F :=
  cleanLiterals_eq_of_nodup _ (normalize_literal_nodup neg F)

/-- The extra pass in the typed worklist does not alter order or multiplicity. -/
theorem normalizedInput_eq_normalize {n : ℕ}
    (F : Formula (SAT.Literal (Fin n))) :
    ExecSparsifyWorklist.normalizedInput F = normalize SAT.Literal.negate F := by
  exact cleanLiterals_normalize SAT.Literal.negate F

/-- Exact encoded normalization, including last-occurrence choices and order. -/
theorem normalize_literalCode {n : ℕ} (F : Formula (SAT.Literal (Fin n))) :
    normalize SubexpFrontend.negateCode (F.map (List.map Encoding.literalCode)) =
      (normalize SAT.Literal.negate F).map (List.map Encoding.literalCode) :=
  normalize_map Encoding.literalCode Encoding.literalCode_injective
    SAT.Literal.negate SubexpFrontend.negateCode SubexpFrontend.literalCode_negate F

/-- This is the list-level interface consumed by the actual normalizer. -/
theorem normalizedInput_literalCode {n : ℕ} (F : Formula (SAT.Literal (Fin n))) :
    (ExecSparsifyWorklist.normalizedInput F).map (List.map Encoding.literalCode) =
      normalize SubexpFrontend.negateCode (F.map (List.map Encoding.literalCode)) := by
  rw [normalizedInput_eq_normalize, normalize_literalCode]

theorem petal_filter_set (C H : Clause α) :
    clauseSet (C.filter (fun x => !decide (x ∈ H))) = clauseSet C \ clauseSet H := by
  ext x
  simp [clauseSet]

theorem petal_family_set (G : Formula α) (H : Clause α) :
    formulaSet (G.map (fun C => C.filter (fun x => !decide (x ∈ H)))) =
      (formulaSet G).image (fun C => C \ clauseSet H) := by
  ext D
  constructor
  · intro hD
    obtain ⟨C, hC, he⟩ := mem_formulaSet.mp hD
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    exact Finset.mem_image.mpr ⟨clauseSet A, mem_formulaSet.mpr ⟨A, hA, rfl⟩,
      (petal_filter_set A H).symm.trans he⟩
  · intro hD
    obtain ⟨C, hC, he⟩ := Finset.mem_image.mp hD
    obtain ⟨A, hA, rfl⟩ := mem_formulaSet.mp hC
    exact mem_formulaSet.mpr ⟨A.filter (fun x => !decide (x ∈ H)),
      List.mem_map.mpr ⟨A, hA, rfl⟩, (petal_filter_set A H).trans he⟩

end SubexponentialSAT.ExecCNFCodeTransport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecLiteralDedupProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.absorb_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.eraseClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.normalize_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.removeTautologies_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual stable literal deduplication

The fixed program tests each record against the remaining records, retains its
last occurrence, and restores record order. All membership, copy, emission,
and reversal calls are concrete finite programs with measured executions.
-/

namespace SubexponentialSAT.ExecLiteralDedupProgram

open BitProgram StructuredCalls

theorem copySuffix_eval (d : Data) (htmp : d.stacks 7 = []) :
    Eval copySuffix (7 * (d.stacks 0).length + 5) d (copied d) := by
  apply Eval.call
  simpa [copySuffixProgram, copied, StructuredProgram.State.withPC] using
    ListRegisterProgram.copy_run (r := 10) (s := 8) 0 3 7 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp

theorem emitReg_injective : Function.Injective emitReg := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [emitReg]

theorem emitStack_injective : Function.Injective emitStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [emitStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stackValues =>
      unfold embedState
      congr 1
      · funext i
        by_cases h : ∃ j, reg j = i
        · obtain ⟨j, rfl⟩ := h
          exact hr.extend_apply _ _ _
        · exact Function.extend_apply' _ _ _ h
      · funext i
        by_cases h : ∃ j, stk j = i
        · obtain ⟨j, rfl⟩ := h
          exact hs.extend_apply _ _ _
        · exact Function.extend_apply' _ _ _ h

theorem emitCall_eval (selected : Bool) (bits : List Bool) (d : Data)
    (hquery : d.stacks 1 = bits.reverse) (hselected : d.regs 9 = selected) :
    ∃ e : Data,
      Eval emitCall (SubexpNormalizeProgram.emitIfSelectedSteps selected bits + 1) d e ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = (if selected then true :: (Encoding.frame bits ++ d.stacks 2) else d.stacks 2) ∧
      e.stacks 3 = d.stacks 3 ∧ e.stacks 4 = d.stacks 4 ∧
      e.stacks 5 = d.stacks 5 ∧ e.stacks 6 = d.stacks 6 ∧ e.stacks 7 = d.stacks 7 ∧
      e.regs 7 = false ∧ e.regs 8 = true ∧ e.regs 9 = false := by
  let a : State 3 4 := ⟨d.regs ∘ emitReg, d.stacks ∘ emitStack⟩
  have ha : a = SubexpNormalizeProgram.filterState (d.regs 7) (d.regs 8) selected
      (d.stacks 0) (d.stacks 7) (d.stacks 2) bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [ emitReg, hselected]
    · funext i
      fin_cases i <;> simp [ emitStack, hquery]
  have ht := SubexpNormalizeProgram.emitIfSelected_trace selected bits
    (d.stacks 0) (d.stacks 7) (d.stacks 2) (d.regs 7) (d.regs 8)
  rw [← ha] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.emitIfSelectedProgram
    emitReg emitStack d emitReg_injective emitStack_injective ht
  rw [embed_restricted emitReg emitStack emitReg_injective emitStack_injective d] at he
  let b := SubexpNormalizeProgram.filterState false true false
    (d.stacks 0) (d.stacks 7)
    (if selected then true :: (Encoding.frame bits ++ d.stacks 2) else d.stacks 2) []
  let e := embedState emitReg emitStack d b
  have hstack (i : Fin 4) : e.stacks (emitStack i) = b.stacks i :=
    embedState_stack _ _ _ _ emitStack_injective i
  have hreg (i : Fin 3) : e.regs (emitReg i) = b.regs i :=
    embedState_register _ _ _ _ emitReg_injective i
  refine ⟨e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hstack 0
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hstack 3
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hstack 2
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hstack 1
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hreg 0
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hreg 1
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hreg 2

theorem selectMissing_eval (d : Data) : Eval selectMissing 1 d (selectedState d) := by
  apply Eval.base
  simpa [selectedState, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
    StructuredProgram.Eval.atom (StructuredProgram.Atom.bnot (r := 10) (s := 8) 9 4) d

theorem callback_eval (bits : List Bool) (rest : List (List Bool)) (d : Data)
    (hsource : d.stacks 0 = Encoding.encodeList id rest)
    (hquery : d.stacks 1 = bits.reverse) (hclean : Clean d) :
    ∃ n ≤ callbackBound bits rest, ∃ e : Data, Eval callback n d e ∧ Clean e ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = (if bits ∈ rest then d.stacks 2
        else true :: (Encoding.frame bits ++ d.stacks 2)) ∧
      e.regs 7 = false ∧ e.regs 8 = true ∧ e.regs 9 = false := by
  rcases hclean with ⟨h3, h4, h5, h6, h7⟩
  obtain ⟨m, hm, e, he, hanswer, hresidual, houtput, hquery', hcopy, htmp,
      hsource', hacc, hscratch, htag, hpresent, hfound⟩ :=
    ExecCNFSubset.memberCall_eval bits rest (copied d)
      (by simp [copied, StackRoutines.copyStacks, hsource, h3])
      (by simpa [copied, StackRoutines.copyStacks] using hquery)
      (by simpa [copied, StackRoutines.copyStacks] using h4)
      (by simpa [copied, StackRoutines.copyStacks] using h5)
      (by simpa [copied, StackRoutines.copyStacks] using h6)
  let c₁ := ExecCNFSubset.cleared 3 (selectedState e)
  let c₂ := ExecCNFSubset.cleared 4 c₁
  have cq : c₂.stacks 1 = bits.reverse := by
    simpa [c₂, c₁, ExecCNFSubset.cleared, selectedState, StackRoutines.clearStacks] using hquery'
  have cs : c₂.regs 9 = !(decide (bits ∈ rest)) := by
    simp [c₂, c₁, selectedState, readRegs, hanswer]
  obtain ⟨f, hf, fs, fp, fo, f3, f4, f5, f6, f7, ft, fpr, ff⟩ :=
    emitCall_eval (!(decide (bits ∈ rest))) bits c₂ cq cs
  let steps := (7 * (d.stacks 0).length + 5) +
    (m + (1 + ((2 * (e.stacks 3).length + 3) +
      ((2 * (c₁.stacks 4).length + 3) +
        (SubexpNormalizeProgram.emitIfSelectedSteps (!(decide (bits ∈ rest))) bits + 1)))))
  have hlen4 : (c₁.stacks 4).length = 1 := by
    simp [c₁, selectedState, StackRoutines.clearStacks, houtput]
  have hemit := SubexpNormalizeProgram.emitIfSelected_steps_le (!(decide (bits ∈ rest))) bits
  refine ⟨steps, ?_, f, ?_, ?_, ?_, fp, ?_, ft, fpr, ff⟩
  · dsimp [steps, callbackBound]
    rw [hsource, hlen4]
    nlinarith
  · exact Eval.seq (copySuffix_eval d h7) (Eval.seq he (Eval.seq (selectMissing_eval e)
      (Eval.seq (ExecCNFSubset.clear_eval 3 (selectedState e))
        (Eval.seq (ExecCNFSubset.clear_eval 4 c₁) hf))))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [c₂, c₁, ExecCNFSubset.cleared, StackRoutines.clearStacks] using f3
    · simpa [c₂, ExecCNFSubset.cleared, StackRoutines.clearStacks] using f4
    · simpa [c₂, c₁, ExecCNFSubset.cleared, selectedState, StackRoutines.clearStacks, hcopy] using f5
    · simpa [c₂, c₁, ExecCNFSubset.cleared, selectedState, StackRoutines.clearStacks, htmp] using f6
    · simpa [c₂, c₁, ExecCNFSubset.cleared, selectedState, StackRoutines.clearStacks,
        hscratch, copied, StackRoutines.copyStacks, h7] using f7
  · simpa [c₂, c₁, ExecCNFSubset.cleared, selectedState, StackRoutines.clearStacks,
      hsource', copied, StackRoutines.copyStacks] using fs
  · simpa [c₂, c₁, ExecCNFSubset.cleared, selectedState, StackRoutines.clearStacks,
      hacc, copied, StackRoutines.copyStacks] using fo

theorem callback_state_eval (bits : List Bool) (rest : List (List Bool))
    (base : Data) (valid : Clean base) :
    ∃ (n : ℕ) (next : Data), n ≤ callbackBound bits rest ∧ Clean next ∧
      next.stacks 2 = (if bits ∈ rest then base.stacks 2
        else true :: (Encoding.frame bits ++ base.stacks 2)) ∧
      Eval callback n
        (RecordPrograms.state ports base false true false (Encoding.encodeList id rest) bits.reverse)
        (RecordPrograms.state ports next false true false (Encoding.encodeList id rest) []) := by
  let d := RecordPrograms.state ports base false true false (Encoding.encodeList id rest) bits.reverse
  obtain ⟨n, hn, next, he, hclean, hs, hp, ho, ht, hpr, hf⟩ :=
    callback_eval bits rest d (by simp [d, RecordPrograms.state ])
      (by simp [d, RecordPrograms.state ])
      ((clean_state _ _ _ _ _ _).mpr valid)
  have hs' : next.stacks 0 = Encoding.encodeList id rest := by
    simpa [d, RecordPrograms.state, ports] using hs
  have hend : RecordPrograms.state ports next false true false (Encoding.encodeList id rest) [] = next :=
    RecordPrograms.state_eq_self ports next false true false _ [] ht hpr hf hs' hp
  refine ⟨n, next, hn, hclean, ?_, ?_⟩
  · simpa [d] using ho
  · rw [hend]
    exact he

theorem loop_run (records acc : List (List Bool)) (base : Data)
    (valid : Clean base) (hacc : base.stacks 2 = Encoding.encodeList id acc) :
    ∃ (n : ℕ) (next : Data), n ≤ 1 + budget records ∧ Clean next ∧
      next.stacks 2 = Encoding.encodeList id ((ExecCNF.dedupLiterals records).reverse ++ acc) ∧
      Eval (RecordPrograms.loop ports callback) n
        (RecordPrograms.afterTag ports base records [])
        (RecordPrograms.state ports next false true false [] []) := by
  induction records generalizing base acc with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, ?_, ?_⟩
      · simpa [ExecCNF.dedupLiterals] using hacc
      · apply Eval.while_false
        change false = false
        rfl
  | cons bits rest ih =>
      obtain ⟨n, middle, hn, hmiddle, hout, hc⟩ := callback_state_eval bits rest base valid
      let acc' := if bits ∈ rest then acc else bits :: acc
      have hacc' : middle.stacks 2 = Encoding.encodeList id acc' := by
        by_cases hm : bits ∈ rest
        · simpa [acc', hm, hacc] using hout
        · simpa [acc', hm, hacc, Encoding.encodeList] using hout
      obtain ⟨m, next, hm, hnext, hresult, hrest⟩ := ih acc' middle hmiddle hacc'
      have hreader : Eval (RecordPrograms.reader ports) (6 * bits.length + 4)
          (RecordPrograms.afterTag ports base (bits :: rest) [])
          (RecordPrograms.state ports base false true false (Encoding.encodeList id rest) bits.reverse) := by
        simpa [RecordPrograms.afterTag] using
          RecordPrograms.reader_eval ports base bits (Encoding.encodeList id rest) [] true true false
      have hbranch : Eval
          (.ite ports.found (RecordPrograms.atom (.set ports.tag false))
            (RecordPrograms.atom (.pop ports.source ports.tag ports.present))) 2
          (RecordPrograms.state ports middle false true false (Encoding.encodeList id rest) [])
          (RecordPrograms.afterTag ports middle rest []) := by
        apply Eval.ite_false (by change false = false; rfl)
        simpa using RecordPrograms.pop_list_eval ports middle rest [] false true
      have hbody := Eval.seq hreader (Eval.seq hc hbranch)
      have hrun := Eval.while_true (body := RecordPrograms.body ports callback)
        (by change true = true; rfl) hbody hrest
      refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext, ?_, hrun⟩
      · simp only [budget]
        omega
      · by_cases hmem : bits ∈ rest
        · have hc' := (ExecCNF.contains_true bits rest).mpr hmem
          simpa [ExecCNF.dedupLiterals, hc', acc', hmem] using hresult
        · have hc' : ExecCNF.contains bits rest ≠ true := by
            intro h
            exact hmem ((ExecCNF.contains_true bits rest).mp h)
          simpa [ExecCNF.dedupLiterals, hc', acc', hmem, List.reverse_cons,
            List.append_assoc] using hresult

theorem scan_eval (records acc : List (List Bool)) (base : Data)
    (valid : Clean base) (hacc : base.stacks 2 = Encoding.encodeList id acc) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data), n ≤ 3 + budget records ∧ Clean next ∧
      next.stacks 2 = Encoding.encodeList id ((ExecCNF.dedupLiterals records).reverse ++ acc) ∧
      Eval scan n (RecordPrograms.state ports base v pr f (Encoding.encodeList id records) [])
        (RecordPrograms.state ports next false true false [] []) := by
  obtain ⟨n, next, hn, hnext, hout, hloop⟩ := loop_run records acc base valid hacc
  refine ⟨1 + (1 + n), next, by omega, hnext, hout, ?_⟩
  apply Eval.seq (RecordPrograms.set_found_eval ports base v pr f false _ [])
  apply Eval.seq _ hloop
  simpa using RecordPrograms.pop_list_eval ports base records [] v pr

theorem budget_le (records : List (List Bool)) :
    budget records ≤ 100 * (Encoding.encodeList id records).length ^ 2 := by
  induction records with
  | nil => simp [budget]
  | cons bits rest ih =>
      simp only [budget, callbackBound, Encoding.length_encodeList_cons, id_eq]
      nlinarith [Nat.zero_le (bits.length * bits.length),
        Nat.zero_le (bits.length * (Encoding.encodeList id rest).length)]

theorem encoded_dedup_length_le (records : List (List Bool)) :
    (Encoding.encodeList id (ExecCNF.dedupLiterals records)).length ≤
      (Encoding.encodeList id records).length := by
  induction records with
  | nil => rfl
  | cons bits rest ih =>
      unfold ExecCNF.dedupLiterals
      split
      · simp only [Encoding.length_encodeList_cons, id_eq]
        omega
      · simpa only [Encoding.length_encodeList_cons, id_eq] using
          Nat.add_le_add_left ih (2 * bits.length + 2)

theorem reverseStack_injective : Function.Injective reverseStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [reverseStack]

theorem reverseCall_eval (records acc : List (List Bool)) (d : Data)
    (hsource : d.stacks 2 = Encoding.encodeList id records)
    (houtput : d.stacks 0 = Encoding.encodeList id acc) (hpayload : d.stacks 1 = []) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length, ∃ e : Data,
      Eval reverseCall n d e ∧
      e.stacks 0 = Encoding.encodeList id (records.reverse ++ acc) ∧
      e.stacks 1 = [] ∧ e.stacks 2 = [] ∧
      e.stacks 3 = d.stacks 3 ∧ e.stacks 4 = d.stacks 4 ∧
      e.stacks 5 = d.stacks 5 ∧ e.stacks 6 = d.stacks 6 ∧ e.stacks 7 = d.stacks 7 := by
  let a : State 3 4 := ⟨d.regs ∘ emitReg, d.stacks ∘ reverseStack⟩
  have ha : a = SubexpNormalizeProgram.filterState (d.regs 7) (d.regs 8) (d.regs 9)
      (Encoding.encodeList id records) (d.stacks 7) (Encoding.encodeList id acc) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [ emitReg ]
    · funext i
      fin_cases i <;> simp [ reverseStack,
        hsource, houtput, hpayload]
  obtain ⟨n, hn, ht⟩ := SubexpNormalizeProgram.reverseRecords_runsIn records acc []
    (d.stacks 7) (d.regs 7) (d.regs 8) (d.regs 9)
  simp only [List.append_nil] at ht
  rw [← ha] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.reverseRecordsProgram
    emitReg reverseStack d emitReg_injective reverseStack_injective ht
  rw [embed_restricted emitReg reverseStack emitReg_injective reverseStack_injective d] at he
  let b := SubexpNormalizeProgram.filterState false true false [] (d.stacks 7)
    (Encoding.encodeList id (records.reverse ++ acc)) []
  let e := embedState emitReg reverseStack d b
  have hstack (i : Fin 4) : e.stacks (reverseStack i) = b.stacks i :=
    embedState_stack _ _ _ _ reverseStack_injective i
  refine ⟨n, hn, e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 2
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 3
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 0
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 1

theorem pushFalse_eval (stack : Fin 8) (d : Data) : Eval (pushFalse stack) 2 d (pushed stack d) := by
  let middle : Data := ⟨Function.update d.regs 0 false, d.stacks⟩
  have h₁ : Eval (RecordPrograms.atom (.set 0 false)) 1 d middle := by
    apply Eval.base
    simpa [middle, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.set (r := 10) (s := 8) 0 false) d
  have h₂ : Eval (RecordPrograms.atom (.push stack 0)) 1 middle (pushed stack d) := by
    apply Eval.base
    simpa [middle, pushed, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 10) (s := 8) stack 0) middle
  exact Eval.seq h₁ h₂

theorem encoded_reverse_length (records : List (List Bool)) :
    (Encoding.encodeList id records.reverse).length = (Encoding.encodeList id records).length := by
  change (ProgramEncoding.encodeRecords records.reverse).length =
    (ProgramEncoding.encodeRecords records).length
  simp [ProgramEncoding.encodeRecords_length, List.map_reverse]

theorem dedup_eval (records : List (List Bool)) (d : Data)
    (hsource : d.stacks 0 = Encoding.encodeList id records) (hready : Ready d) :
    ∃ n ≤ 100 * (Encoding.encodeList id records).length ^ 2 +
        10 * (Encoding.encodeList id records).length + 7,
      ∃ e : Data, Eval dedup n d e ∧ Ready e ∧
        e.stacks 0 = Encoding.encodeList id (ExecCNF.dedupLiterals records) := by
  rcases hready with ⟨hclean, hpayload, houtput⟩
  let a := pushed 2 d
  have ha : Clean a := by simpa [a, pushed, Clean] using hclean
  have hao : a.stacks 2 = Encoding.encodeList id [] := by simp [a, pushed, houtput, Encoding.encodeList]
  obtain ⟨n, next, hn, hnext, hout, hs⟩ := scan_eval records [] a ha hao
    (a.regs 7) (a.regs 8) (a.regs 9)
  have hstart : RecordPrograms.state ports a (a.regs 7) (a.regs 8) (a.regs 9)
      (Encoding.encodeList id records) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [a, pushed] using hsource
    · simpa [a, pushed] using hpayload
  rw [hstart] at hs
  let b := RecordPrograms.state ports next false true false [] []
  let c := pushed 0 b
  have hc : Clean c := by simpa [c, pushed, b, Clean, RecordPrograms.state, ports] using hnext
  have hc2 : c.stacks 2 = Encoding.encodeList id (ExecCNF.dedupLiterals records).reverse := by
    simpa [c, pushed, b] using hout
  have hc0 : c.stacks 0 = Encoding.encodeList id [] := by
    simp [c, pushed, b, RecordPrograms.state, Encoding.encodeList]
  have hc1 : c.stacks 1 = [] := by simp [c, pushed, b, RecordPrograms.state ]
  obtain ⟨m, hm, e, he, he0, he1, he2, he3, he4, he5, he6, he7⟩ :=
    reverseCall_eval (ExecCNF.dedupLiterals records).reverse [] c hc2 hc0 hc1
  have hcost := budget_le records
  have hlength := encoded_dedup_length_le records
  rw [encoded_reverse_length] at hm
  refine ⟨2 + (n + (2 + m)), ?_, e, ?_, ?_, ?_⟩
  · omega
  · exact Eval.seq (pushFalse_eval 2 d) (Eval.seq hs (Eval.seq (pushFalse_eval 0 b) he))
  · refine ⟨?_, he1, he2⟩
    rcases hc with ⟨hc3, hc4, hc5, hc6, hc7⟩
    exact ⟨he3.trans hc3, he4.trans hc4, he5.trans hc5, he6.trans hc6, he7.trans hc7⟩
  · simpa using he0

theorem dedup_runsIn (records : List (List Bool)) (d : Data)
    (hsource : d.stacks 0 = Encoding.encodeList id records) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 0 = Encoding.encodeList id (ExecCNF.dedupLiterals records) ∧
      RunsIn dedupProgram (120 * ((Encoding.encodeList id records).length + 1) ^ 2)
        (d.withPC (some dedupProgram.entry)) (e.withPC none) := by
  obtain ⟨n, hn, e, he, hready', hout⟩ := dedup_eval records d hsource hready
  refine ⟨e, hready', hout, n + 1, ?_, compiled_halt_trace he 0 0⟩
  nlinarith

theorem dedup_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (xs : List α) :
    ExecCNF.dedupLiterals (xs.map f) = (ExecCNF.dedupLiterals xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hm : ExecCNF.contains (f x) (xs.map f) = true ↔
          ExecCNF.contains x xs = true := by
        rw [ExecCNF.contains_true, ExecCNF.contains_true, List.mem_map]
        constructor
        · rintro ⟨y, hy, h⟩
          exact hf h ▸ hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      by_cases h : ExecCNF.contains x xs = true
      · have h' := hm.mpr h
        simp [ExecCNF.dedupLiterals, h, h', ih]
      · have h' : ExecCNF.contains (f x) (xs.map f) ≠ true := fun hx => h (hm.mp hx)
        simp [ExecCNF.dedupLiterals, h, h', ih]

theorem encode_nat_records (xs : List ℕ) :
    Encoding.encodeList id (xs.map Encoding.encodeNat) = Encoding.encodeList Encoding.encodeNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Encoding.encodeList, ih]

/-- On actual unary literal fields, the result is precisely the executable
CNF normalizer's stable, last-occurrence literal deduplication. -/
theorem literal_runsIn (clause : List ℕ) (d : Data)
    (hsource : d.stacks 0 = Encoding.encodeList Encoding.encodeNat clause) (hready : Ready d) :
    ∃ e : Data, Ready e ∧
      e.stacks 0 = Encoding.encodeList Encoding.encodeNat (ExecCNF.dedupLiterals clause) ∧
      RunsIn dedupProgram
        (120 * ((Encoding.encodeList Encoding.encodeNat clause).length + 1) ^ 2)
        (d.withPC (some dedupProgram.entry)) (e.withPC none) := by
  have hs : d.stacks 0 = Encoding.encodeList id (clause.map Encoding.encodeNat) := by
    simpa only [encode_nat_records] using hsource
  obtain ⟨e, he, hout, hr⟩ := dedup_runsIn (clause.map Encoding.encodeNat) d hs hready
  rw [dedup_map Encoding.encodeNat Encoding.encodeNat_injective, encode_nat_records] at hout
  exact ⟨e, he, hout, by simpa only [encode_nat_records] using hr⟩

end SubexponentialSAT.ExecLiteralDedupProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseDedupProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# A fixed program for last-occurrence clause deduplication

The current clause is compared with the unread suffix using actual set
equivalence of its literal records. The suffix copy is cleared after each
query, and the final record reversal restores the prescribed clause order.
-/

namespace SubexponentialSAT.ExecClauseDedupProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram (Regs Data state reset flags)

theorem clean_canonical (regs : Regs) (source output payload : List Bool) :
    Clean (state regs [] [] [] source output payload) := by
  intro i
  fin_cases i <;> rfl

theorem eq_canonical (d : Data) (hc : Clean d) :
    d = state d.regs [] [] [] (d.stacks 13) (d.stacks 14) (d.stacks 15) := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> first
    | exact hc 0
    | exact hc 1
    | exact hc 2
    | exact hc 3
    | exact hc 4
    | exact hc 5
    | exact hc 6
    | exact hc 7
    | exact hc 8
    | exact hc 9
    | exact hc 10
    | exact hc 11
    | exact hc 12
    | rfl

theorem copySuffix_eval (regs : Regs) (source output payload : List Bool) :
    Eval copySuffix (7 * source.length + 5)
      (state regs [] [] [] source output payload)
      (state (reset regs) [] [] source source output payload) := by
  have h := ListRegisterProgram.copy_run (r := 15) (s := 16)
    13 12 9 0 1 (by decide) (by decide) (by decide) (by decide)
    regs (state regs [] [] [] source output payload).stacks (by rfl)
  have hs : StackRoutines.copyStacks 13 12
      (state regs [] [] [] source output payload).stacks =
      (state (reset regs) [] [] source source output payload).stacks := by
    funext i
    fin_cases i <;> simp [StackRoutines.copyStacks, state]
  rw [hs] at h
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC, state, reset] using h

theorem clearMaster_eval (regs : Regs) (master source output payload : List Bool) :
    Eval (ExecClauseFiltersProgram.clear 12) (2 * master.length + 3)
      (state regs [] [] master source output payload)
      (state (reset regs) [] [] [] source output payload) := by
  have heq : ExecClauseFiltersProgram.cleared 12 (state regs [] [] master source output payload) =
      state (reset regs) [] [] [] source output payload := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.clearStacks]
  have h := ExecClauseFiltersProgram.clear_eval 12
    (state regs [] [] master source output payload)
  rw [heq] at h
  simpa [state] using h

theorem equivalent_comm {α : Type*} [DecidableEq α] (C D : List α) :
    ExecCNF.equivalent C D = ExecCNF.equivalent D C := by
  exact Bool.and_comm _ _

theorem any_equivalent (rest : Formula) (clause : Clause) :
    rest.any (fun C => ExecClauseRelationScan.test .equivalent C clause) =
      rest.any (fun C => ExecCNF.equivalent clause C) := by
  congr 1
  funext C
  exact equivalent_comm C clause

theorem callback_canonical (rest : Formula) (clause : Clause) (regs : Regs)
    (output : List Bool) :
    ∃ (n : ℕ) (rf : Regs), n ≤ callbackBound rest clause ∧
      rf 0 = false ∧ rf 1 = false ∧ rf 14 = false ∧
      Eval callback n
        (state regs [] [] [] (encodeFormula rest) output (encodeClause clause).reverse)
        (state rf [] [] [] (encodeFormula rest)
          (if rest.any (fun C => ExecCNF.equivalent clause C) then output
            else true :: (Encoding.frame (encodeClause clause) ++ output)) []) := by
  obtain ⟨n, rf, hn, h0, h1, h14, he⟩ :=
    ExecClauseFiltersProgram.callback_eval .equivalent rest clause (reset regs)
      (encodeFormula rest) output
  rw [any_equivalent] at he
  have hout : (if !(rest.any (fun C => ExecCNF.equivalent clause C)) then
      true :: (Encoding.frame (encodeClause clause) ++ output) else output) =
      (if rest.any (fun C => ExecCNF.equivalent clause C) then output
        else true :: (Encoding.frame (encodeClause clause) ++ output)) := by
    cases rest.any (fun C => ExecCNF.equivalent clause C) <;> rfl
  rw [hout] at he
  refine ⟨(7 * (encodeFormula rest).length + 5) + (n + (2 * (encodeFormula rest).length + 3)),
    reset rf, ?_, ?_, ?_, ?_, ?_⟩
  · unfold callbackBound
    omega
  · simp [reset, readRegs]
  · simp [reset, readRegs]
  · simpa [reset, readRegs] using h14
  · exact Eval.seq (copySuffix_eval regs _ _ _) (Eval.seq he (clearMaster_eval rf _ _ _ _))

theorem callback_state_eval (rest : Formula) (clause : Clause) (base : Data)
    (hc : Clean base) :
    ∃ (n : ℕ) (next : Data), n ≤ callbackBound rest clause ∧ Clean next ∧
      next.stacks 14 = (if rest.any (fun C => ExecCNF.equivalent clause C) then base.stacks 14
        else true :: (Encoding.frame (encodeClause clause) ++ base.stacks 14)) ∧
      Eval callback n
        (RecordPrograms.state ports base false true false (encodeFormula rest) (encodeClause clause).reverse)
        (RecordPrograms.state ports next false false false (encodeFormula rest) []) := by
  let d := RecordPrograms.state ports base false true false (encodeFormula rest) (encodeClause clause).reverse
  have hd : Clean d := (clean_state _ _ _ _ _ _).mpr hc
  have hrepr : d = state d.regs [] [] [] (encodeFormula rest) (base.stacks 14)
      (encodeClause clause).reverse := by
    simpa [d, RecordPrograms.state, ports] using eq_canonical d hd
  obtain ⟨n, rf, hn, h0, h1, h14, he⟩ := callback_canonical rest clause d.regs (base.stacks 14)
  rw [← hrepr] at he
  let next := state rf [] [] [] (encodeFormula rest)
    (if rest.any (fun C => ExecCNF.equivalent clause C) then base.stacks 14
      else true :: (Encoding.frame (encodeClause clause) ++ base.stacks 14)) []
  have hend : RecordPrograms.state ports next false false false (encodeFormula rest) [] = next :=
    RecordPrograms.state_eq_self ports next false false false _ [] h0 h1 h14 rfl rfl
  refine ⟨n, next, hn, clean_canonical _ _ _ _, rfl, ?_⟩
  rw [hend]
  exact he

theorem encodeFormula_records (formula : Formula) :
    encodeFormula formula = Encoding.encodeList id (formula.map encodeClause) := by
  induction formula with
  | nil => rfl
  | cons clause rest ih =>
      exact congrArg (fun tail => true :: (Encoding.frame (encodeClause clause) ++ tail)) ih

theorem loop_run (formula : Formula) (acc : List (List Bool)) (base : Data)
    (hc : Clean base) (hacc : base.stacks 14 = Encoding.encodeList id acc) :
    ∃ (n : ℕ) (next : Data), n ≤ 1 + budget formula ∧ Clean next ∧
      next.stacks 14 = Encoding.encodeList id (((ExecCNF.dedupClauses formula).map encodeClause).reverse ++ acc) ∧
      Eval (RecordPrograms.loop ports callback) n
        (RecordPrograms.afterTag ports base (formula.map encodeClause) [])
        (RecordPrograms.state ports next false true false [] []) := by
  induction formula generalizing base acc with
  | nil =>
      refine ⟨1, base, by simp [budget], hc, ?_, ?_⟩
      · simpa [ExecCNF.dedupClauses] using hacc
      · apply Eval.while_false
        simp [RecordPrograms.afterTag]
  | cons clause rest ih =>
      obtain ⟨n, middle, hn, hmiddle, hout, he⟩ := callback_state_eval rest clause base hc
      let acc' := if rest.any (fun C => ExecCNF.equivalent clause C) then acc else encodeClause clause :: acc
      have hacc' : middle.stacks 14 = Encoding.encodeList id acc' := by
        cases h : rest.any (fun C => ExecCNF.equivalent clause C) <;>
          simpa [acc', h, hacc, Encoding.encodeList] using hout
      obtain ⟨m, next, hm, hnext, hresult, hrest⟩ := ih acc' middle hmiddle hacc'
      have hreader : Eval (RecordPrograms.reader ports) (6 * (encodeClause clause).length + 4)
          (RecordPrograms.afterTag ports base ((clause :: rest).map encodeClause) [])
          (RecordPrograms.state ports base false true false (encodeFormula rest) (encodeClause clause).reverse) := by
        simpa [RecordPrograms.afterTag, ← encodeFormula_records] using RecordPrograms.reader_eval ports base
          (encodeClause clause) (Encoding.encodeList id (rest.map encodeClause)) [] true true false
      have hbranch : Eval
          (.ite ports.found (RecordPrograms.atom (.set ports.tag false))
            (RecordPrograms.atom (.pop ports.source ports.tag ports.present))) 2
          (RecordPrograms.state ports middle false false false (encodeFormula rest) [])
          (RecordPrograms.afterTag ports middle (rest.map encodeClause) []) := by
        apply Eval.ite_false (by simp)
        simpa [← encodeFormula_records] using RecordPrograms.pop_list_eval ports middle
          (rest.map encodeClause) [] false false
      have hbody := Eval.seq hreader (Eval.seq he hbranch)
      have hrun := Eval.while_true (body := RecordPrograms.body ports callback)
        (by simp [RecordPrograms.afterTag]) hbody hrest
      refine ⟨(6 * (encodeClause clause).length + 4 + (n + 2)) + m + 1,
        next, ?_, hnext, ?_, hrun⟩
      · simp only [budget]
        omega
      · cases h : rest.any (fun C => ExecCNF.equivalent clause C) <;>
          simpa [ExecCNF.dedupClauses, h, acc', List.reverse_cons, List.append_assoc] using hresult

theorem scan_eval (formula : Formula) (acc : List (List Bool)) (base : Data)
    (hc : Clean base) (hacc : base.stacks 14 = Encoding.encodeList id acc) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data), n ≤ 3 + budget formula ∧ Clean next ∧
      next.stacks 14 = Encoding.encodeList id (((ExecCNF.dedupClauses formula).map encodeClause).reverse ++ acc) ∧
      Eval scan n (RecordPrograms.state ports base v pr f (encodeFormula formula) [])
        (RecordPrograms.state ports next false true false [] []) := by
  obtain ⟨n, next, hn, hnext, hout, hloop⟩ := loop_run formula acc base hc hacc
  refine ⟨1 + (1 + n), next, by omega, hnext, hout, ?_⟩
  rw [encodeFormula_records]
  apply Eval.seq (RecordPrograms.set_found_eval ports base v pr f false _ [])
  apply Eval.seq _ hloop
  simpa using RecordPrograms.pop_list_eval ports base (formula.map encodeClause) [] v pr

theorem budget_le (formula : Formula) : budget formula ≤ 1000 * (encodeFormula formula).length ^ 2 := by
  induction formula with
  | nil => simp [budget, encodeFormula]
  | cons clause rest ih =>
      change budget rest ≤ 1000 * (Encoding.encodeList encodeClause rest).length ^ 2 at ih
      simp only [budget, callbackBound, ExecClauseFiltersProgram.callbackBound,
        ExecClauseRelationScan.Preserving.bound, encodeFormula, Encoding.length_encodeList_cons]
      nlinarith [Nat.zero_le ((encodeClause clause).length * (encodeClause clause).length),
        Nat.zero_le ((encodeClause clause).length * (Encoding.encodeList encodeClause rest).length)]

theorem encoded_dedup_length_le (formula : Formula) :
    (encodeFormula (ExecCNF.dedupClauses formula)).length ≤ (encodeFormula formula).length := by
  induction formula with
  | nil => rfl
  | cons clause rest ih =>
      unfold ExecCNF.dedupClauses
      split
      · simp only [encodeFormula, Encoding.length_encodeList_cons]
        exact ih.trans (by simp [encodeFormula])
      · simpa only [encodeFormula, Encoding.length_encodeList_cons] using
          Nat.add_le_add_left ih (2 * (encodeClause clause).length + 2)

theorem reverseCall_eval (records acc : List (List Bool)) (d : Data) (hc : Clean d)
    (hs : d.stacks 14 = Encoding.encodeList id records)
    (ho : d.stacks 13 = Encoding.encodeList id acc) (hp : d.stacks 15 = []) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length, ∃ e : Data,
      Eval reverseCall n d e ∧ Clean e ∧
      e.stacks 13 = Encoding.encodeList id (records.reverse ++ acc) ∧
      e.stacks 14 = [] ∧ e.stacks 15 = [] := by
  have hd : d = ExecClauseFilterReverse.state d.regs
      (Encoding.encodeList id acc) (Encoding.encodeList id records) [] := by
    simpa only [hs, ho, hp, ExecClauseFiltersProgram.state,
      ExecClauseFilterReverse.state] using eq_canonical d hc
  obtain ⟨n, hn, he⟩ := ExecClauseFilterReverse.reverse_eval records acc d.regs
  rw [← hd] at he
  refine ⟨n, hn, _, he, ?_, rfl, rfl, rfl⟩
  exact clean_canonical _ _ _ _

theorem pushFalse_eval (stack : Fin 16) (d : Data) : Eval (pushFalse stack) 2 d (pushed stack d) := by
  let middle : Data := ⟨Function.update d.regs 0 false, d.stacks⟩
  have h₁ : Eval (RecordPrograms.atom (.set 0 false)) 1 d middle := by
    apply Eval.base
    simpa [middle, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.set (r := 15) (s := 16) 0 false) d
  have h₂ : Eval (RecordPrograms.atom (.push stack 0)) 1 middle (pushed stack d) := by
    apply Eval.base
    simpa [middle, pushed, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 15) (s := 16) stack 0) middle
  exact Eval.seq h₁ h₂

theorem ready_iff (d : Data) : Ready d ↔ Clean d ∧ d.stacks 14 = [] ∧ d.stacks 15 = [] := by
  constructor
  · intro h
    exact ⟨fun i => h (workPort i) (workPort_ne_source i), h 14 (by decide), h 15 (by decide)⟩
  · rintro ⟨hc, h14, h15⟩ i hi
    fin_cases i <;> first
      | exact hc 0
      | exact hc 1
      | exact hc 2
      | exact hc 3
      | exact hc 4
      | exact hc 5
      | exact hc 6
      | exact hc 7
      | exact hc 8
      | exact hc 9
      | exact hc 10
      | exact hc 11
      | exact hc 12
      | exact (hi rfl).elim
      | exact h14
      | exact h15

theorem command_eval (formula : Formula) (d : Data)
    (hsource : d.stacks 13 = encodeFormula formula) (hready : Ready d) :
    ∃ n ≤ 1000 * (encodeFormula formula).length ^ 2 + 10 * (encodeFormula formula).length + 7,
      ∃ e : Data, Eval command n d e ∧ Ready e ∧
        e.stacks 13 = encodeFormula (ExecCNF.dedupClauses formula) := by
  rcases (ready_iff d).mp hready with ⟨hclean, houtput, hpayload⟩
  let a := pushed 14 d
  have ha : Clean a := by
    simpa [a, pushed, Clean] using hclean
  have hao : a.stacks 14 = Encoding.encodeList id [] := by
    simp [a, pushed, houtput, Encoding.encodeList]
  obtain ⟨n, next, hn, hnext, hout, hs⟩ := scan_eval formula [] a ha hao
    (a.regs 0) (a.regs 1) (a.regs 14)
  have hstart : RecordPrograms.state ports a (a.regs 0) (a.regs 1) (a.regs 14)
      (encodeFormula formula) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [a, pushed, ports] using hsource
    · simpa [a, pushed, ports] using hpayload
  rw [hstart] at hs
  let b := RecordPrograms.state ports next false true false [] []
  let c := pushed 13 b
  have hc : Clean c := by
    simpa [c, pushed, b, Clean, RecordPrograms.state, ports] using hnext
  have hc14 : c.stacks 14 =
      Encoding.encodeList id ((ExecCNF.dedupClauses formula).map encodeClause).reverse := by
    simpa [c, pushed, b] using hout
  have hc13 : c.stacks 13 = Encoding.encodeList id [] := by
    simp [c, pushed, b, RecordPrograms.state, ports, Encoding.encodeList]
  have hc15 : c.stacks 15 = [] := by
    simp [c, pushed, b, RecordPrograms.state, ports]
  obtain ⟨m, hm, e, he, hce, he13, he14, he15⟩ :=
    reverseCall_eval ((ExecCNF.dedupClauses formula).map encodeClause).reverse [] c hc hc14 hc13 hc15
  have hcost := budget_le formula
  have hlength := encoded_dedup_length_le formula
  rw [ExecLiteralDedupProgram.encoded_reverse_length, ← encodeFormula_records] at hm
  refine ⟨2 + (n + (2 + m)), ?_, e, ?_, (ready_iff e).mpr ⟨hce, he14, he15⟩, ?_⟩
  · omega
  · exact Eval.seq (pushFalse_eval 14 d) (Eval.seq hs (Eval.seq (pushFalse_eval 13 b) he))
  · simpa only [List.reverse_reverse, List.append_nil, ← encodeFormula_records] using he13

theorem generic_runsIn (formula : Formula) (d : Data)
    (hsource : d.stacks 13 = encodeFormula formula) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 13 = encodeFormula (ExecCNF.dedupClauses formula) ∧
      RunsIn program (1200 * ((encodeFormula formula).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  obtain ⟨n, hn, e, he, hready', hout⟩ := command_eval formula d hsource hready
  refine ⟨e, hready', hout, n + 1, ?_, compiled_halt_trace he 13 13⟩
  nlinarith

theorem dedup_codes (formula : List (List ℕ)) :
    ExecCNF.dedupClauses (ExecClauseRelationScan.codeFormula formula) =
      ExecClauseRelationScan.codeFormula (ExecCNF.dedupClauses formula) :=
  ExecCNFCodeTransport.dedupClauses_map Encoding.encodeNat Encoding.encodeNat_injective formula

/-- The fixed program implements precisely the executable normalizer's
last-occurrence clause deduplication, including differently ordered clauses. -/
theorem program_runsIn (formula : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode formula) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 13 = formulaCode (ExecCNF.dedupClauses formula) ∧
      RunsIn program (1200 * ((formulaCode formula).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  have hs : d.stacks 13 = encodeFormula (ExecClauseRelationScan.codeFormula formula) := by
    simpa only [formulaCode, ExecClauseRelationScan.encodeFormula_codes] using hsource
  obtain ⟨e, he, hout, hr⟩ := generic_runsIn (ExecClauseRelationScan.codeFormula formula) d hs hready
  rw [dedup_codes, ExecClauseRelationScan.encodeFormula_codes] at hout
  exact ⟨e, he, hout, by
    simpa only [formulaCode, ExecClauseRelationScan.encodeFormula_codes] using hr⟩

end SubexponentialSAT.ExecClauseDedupProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCleanLiteralsProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.absorb_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_normalize _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.eraseClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.normalize_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.removeTautologies_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual clausewise literal cleanup

Each framed clause is decoded, passed to the fixed literal-deduplication
program, and framed again. An outer record reversal restores clause order.
The finite control is independent of the input formula and its clause sizes.
-/

namespace SubexponentialSAT.ExecCleanLiteralsProgram

open BitProgram StructuredCalls

theorem bankReg_injective : Function.Injective bankReg := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 13 => x.val) h

theorem bankStack_injective : Function.Injective bankStack := by
  intro i j h
  apply Fin.ext
  have hv := congrArg (fun x : Fin 11 => x.val) h
  simpa [bankStack] using hv

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stackValues =>
      unfold embedState
      congr 1
      · funext i
        by_cases h : ∃ j, reg j = i
        · obtain ⟨j, rfl⟩ := h
          exact hr.extend_apply _ _ _
        · exact Function.extend_apply' _ _ _ h
      · funext i
        by_cases h : ∃ j, stk j = i
        · obtain ⟨j, rfl⟩ := h
          exact hs.extend_apply _ _ _
        · exact Function.extend_apply' _ _ _ h

theorem literalCall_eval (clause : List ℕ) (d : Data)
    (hsource : d.stacks 3 = clauseCode clause)
    (hwork : ∀ i : Fin 8, i ≠ 0 → d.stacks (bankStack i) = []) :
    ∃ n ≤ 120 * ((clauseCode clause).length + 1) ^ 2, ∃ e : Data,
      Eval literalCall n d e ∧ e.stacks 3 = clauseCode (ExecCNF.dedupLiterals clause) ∧
      (∀ i : Fin 8, i ≠ 0 → e.stacks (bankStack i) = []) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = d.stacks 1 ∧ e.stacks 2 = d.stacks 2 ∧
      e.regs 10 = d.regs 10 ∧ e.regs 11 = d.regs 11 ∧ e.regs 12 = d.regs 12 := by
  let a : State 10 8 := ⟨d.regs ∘ bankReg, d.stacks ∘ bankStack⟩
  have ha : ExecLiteralDedupProgram.Ready a := by
    exact ⟨⟨hwork 3 (by decide), hwork 4 (by decide), hwork 5 (by decide),
      hwork 6 (by decide), hwork 7 (by decide)⟩, hwork 1 (by decide), hwork 2 (by decide)⟩
  obtain ⟨next, hnext, hout, n, hn, ht⟩ :=
    ExecLiteralDedupProgram.literal_runsIn clause a hsource ha
  have he := eval_call_lifted ExecLiteralDedupProgram.dedupProgram
    bankReg bankStack d bankReg_injective bankStack_injective ht
  rw [embed_restricted bankReg bankStack bankReg_injective bankStack_injective d] at he
  let e := embedState bankReg bankStack d next
  have hs (i : Fin 8) : e.stacks (bankStack i) = next.stacks i :=
    embedState_stack _ _ _ _ bankStack_injective i
  refine ⟨n, hn, e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [clauseCode] using (hs 0).trans hout
  · intro i hi
    rw [hs]
    rcases hnext with ⟨⟨h3, h4, h5, h6, h7⟩, h1, h2⟩
    fin_cases i <;> simp_all
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem transfer_eval (src dst : Fin 11) (hsd : src ≠ dst) (d : Data) :
    Eval (transfer src dst) (3 * (d.stacks src).length + 3) d (transferred src dst d) := by
  apply Eval.call
  simpa [transferred, StructuredProgram.State.withPC] using
    ListRegisterProgram.transfer_run (r := 13) (s := 11) src dst 0 1 hsd (by decide) d.regs d.stacks

theorem emitReg_injective : Function.Injective emitReg := by
  intro i j h
  apply Fin.ext
  have hv := congrArg (fun x : Fin 13 => x.val) h
  simpa [emitReg] using hv

theorem emitStack_injective : Function.Injective emitStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [emitStack]

theorem emitCall_eval (bits : List Bool) (d : Data)
    (hquery : d.stacks 1 = bits.reverse) (hselected : d.regs 12 = true) :
    ∃ e : Data, Eval emitCall (SubexpNormalizeProgram.emitIfSelectedSteps true bits + 1) d e ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = true :: (Encoding.frame bits ++ d.stacks 2) ∧
      (∀ i : Fin 8, e.stacks (bankStack i) = d.stacks (bankStack i)) ∧
      e.regs 10 = false ∧ e.regs 11 = true ∧ e.regs 12 = false := by
  let a : State 3 4 := ⟨d.regs ∘ emitReg, d.stacks ∘ emitStack⟩
  have ha : a = SubexpNormalizeProgram.filterState (d.regs 10) (d.regs 11) true
      (d.stacks 0) (d.stacks 10) (d.stacks 2) bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [ emitReg, hselected]
    · funext i
      fin_cases i <;> simp [ emitStack, hquery]
  have ht := SubexpNormalizeProgram.emitIfSelected_trace true bits
    (d.stacks 0) (d.stacks 10) (d.stacks 2) (d.regs 10) (d.regs 11)
  rw [← ha] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.emitIfSelectedProgram
    emitReg emitStack d emitReg_injective emitStack_injective ht
  rw [embed_restricted emitReg emitStack emitReg_injective emitStack_injective d] at he
  let b := SubexpNormalizeProgram.filterState false true false
    (d.stacks 0) (d.stacks 10) (true :: (Encoding.frame bits ++ d.stacks 2)) []
  let e := embedState emitReg emitStack d b
  have hs (i : Fin 4) : e.stacks (emitStack i) = b.stacks i :=
    embedState_stack _ _ _ _ emitStack_injective i
  have hr (i : Fin 3) : e.regs (emitReg i) = b.regs i :=
    embedState_register _ _ _ _ emitReg_injective i
  refine ⟨e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hs 0
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hs 3
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hs 2
  · intro i
    by_cases hi : i = 7
    · subst i
      simpa [emitStack, bankStack, b, SubexpNormalizeProgram.filterState] using hs 1
    · apply embedState_stack_frame
      intro h
      rcases h with ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      have hi' : i.val ≠ 7 := fun h => hi (Fin.ext h)
      fin_cases j <;> simp [emitStack, bankStack] at hv <;> omega
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hr 0
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hr 1
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hr 2

theorem select_eval (d : Data) : Eval select 1 d (selected d) := by
  apply Eval.base
  simpa [selected, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
    StructuredProgram.Eval.atom (StructuredProgram.Atom.set (r := 13) (s := 11) 12 true) d

theorem clauseCode_dedup_length_le (clause : List ℕ) :
    (clauseCode (ExecCNF.dedupLiterals clause)).length ≤ (clauseCode clause).length := by
  have h := ExecLiteralDedupProgram.encoded_dedup_length_le (clause.map Encoding.encodeNat)
  rw [ExecLiteralDedupProgram.dedup_map Encoding.encodeNat Encoding.encodeNat_injective,
    ExecLiteralDedupProgram.encode_nat_records, ExecLiteralDedupProgram.encode_nat_records] at h
  exact h

theorem callback_eval (clause : List ℕ) (d : Data)
    (hquery : d.stacks 1 = (clauseCode clause).reverse) (hclean : Clean d) :
    ∃ n ≤ 160 * ((clauseCode clause).length + 1) ^ 2, ∃ e : Data,
      Eval callback n d e ∧ Clean e ∧ e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = true :: (Encoding.frame (clauseCode (ExecCNF.dedupLiterals clause)) ++ d.stacks 2) ∧
      e.regs 10 = false ∧ e.regs 11 = true ∧ e.regs 12 = false := by
  let a := transferred 1 3 d
  have hd3 : d.stacks 3 = [] := by simpa using hclean 0
  have ha3 : a.stacks 3 = clauseCode clause := by
    simp [a, transferred, StackRoutines.transferStacks, hquery, hd3]
  have haw : ∀ i : Fin 8, i ≠ 0 → a.stacks (bankStack i) = [] := by
    intro i hi
    simp [a, transferred, StackRoutines.transferStacks, hi, hclean i]
  obtain ⟨m, hm, e, he, he3, hew, he0, he1, he2, he10, he11, he12⟩ :=
    literalCall_eval clause a ha3 haw
  let b := transferred 3 1 e
  have hb : Clean b := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp [b, transferred, StackRoutines.transferStacks]
    · simp [b, transferred, StackRoutines.transferStacks, hi, hew i hi]
  have hb1 : b.stacks 1 = (clauseCode (ExecCNF.dedupLiterals clause)).reverse := by
    simp [b, transferred, StackRoutines.transferStacks, he3, he1, a]
  let c := selected b
  obtain ⟨f, hf, hf0, hf1, hf2, hfw, hf10, hf11, hf12⟩ :=
    emitCall_eval (clauseCode (ExecCNF.dedupLiterals clause)) c hb1 (by simp [c, selected])
  let steps := (3 * (d.stacks 1).length + 3) +
    (m + ((3 * (e.stacks 3).length + 3) +
      (1 + (SubexpNormalizeProgram.emitIfSelectedSteps true
        (clauseCode (ExecCNF.dedupLiterals clause)) + 1))))
  have hlen := clauseCode_dedup_length_le clause
  refine ⟨steps, ?_, f, ?_, ?_, ?_, hf1, ?_, hf10, hf11, hf12⟩
  · dsimp [steps]
    rw [hquery, List.length_reverse, he3]
    simp only [SubexpNormalizeProgram.emitIfSelectedSteps, ite_true, if_true]
    have hquad : 11 * (clauseCode clause).length + 19 ≤
        40 * ((clauseCode clause).length + 1) ^ 2 := by
      nlinarith only [Nat.zero_le (clauseCode clause).length]
    omega
  · exact Eval.seq (transfer_eval 1 3 (by decide) d) (Eval.seq he
      (Eval.seq (transfer_eval 3 1 (by decide) e) (Eval.seq (select_eval b) hf)))
  · intro i
    exact (hfw i).trans (hb i)
  · simpa [c, selected, b, transferred, StackRoutines.transferStacks, he0, a] using hf0
  · simpa [c, selected, b, transferred, StackRoutines.transferStacks, he2, a] using hf2

theorem callback_state_eval (clause : List ℕ) (tail : List Bool) (base : Data) (valid : Clean base) :
    ∃ (n : ℕ) (next : Data), n ≤ 160 * ((clauseCode clause).length + 1) ^ 2 ∧ Clean next ∧
      next.stacks 2 = true :: (Encoding.frame (clauseCode (ExecCNF.dedupLiterals clause)) ++ base.stacks 2) ∧
      Eval callback n
        (RecordPrograms.state ports base false true false tail (clauseCode clause).reverse)
        (RecordPrograms.state ports next false true false tail []) := by
  let d := RecordPrograms.state ports base false true false tail (clauseCode clause).reverse
  obtain ⟨n, hn, next, he, hclean, hs, hp, ho, ht, hpr, hf⟩ :=
    callback_eval clause d (by simp [d, RecordPrograms.state, ports])
      ((clean_state _ _ _ _ _ _).mpr valid)
  have hs' : next.stacks 0 = tail := by simpa [d, RecordPrograms.state, ports] using hs
  have hend : RecordPrograms.state ports next false true false tail [] = next :=
    RecordPrograms.state_eq_self ports next false true false _ [] ht hpr hf hs' hp
  refine ⟨n, next, hn, hclean, ?_, ?_⟩
  · simpa [d] using ho
  · rw [hend]
    exact he

theorem formulaCode_eq_records (formula : List (List ℕ)) :
    formulaCode formula = Encoding.encodeList id (formula.map clauseCode) := by
  induction formula with
  | nil => rfl
  | cons clause rest ih =>
      exact congrArg (fun tail => true :: (Encoding.frame (clauseCode clause) ++ tail)) ih

theorem loop_run (formula : List (List ℕ)) (acc : List (List Bool)) (base : Data)
    (valid : Clean base) (hacc : base.stacks 2 = Encoding.encodeList id acc) :
    ∃ (n : ℕ) (next : Data), n ≤ 1 + budget formula ∧ Clean next ∧
      next.stacks 2 = Encoding.encodeList id (((ExecCNF.cleanLiterals formula).map clauseCode).reverse ++ acc) ∧
      Eval (RecordPrograms.loop ports callback) n
        (RecordPrograms.afterTag ports base (formula.map clauseCode) [])
        (RecordPrograms.state ports next false true false [] []) := by
  induction formula generalizing base acc with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, ?_, ?_⟩
      · simpa [ExecCNF.cleanLiterals] using hacc
      · apply Eval.while_false
        simp [RecordPrograms.afterTag]
  | cons clause rest ih =>
      obtain ⟨n, middle, hn, hmiddle, hout, hc⟩ :=
        callback_state_eval clause (Encoding.encodeList id (rest.map clauseCode)) base valid
      let acc' := clauseCode (ExecCNF.dedupLiterals clause) :: acc
      have hacc' : middle.stacks 2 = Encoding.encodeList id acc' := by
        simpa [acc', hacc, Encoding.encodeList] using hout
      obtain ⟨m, next, hm, hnext, hresult, hrest⟩ := ih acc' middle hmiddle hacc'
      have hreader : Eval (RecordPrograms.reader ports) (6 * (clauseCode clause).length + 4)
          (RecordPrograms.afterTag ports base ((clause :: rest).map clauseCode) [])
          (RecordPrograms.state ports base false true false
            (Encoding.encodeList id (rest.map clauseCode)) (clauseCode clause).reverse) := by
        simpa [RecordPrograms.afterTag] using RecordPrograms.reader_eval ports base
          (clauseCode clause) (Encoding.encodeList id (rest.map clauseCode)) [] true true false
      have hbranch : Eval
          (.ite ports.found (RecordPrograms.atom (.set ports.tag false))
            (RecordPrograms.atom (.pop ports.source ports.tag ports.present))) 2
          (RecordPrograms.state ports middle false true false (Encoding.encodeList id (rest.map clauseCode)) [])
          (RecordPrograms.afterTag ports middle (rest.map clauseCode) []) := by
        apply Eval.ite_false (by simp)
        simpa using RecordPrograms.pop_list_eval ports middle (rest.map clauseCode) [] false true
      have hbody := Eval.seq hreader (Eval.seq hc hbranch)
      have hrun := Eval.while_true (body := RecordPrograms.body ports callback)
        (by simp [RecordPrograms.afterTag]) hbody hrest
      refine ⟨(6 * (clauseCode clause).length + 4 + (n + 2)) + m + 1,
        next, ?_, hnext, ?_, hrun⟩
      · simp only [budget]
        omega
      · simpa [ExecCNF.cleanLiterals, acc', List.reverse_cons, List.append_assoc] using hresult

theorem scan_eval (formula : List (List ℕ)) (acc : List (List Bool)) (base : Data)
    (valid : Clean base) (hacc : base.stacks 2 = Encoding.encodeList id acc) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data), n ≤ 3 + budget formula ∧ Clean next ∧
      next.stacks 2 = Encoding.encodeList id (((ExecCNF.cleanLiterals formula).map clauseCode).reverse ++ acc) ∧
      Eval scan n (RecordPrograms.state ports base v pr f (formulaCode formula) [])
        (RecordPrograms.state ports next false true false [] []) := by
  obtain ⟨n, next, hn, hnext, hout, hloop⟩ := loop_run formula acc base valid hacc
  refine ⟨1 + (1 + n), next, by omega, hnext, hout, ?_⟩
  rw [formulaCode_eq_records]
  apply Eval.seq (RecordPrograms.set_found_eval ports base v pr f false _ [])
  apply Eval.seq _ hloop
  simpa using RecordPrograms.pop_list_eval ports base (formula.map clauseCode) [] v pr

theorem budget_le (formula : List (List ℕ)) : budget formula ≤ 500 * (formulaCode formula).length ^ 2 := by
  induction formula with
  | nil => simp [budget, formulaCode]
  | cons clause rest ih =>
      change budget rest ≤ 500 * (Encoding.encodeList clauseCode rest).length ^ 2 at ih
      simp only [budget, formulaCode, Encoding.length_encodeList_cons]
      nlinarith [Nat.zero_le ((clauseCode clause).length * (clauseCode clause).length),
        Nat.zero_le ((clauseCode clause).length * (Encoding.encodeList clauseCode rest).length)]

theorem cleaned_length_le (formula : List (List ℕ)) :
    (formulaCode (ExecCNF.cleanLiterals formula)).length ≤ (formulaCode formula).length := by
  induction formula with
  | nil => rfl
  | cons clause rest ih =>
      have h := clauseCode_dedup_length_le clause
      change (Encoding.encodeList clauseCode (ExecCNF.cleanLiterals rest)).length ≤
        (Encoding.encodeList clauseCode rest).length at ih
      simp only [formulaCode, ExecCNF.cleanLiterals, List.map_cons, Encoding.length_encodeList_cons]
      change (Encoding.encodeList clauseCode (rest.map ExecCNF.dedupLiterals)).length ≤
        (Encoding.encodeList clauseCode rest).length at ih
      omega

theorem reverseStack_injective : Function.Injective reverseStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [reverseStack]

theorem reverseCall_eval (records acc : List (List Bool)) (d : Data)
    (hsource : d.stacks 2 = Encoding.encodeList id records)
    (houtput : d.stacks 0 = Encoding.encodeList id acc) (hpayload : d.stacks 1 = []) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length, ∃ e : Data,
      Eval reverseCall n d e ∧
      e.stacks 0 = Encoding.encodeList id (records.reverse ++ acc) ∧
      e.stacks 1 = [] ∧ e.stacks 2 = [] ∧
      (∀ i : Fin 8, e.stacks (bankStack i) = d.stacks (bankStack i)) := by
  let a : State 3 4 := ⟨d.regs ∘ emitReg, d.stacks ∘ reverseStack⟩
  have ha : a = SubexpNormalizeProgram.filterState (d.regs 10) (d.regs 11) (d.regs 12)
      (Encoding.encodeList id records) (d.stacks 10) (Encoding.encodeList id acc) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [ emitReg ]
    · funext i
      fin_cases i <;> simp [ reverseStack,
        hsource, houtput, hpayload]
  obtain ⟨n, hn, ht⟩ := SubexpNormalizeProgram.reverseRecords_runsIn records acc []
    (d.stacks 10) (d.regs 10) (d.regs 11) (d.regs 12)
  simp only [List.append_nil] at ht
  rw [← ha] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.reverseRecordsProgram
    emitReg reverseStack d emitReg_injective reverseStack_injective ht
  rw [embed_restricted emitReg reverseStack emitReg_injective reverseStack_injective d] at he
  let b := SubexpNormalizeProgram.filterState false true false [] (d.stacks 10)
    (Encoding.encodeList id (records.reverse ++ acc)) []
  let e := embedState emitReg reverseStack d b
  have hs (i : Fin 4) : e.stacks (reverseStack i) = b.stacks i :=
    embedState_stack _ _ _ _ reverseStack_injective i
  refine ⟨n, hn, e, he, ?_, ?_, ?_, ?_⟩
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hs 2
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hs 3
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hs 0
  · intro i
    by_cases hi : i = 7
    · subst i
      simpa [reverseStack, bankStack, b, SubexpNormalizeProgram.filterState] using hs 1
    · apply embedState_stack_frame
      intro h
      rcases h with ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      have hi' : i.val ≠ 7 := fun h => hi (Fin.ext h)
      fin_cases j <;> simp [reverseStack, bankStack] at hv <;> omega

theorem pushFalse_eval (stack : Fin 11) (d : Data) : Eval (pushFalse stack) 2 d (pushed stack d) := by
  let middle : Data := ⟨Function.update d.regs 0 false, d.stacks⟩
  have h₁ : Eval (RecordPrograms.atom (.set 0 false)) 1 d middle := by
    apply Eval.base
    simpa [middle, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.set (r := 13) (s := 11) 0 false) d
  have h₂ : Eval (RecordPrograms.atom (.push stack 0)) 1 middle (pushed stack d) := by
    apply Eval.base
    simpa [middle, pushed, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 13) (s := 11) stack 0) middle
  exact Eval.seq h₁ h₂

theorem ready_iff (d : Data) : Ready d ↔ ∀ i : Fin 11, i ≠ 0 → d.stacks i = [] := by
  constructor
  · rintro ⟨hc, h1, h2⟩ i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact h1
    · exact h2
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · exact hc 4
    · exact hc 5
    · exact hc 6
    · exact hc 7
  · intro h
    exact ⟨fun i => h (bankStack i) (bankStack_ne_zero i), h 1 (by decide), h 2 (by decide)⟩

theorem clean_eval (formula : List (List ℕ)) (d : Data)
    (hsource : d.stacks 0 = formulaCode formula) (hready : Ready d) :
    ∃ n ≤ 500 * (formulaCode formula).length ^ 2 + 10 * (formulaCode formula).length + 7,
      ∃ e : Data, Eval clean n d e ∧ Ready e ∧
        e.stacks 0 = formulaCode (ExecCNF.cleanLiterals formula) := by
  rcases hready with ⟨hclean, hpayload, houtput⟩
  let a := pushed 2 d
  have ha : Clean a := by
    simpa [a, pushed, Clean] using hclean
  have hao : a.stacks 2 = Encoding.encodeList id [] := by
    simp [a, pushed, houtput, Encoding.encodeList]
  obtain ⟨n, next, hn, hnext, hout, hs⟩ := scan_eval formula [] a ha hao
    (a.regs 10) (a.regs 11) (a.regs 12)
  have hstart : RecordPrograms.state ports a (a.regs 10) (a.regs 11) (a.regs 12)
      (formulaCode formula) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [a, pushed, ports] using hsource
    · simpa [a, pushed, ports] using hpayload
  rw [hstart] at hs
  let b := RecordPrograms.state ports next false true false [] []
  let c := pushed 0 b
  have hc : Clean c := by
    simpa [c, pushed, b, Clean, RecordPrograms.state, ports] using hnext
  have hc2 : c.stacks 2 =
      Encoding.encodeList id ((ExecCNF.cleanLiterals formula).map clauseCode).reverse := by
    simpa [c, pushed, b] using hout
  have hc0 : c.stacks 0 = Encoding.encodeList id [] := by
    simp [c, pushed, b, RecordPrograms.state, ports, Encoding.encodeList]
  have hc1 : c.stacks 1 = [] := by
    simp [c, pushed, b, RecordPrograms.state, ports]
  obtain ⟨m, hm, e, he, he0, he1, he2, hew⟩ :=
    reverseCall_eval ((ExecCNF.cleanLiterals formula).map clauseCode).reverse [] c hc2 hc0 hc1
  have hcost := budget_le formula
  have hlength := cleaned_length_le formula
  rw [ExecLiteralDedupProgram.encoded_reverse_length, ← formulaCode_eq_records] at hm
  refine ⟨2 + (n + (2 + m)), ?_, e, ?_, ?_, ?_⟩
  · omega
  · exact Eval.seq (pushFalse_eval 2 d) (Eval.seq hs (Eval.seq (pushFalse_eval 0 b) he))
  · exact ⟨fun i => (hew i).trans (hc i), he1, he2⟩
  · simpa only [List.reverse_reverse, List.append_nil, ← formulaCode_eq_records] using he0

end SubexponentialSAT.ExecCleanLiteralsProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNegatedQueryProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving complemented-literal queries

The clause iterator supplies a literal's unary word in reverse order. This
fixed program preserves that query on stack 0 and writes the reversed unary
word for the opposite literal on stack 1. Stacks 2 and 3 are empty workspaces
on entry and return. All costs below count actual finite-program transitions.
-/

namespace SubexponentialSAT.SubexpNegatedQueryProgram

open BitProgram StructuredCalls
open ParserProgram (pair)

theorem negatePorts_injective : Function.Injective negatePorts := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [negatePorts] at h ⊢

theorem copyQuery_eval (query : List Bool) (v p : Bool) :
    Eval (.call copyQuery) (7 * query.length + 5)
      (state v p query [] [] []) (state false false query [] query []) := by
  have h := StackRoutines.copyProgram_trace (0 : Fin 4) 2 3 (0 : Fin 2) 1
    (by decide) (by decide) (by decide) (by decide)
    (pair v p) (slots query [] [] []) rfl
  have hh := StackRoutines.halt_after_trace copyQuery h 7 rfl rfl
  apply Eval.call
  simpa [copyQuery, StackRoutines.copyResult, StackRoutines.copyStacks,
    readRegs, state, StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem reverseWork_eval (query work : List Bool) (v p : Bool) :
    Eval (.call reverseWork) (9 * work.length + 7)
      (state v p query [] work []) (state false false query [] work.reverse []) := by
  have h := StackRoutines.reverseProgram_trace (2 : Fin 4) 1 3 (0 : Fin 2) 1
    (by decide) (by decide) (by decide) (by decide)
    (pair v p) (slots query [] work []) rfl rfl
  have hh := StackRoutines.halt_after_trace reverseWork h 9 rfl rfl
  apply Eval.call
  simpa [reverseWork, StackRoutines.reverseResult, StackRoutines.reverseStacks,
    readRegs, state, StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem reverseResult_eval (query result : List Bool) (v p : Bool) :
    Eval (.call reverseResult) (9 * result.length + 7)
      (state v p query result [] []) (state false false query result.reverse [] []) := by
  have h := StackRoutines.reverseProgram_trace (1 : Fin 4) 2 3 (0 : Fin 2) 1
    (by decide) (by decide) (by decide) (by decide)
    (pair v p) (slots query result [] []) rfl rfl
  have hh := StackRoutines.halt_after_trace reverseResult h 9 rfl rfl
  apply Eval.call
  simpa [reverseResult, StackRoutines.reverseResult, StackRoutines.reverseStacks,
    readRegs, state, StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem extend_negate_slots (query input output : List Bool) :
    Function.extend negatePorts (pair input output) (slots query [] [] []) =
      slots query output input [] := by
  funext i
  fin_cases i
  · apply Function.extend_apply'
    rintro ⟨j, hj⟩
    fin_cases j <;> simp [negatePorts] at hj
  · exact negatePorts_injective.extend_apply _ _ 1
  · exact negatePorts_injective.extend_apply _ _ 0
  · apply Function.extend_apply'
    rintro ⟨j, hj⟩
    fin_cases j <;> simp [negatePorts] at hj

theorem embed_negate_state (query input output : List Bool) (v p : Bool) :
    embedState id negatePorts (state false false query [] [] [])
      ⟨pair v p, pair input output⟩ = state v p query output input [] := by
  simp [embedState, state, extend_negate_slots]

theorem negateWork_eval (c : ℕ) (query : List Bool) (v p : Bool) :
    Eval (.call negateWork) (SubexpNormalizeProgram.negateSteps c)
      (state v p query [] (Encoding.encodeNat c) [])
      (state false false query (Encoding.encodeNat (SubexpFrontend.negateCode c)) [] []) := by
  have h : Trace SubexpNormalizeProgram.negateProgram
      (SubexpNormalizeProgram.negateSteps c)
      ((⟨pair v p, pair (Encoding.encodeNat c) []⟩ : State 2 2).withPC
        (some SubexpNormalizeProgram.negateProgram.entry))
      ((⟨pair false false, pair [] (Encoding.encodeNat (SubexpFrontend.negateCode c))⟩ :
        State 2 2).withPC none) := by
    simpa [StructuredProgram.State.withPC, SubexpNormalizeProgram.negateProgram,
      ParserProgram.cfg] using SubexpNormalizeProgram.negate_trace c [] [] v p
  have he := eval_call_lifted SubexpNormalizeProgram.negateProgram id negatePorts
    (state false false query [] [] []) Function.injective_id negatePorts_injective h
  simpa only [embed_negate_state, negateWork] using he

theorem command_eval (c : ℕ) (v p : Bool) :
    Eval command (steps c - 1)
      (state v p (Encoding.encodeNat c).reverse [] [] [])
      (state false false (Encoding.encodeNat c).reverse
        (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse [] []) := by
  have hcopy := copyQuery_eval (Encoding.encodeNat c).reverse v p
  have hrev := reverseWork_eval (Encoding.encodeNat c).reverse
    (Encoding.encodeNat c).reverse false false
  simp only [List.reverse_reverse, List.length_reverse] at hcopy hrev
  have hneg := negateWork_eval c (Encoding.encodeNat c).reverse false false
  have hout := reverseResult_eval (Encoding.encodeNat c).reverse
    (Encoding.encodeNat (SubexpFrontend.negateCode c)) false false
  have h := Eval.seq hcopy (Eval.seq hrev (Eval.seq hneg hout))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [ steps]
  omega

theorem program_trace (c : ℕ) (v p : Bool) :
    Trace program (steps c)
      ((state v p (Encoding.encodeNat c).reverse [] [] []).withPC (some program.entry))
      ((state false false (Encoding.encodeNat c).reverse
        (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse [] []).withPC none) := by
  have h := compiled_halt_trace (command_eval c v p) 0 1
  have hs : steps c - 1 + 1 = steps c := by unfold steps; omega
  simpa only [hs, program] using h

theorem negateCode_le (c : ℕ) : SubexpFrontend.negateCode c ≤ c + 1 := by
  unfold SubexpFrontend.negateCode
  split <;> omega

theorem steps_le (c : ℕ) : steps c ≤ 29 * (Encoding.encodeNat c).length + 35 := by
  have hn := negateCode_le c
  have hs := SubexpNormalizeProgram.negateSteps_le c
  simp only [steps, Encoding.length_encodeNat]
  omega

end SubexponentialSAT.SubexpNegatedQueryProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpTautologyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded-clause tautology testing

The outer iterator reads unary literal records. For each literal, a concrete
program builds its opposite's query, copies the preserved clause, and runs the
proved encoded membership program. All data-dependent repetition is in those
finite programs and the record iterator.
-/

namespace SubexponentialSAT.SubexpTautologyProgram

open BitProgram StructuredCalls

theorem negateReg_injective : Function.Injective negateReg := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 10 => i.val) h)

theorem negateStack_injective : Function.Injective negateStack := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [negateStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stackValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem negateQuery_eval (c : ℕ) (d : Data)
    (hq : d.stacks 7 = (Encoding.encodeNat c).reverse)
    (h1 : d.stacks 1 = []) (h5 : d.stacks 5 = []) (h6 : d.stacks 6 = []) :
    ∃ e : Data,
      Eval negateQuery (SubexpNegatedQueryProgram.steps c) d e ∧
      e.stacks 1 = (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 2 = d.stacks 2 ∧
      e.stacks 3 = d.stacks 3 ∧ e.stacks 4 = d.stacks 4 ∧
      e.stacks 5 = [] ∧ e.stacks 6 = [] ∧ e.stacks 7 = d.stacks 7 ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a := SubexpNegatedQueryProgram.state (d.regs 0) (d.regs 1)
    (Encoding.encodeNat c).reverse [] [] []
  let b := SubexpNegatedQueryProgram.state false false (Encoding.encodeNat c).reverse
    (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse [] []
  have ha : a = ⟨d.regs ∘ negateReg, d.stacks ∘ negateStack⟩ := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> simp [
        SubexpNegatedQueryProgram.slots, negateStack, hq, h1, h5, h6]
  let e := embedState negateReg negateStack d b
  have he := eval_call_lifted SubexpNegatedQueryProgram.program negateReg negateStack d
    negateReg_injective negateStack_injective
    (SubexpNegatedQueryProgram.program_trace c (d.regs 0) (d.regs 1))
  change Eval negateQuery (SubexpNegatedQueryProgram.steps c)
    (embedState negateReg negateStack d a) e at he
  rw [ha, embed_restricted _ _ negateReg_injective negateStack_injective] at he
  refine ⟨e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact embedState_stack negateReg negateStack d b negateStack_injective 1
  · exact embedState_stack_frame negateReg negateStack d b 0 (by decide)
  · exact embedState_stack_frame negateReg negateStack d b 2 (by decide)
  · exact embedState_stack_frame negateReg negateStack d b 3 (by decide)
  · exact embedState_stack_frame negateReg negateStack d b 4 (by decide)
  · exact embedState_stack negateReg negateStack d b negateStack_injective 2
  · exact embedState_stack negateReg negateStack d b negateStack_injective 3
  · exact (embedState_stack negateReg negateStack d b negateStack_injective 0).trans hq.symm
  · exact embedState_register_frame negateReg negateStack d b 7 (by decide)
  · exact embedState_register_frame negateReg negateStack d b 8 (by decide)
  · exact embedState_register_frame negateReg negateStack d b 9 (by decide)

theorem copyClause_eval (d : Data) (h4 : d.stacks 4 = []) :
    Eval copyClause (7 * (d.stacks 2).length + 5) d (ExecCNFSubset.copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 10) (s := 8) 2 3 4 0 1
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h4
  have hh := StackRoutines.halt_after_trace copyClauseProgram h 7 rfl rfl
  apply Eval.call
  simpa [copyClauseProgram, StackRoutines.copyResult, StackRoutines.copyStacks,
    readRegs, ExecCNFSubset.copied, StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem encodedClause_records (C : List ℕ) :
    encodedClause C = Encoding.encodeList id (literalRecords C) := by
  induction C with
  | nil => rfl
  | cons c C ih => simpa [encodedClause, literalRecords, Encoding.encodeList] using ih

theorem member_opposite (C : List ℕ) (c : ℕ) :
    decide (Encoding.encodeNat (SubexpFrontend.negateCode c) ∈ literalRecords C) =
      ExecCNF.contains (SubexpFrontend.negateCode c) C := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, literalRecords, List.mem_map, ExecCNF.contains_true]
  constructor
  · rintro ⟨x, hx, he⟩
    exact Encoding.encodeNat_injective he ▸ hx
  · intro h
    exact ⟨_, h, rfl⟩

theorem any_oppositePresent (C : List ℕ) :
    (literalRecords C).any (oppositePresent C) =
      ExecCNF.tautology SubexpFrontend.negateCode C := by
  simp [literalRecords, List.any_map, ExecCNF.tautology, Function.comp_def]

theorem mark_eval (d : Data) :
    Eval (RecordPrograms.atom (.copy 9 4)) 1 d (mark d) := by
  have h : (StructuredProgram.Atom.copy (r := 10) (s := 8) 9 4).eval d = mark d := rfl
  rw [← h]
  exact .base (.atom _ _)

theorem callback_eval (C : List ℕ) (c : ℕ) (d : Data)
    (hquery : d.stacks 7 = (Encoding.encodeNat c).reverse) (valid : invariant C d) :
    ∃ n ≤ perLiteralCost C (Encoding.encodeNat c), ∃ e : Data,
      Eval callback n d e ∧ invariant C e ∧
      e.regs 9 = ExecCNF.contains (SubexpFrontend.negateCode c) C ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 7 = [] ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 := by
  rcases valid with ⟨hd2, hd1, hd3, hd4, hd5, hd6⟩
  obtain ⟨a, hneg, ha1, ha0, ha2, ha3, ha4, ha5, ha6, ha7, har7, har8, har9⟩ :=
    negateQuery_eval c d hquery hd1 hd5 hd6
  have hsrc : (ExecCNFSubset.copied a).stacks 3 =
      Encoding.encodeList id (literalRecords C) := by
    simp [ StackRoutines.copyStacks, ha2, hd2, ha3, hd3,
      encodedClause_records]
  have hq : (ExecCNFSubset.copied a).stacks 1 =
      (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse := by
    simpa [ExecCNFSubset.copied, StackRoutines.copyStacks] using ha1
  have ho : (ExecCNFSubset.copied a).stacks 4 = [] := by
    simp [ StackRoutines.copyStacks, ha4, hd4]
  have hc : (ExecCNFSubset.copied a).stacks 5 = [] := by
    simpa [ExecCNFSubset.copied, StackRoutines.copyStacks] using ha5
  have ht : (ExecCNFSubset.copied a).stacks 6 = [] := by
    simpa [ExecCNFSubset.copied, StackRoutines.copyStacks] using ha6
  obtain ⟨m, hm, b, hmem, hbans, hbres, hb4, hb1, hb5, hb6,
      hb0, hb2, hb7, hbr7, hbr8, hbr9⟩ :=
    ExecCNFSubset.memberCall_eval (Encoding.encodeNat (SubexpFrontend.negateCode c))
      (literalRecords C) (ExecCNFSubset.copied a) hsrc hq ho hc ht
  let result := ExecCNFSubset.cleared 7 (ExecCNFSubset.cleared 4
    (ExecCNFSubset.cleared 3 (ExecCNFSubset.cleared 1 (mark b))))
  let steps := SubexpNegatedQueryProgram.steps c +
    ((7 * (a.stacks 2).length + 5) +
    (m + (1 + ((2 * (b.stacks 1).length + 3) +
      ((2 * (b.stacks 3).length + 3) +
      ((2 * (b.stacks 4).length + 3) + (2 * (b.stacks 7).length + 3)))))))
  have hb7' : b.stacks 7 = (Encoding.encodeNat c).reverse := by
    simpa [ExecCNFSubset.copied, StackRoutines.copyStacks, ha7, hquery] using hb7
  refine ⟨steps, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hn := SubexpNegatedQueryProgram.steps_le c
    have hlen : (Encoding.encodeNat (SubexpFrontend.negateCode c)).length ≤
        (Encoding.encodeNat c).length + 1 := by
      simpa only [Encoding.length_encodeNat] using
        Nat.add_le_add_right (SubexpNegatedQueryProgram.negateCode_le c) 1
    rw [← encodedClause_records] at hm hbres
    dsimp [steps, perLiteralCost]
    rw [ha2, hd2, hb1, hb4, hb7']
    simp only [List.length_reverse, List.length_cons, List.length_nil]
    nlinarith
  · apply Eval.seq hneg
    apply Eval.seq (copyClause_eval a (ha4.trans hd4))
    apply Eval.seq hmem
    apply Eval.seq (mark_eval b)
    apply Eval.seq (ExecCNFSubset.clear_eval 1 (mark b))
    apply Eval.seq (ExecCNFSubset.clear_eval 3 (ExecCNFSubset.cleared 1 (mark b)))
    apply Eval.seq (ExecCNFSubset.clear_eval 4
      (ExecCNFSubset.cleared 3 (ExecCNFSubset.cleared 1 (mark b))))
    simpa [result, ExecCNFSubset.cleared, StackRoutines.clearStacks, mark] using
      ExecCNFSubset.clear_eval 7 (ExecCNFSubset.cleared 4
        (ExecCNFSubset.cleared 3 (ExecCNFSubset.cleared 1 (mark b))))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [result, ExecCNFSubset.cleared, StackRoutines.clearStacks, mark,
        ExecCNFSubset.copied, StackRoutines.copyStacks, ha2, hd2] using hb2
    · simp [result, StackRoutines.clearStacks, mark]
    · simp [result, StackRoutines.clearStacks, mark]
    · simp [result, StackRoutines.clearStacks, mark]
    · simpa [result, ExecCNFSubset.cleared, StackRoutines.clearStacks, mark] using hb5
    · simpa [result, ExecCNFSubset.cleared, StackRoutines.clearStacks, mark] using hb6
  · simp [result, readRegs, mark, hbans, member_opposite]
  · simpa [result, ExecCNFSubset.cleared, StackRoutines.clearStacks, mark,
      ExecCNFSubset.copied, StackRoutines.copyStacks, ha0] using hb0
  · simp [result, StackRoutines.clearStacks]
  · simpa [result, ExecCNFSubset.cleared, readRegs, mark,
      ExecCNFSubset.copied, har7] using hbr7
  · simpa [result, ExecCNFSubset.cleared, readRegs, mark,
      ExecCNFSubset.copied, har8] using hbr8

theorem callback_contract (C : List ℕ) :
    RecordPrograms.CallbackContractOn ports callback (oppositePresent C)
      (perLiteralCost C) (invariant C) UnaryPayload := by
  intro bits tail base hbits hbase
  obtain ⟨c, rfl⟩ := hbits
  let d := RecordPrograms.state ports base false true false tail (Encoding.encodeNat c).reverse
  have hd0 : d.stacks 0 = tail := by simp [d, RecordPrograms.state, ports]
  have hd7 : d.stacks 7 = (Encoding.encodeNat c).reverse := by
    simp [d, RecordPrograms.state, ports]
  have hr7 : d.regs 7 = false := by simp [d, RecordPrograms.state, ports]
  have hr8 : d.regs 8 = true := by simp [d, RecordPrograms.state, ports]
  have hv : invariant C d := by
    simpa [invariant, d, RecordPrograms.state, ports] using hbase
  obtain ⟨n, hn, e, he, hv, ha, hs, hp, h7, h8⟩ := callback_eval C c d hd7 hv
  have heState : RecordPrograms.state ports e false true
      (oppositePresent C (Encoding.encodeNat c)) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ (h7.trans hr7) (h8.trans hr8)
      (by simpa [ports] using ha) (hs.trans hd0) hp
  refine ⟨n, e, hn, hv, ?_⟩
  rw [heState]
  exact he

theorem valid_literalRecords (C : List ℕ) :
    ∀ bits ∈ literalRecords C, UnaryPayload bits := by
  intro bits h
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  exact ⟨c, rfl⟩

theorem budget_le (C : List ℕ) (records : List (List Bool)) :
    3 + RecordPrograms.budget (perLiteralCost C) records ≤
      110 * ((encodedClause C).length + 1) * (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]; omega
  | cons bits records ih =>
    have hstep : 6 * bits.length + perLiteralCost C bits + 7 ≤
        110 * ((encodedClause C).length + 1) * (2 * bits.length + 2) := by
      unfold perLiteralCost
      nlinarith
    simp only [RecordPrograms.budget, Encoding.length_encodeList_cons, id_eq]
    calc
      3 + (6 * bits.length + perLiteralCost C bits + 7 +
          RecordPrograms.budget (perLiteralCost C) records)
          = (6 * bits.length + perLiteralCost C bits + 7) +
            (3 + RecordPrograms.budget (perLiteralCost C) records) := by omega
      _ ≤ 110 * ((encodedClause C).length + 1) * (2 * bits.length + 2) +
          110 * ((encodedClause C).length + 1) * (Encoding.encodeList id records).length :=
        Nat.add_le_add hstep ih
      _ = 110 * ((encodedClause C).length + 1) *
          (2 * bits.length + 2 + (Encoding.encodeList id records).length) := by ring

theorem initialize_eval (d : Data) (h4 : d.stacks 4 = []) :
    Eval initializeCmd (7 * (d.stacks 0).length + 5) d (initialized d) := by
  have h := StackRoutines.copyProgram_trace (r := 10) (s := 8) 0 2 4 0 1
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h4
  have hh := StackRoutines.halt_after_trace initializeProgram h 7 rfl rfl
  apply Eval.call
  simpa [initializeProgram, StackRoutines.copyResult, StackRoutines.copyStacks,
    readRegs, initialized, StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem finish_eval (d : Data) (h1 : d.stacks 1 = []) :
    Eval finish (2 * (d.stacks 0).length + 4) d (finished d) := by
  have hpush : Eval (RecordPrograms.atom (.push 1 9)) 1
      (ExecCNFSubset.cleared 0 d) (finished d) := by
    have h : (StructuredProgram.Atom.push (r := 10) (s := 8) 1 9).eval
        (ExecCNFSubset.cleared 0 d) = finished d := by
      simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
        finished, StackRoutines.clearStacks, readRegs, h1]
    rw [← h]
    exact .base (.atom _ _)
  simpa [finish, Nat.add_assoc] using (ExecCNFSubset.clear_eval 0 d).seq hpush

/-- Complete clause testing, including its actual initialization and cleanup.
The clause remains on stack 2, and stack 1 contains the Boolean answer. -/
theorem tautology_eval (C : List ℕ) (d : Data)
    (hsource : d.stacks 0 = encodedClause C) (hready : Ready d) :
    ∃ n ≤ 199 * ((encodedClause C).length + 1) ^ 2, ∃ e : Data,
      Eval tautology n d e ∧
      e.regs 9 = ExecCNF.tautology SubexpFrontend.negateCode C ∧
      e.stacks 1 = [ExecCNF.tautology SubexpFrontend.negateCode C] ∧
      e.stacks 2 = encodedClause C ∧
      (∀ i : Fin 8, i ≠ 1 → i ≠ 2 → e.stacks i = []) := by
  let a := initialized d
  have hinit := initialize_eval d (hready 4 (by decide))
  have ha0 : a.stacks 0 = encodedClause C := by
    simpa [a, initialized, StackRoutines.copyStacks] using hsource
  have ha7 : a.stacks 7 = [] := by
    simpa [a, initialized, StackRoutines.copyStacks] using hready 7 (by decide)
  have ha : invariant C a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [a, initialized, StackRoutines.copyStacks, hsource,
        hready 1 (by decide), hready 2 (by decide), hready 3 (by decide),
        hready 4 (by decide), hready 5 (by decide), hready 6 (by decide)]
  have haState : RecordPrograms.state ports a (a.regs 7) (a.regs 8) (a.regs 9)
      (Encoding.encodeList id (literalRecords C) ++ []) [] = a :=
    RecordPrograms.state_eq_self ports a _ _ _ _ _ rfl rfl rfl
      (by simpa [ports, ← encodedClause_records] using ha0) ha7
  obtain ⟨m, b, hm, hb, hloop⟩ := RecordPrograms.iterate_run_on ports callback
    (oppositePresent C) (perLiteralCost C) (invariant C) UnaryPayload
    (callback_contract C) (literalRecords C) [] a (valid_literalRecords C) ha
    (a.regs 7) (a.regs 8) (a.regs 9)
  rw [haState, any_oppositePresent] at hloop
  let middle := RecordPrograms.state ports b false true
    (ExecCNF.tautology SubexpFrontend.negateCode C)
    (RecordPrograms.unread (oppositePresent C) (literalRecords C) []) []
  have hm1 : middle.stacks 1 = [] := by
    simpa [middle, RecordPrograms.state, ports] using hb.2.1
  have hfinish := finish_eval middle hm1
  let n := (7 * (d.stacks 0).length + 5) + (m + (2 * (middle.stacks 0).length + 4))
  refine ⟨n, ?_, finished middle, ?_, ?_, ?_, ?_, ?_⟩
  · have hbudget := budget_le C (literalRecords C)
    rw [← encodedClause_records] at hbudget
    have hres := ExecCNFSubset.unread_length_le (oppositePresent C) (literalRecords C)
    rw [← encodedClause_records] at hres
    have hm0 : middle.stacks 0 =
        RecordPrograms.unread (oppositePresent C) (literalRecords C) [] := by
      simp [middle, RecordPrograms.state, ports]
    dsimp [n]
    rw [hsource, hm0]
    nlinarith
  · exact hinit.seq (hloop.seq hfinish)
  · simp [finished, middle, readRegs, RecordPrograms.state, ports]
  · simp [finished, middle, RecordPrograms.state, ports]
  · simpa [finished, middle, ExecCNFSubset.cleared, StackRoutines.clearStacks,
      RecordPrograms.state, ports] using hb.1
  · intro i hi1 hi2
    fin_cases i
    · simp [finished, StackRoutines.clearStacks]
    · exact (hi1 rfl).elim
    · exact (hi2 rfl).elim
    · simpa [finished, middle, ExecCNFSubset.cleared, StackRoutines.clearStacks,
        RecordPrograms.state, ports] using hb.2.2.1
    · simpa [finished, middle, ExecCNFSubset.cleared, StackRoutines.clearStacks,
        RecordPrograms.state, ports] using hb.2.2.2.1
    · simpa [finished, middle, ExecCNFSubset.cleared, StackRoutines.clearStacks,
        RecordPrograms.state, ports] using hb.2.2.2.2.1
    · simpa [finished, middle, ExecCNFSubset.cleared, StackRoutines.clearStacks,
        RecordPrograms.state, ports] using hb.2.2.2.2.2
    · simp [finished, middle, StackRoutines.clearStacks,
        RecordPrograms.state, ports]

theorem tautology_runsIn (C : List ℕ) (d : Data)
    (hsource : d.stacks 0 = encodedClause C) (hready : Ready d) :
    ∃ e : Data,
      e.regs 9 = ExecCNF.tautology SubexpFrontend.negateCode C ∧
      e.stacks 1 = [ExecCNF.tautology SubexpFrontend.negateCode C] ∧
      e.stacks 2 = encodedClause C ∧
      (∀ i : Fin 8, i ≠ 1 → i ≠ 2 → e.stacks i = []) ∧
      RunsIn program (200 * ((encodedClause C).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  obtain ⟨n, hn, e, he, hr, ho, hc, hw⟩ := tautology_eval C d hsource hready
  refine ⟨e, hr, ho, hc, hw, n + 1, ?_, compiled_halt_trace he 0 1⟩
  have hpos : 0 < ((encodedClause C).length + 1) ^ 2 := pow_pos (by omega) _
  omega

end SubexponentialSAT.SubexpTautologyProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpTautologyFilterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.absorb_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.eraseClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.normalize_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.removeTautologies_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual tautological-clause filtering

The outer record loop runs the checked clause-tautology machine on each clause,
emits exactly the clauses that it rejects as tautologies, and restores their
original list order. The Boolean predicates below specify this concrete code;
they are not instructions available to the machine.
-/

namespace SubexponentialSAT.SubexpTautologyFilterProgram

open BitProgram StructuredCalls

theorem decodeFields_literalRecords (C : List ℕ) :
    decodeFields (SubexpTautologyProgram.literalRecords C) = some C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    change decodeFields (C.map Encoding.encodeNat) = some C at ih
    simp [SubexpTautologyProgram.literalRecords, decodeFields, ih]

@[simp] theorem decodeClause_encodedClause (C : List ℕ) :
    decodeClause (SubexpTautologyProgram.encodedClause C) = some C := by
  rw [SubexpTautologyProgram.encodedClause_records]
  change (do
    let (fields, rest) ← ProgramEncoding.readRecords
      (ProgramEncoding.encodeRecords (SubexpTautologyProgram.literalRecords C))
    if rest.isEmpty then decodeFields fields else none) = some C
  simp [decodeFields_literalRecords]

@[simp] theorem keepClause_encodedClause (C : List ℕ) :
    keepClause (SubexpTautologyProgram.encodedClause C) =
      !(ExecCNF.tautology SubexpFrontend.negateCode C) := by
  simp [keepClause]

theorem coreRegister_injective : Function.Injective coreRegister := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 13 => i.val) h)

theorem coreStack_injective : Function.Injective coreStack := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun i : Fin 11 => i.val) h
  simp only [coreStack] at he
  omega

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stackValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem coreCall_eval (C : List ℕ) (d : Data)
    (hsource : d.stacks 3 = SubexpTautologyProgram.encodedClause C)
    (hready : ∀ i : Fin 8, i ≠ 0 → d.stacks (coreStack i) = []) :
    ∃ n ≤ 200 * ((SubexpTautologyProgram.encodedClause C).length + 1) ^ 2,
      ∃ e : Data, Eval coreCall n d e ∧
      e.regs 9 = ExecCNF.tautology SubexpFrontend.negateCode C ∧
      e.stacks 4 = [ExecCNF.tautology SubexpFrontend.negateCode C] ∧
      e.stacks 5 = SubexpTautologyProgram.encodedClause C ∧
      (∀ i : Fin 8, i ≠ 1 → i ≠ 2 → e.stacks (coreStack i) = []) ∧
      (∀ i : Fin 11, i.val < 3 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 13, 10 ≤ i.val → e.regs i = d.regs i) := by
  let a : SubexpTautologyProgram.Data :=
    ⟨d.regs ∘ coreRegister, d.stacks ∘ coreStack⟩
  have ha0 : a.stacks 0 = SubexpTautologyProgram.encodedClause C := hsource
  have ha : SubexpTautologyProgram.Ready a := hready
  obtain ⟨b, hbreg, hbout, hbclause, hbclear, n, hn, hbtrace⟩ :=
    SubexpTautologyProgram.tautology_runsIn C a ha0 ha
  let e := embedState coreRegister coreStack d b
  have he := eval_call_lifted SubexpTautologyProgram.program coreRegister coreStack d
    coreRegister_injective coreStack_injective hbtrace
  rw [embed_restricted _ _ coreRegister_injective coreStack_injective] at he
  refine ⟨n, hn, e, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (embedState_register coreRegister coreStack d b coreRegister_injective 9).trans hbreg
  · exact (embedState_stack coreRegister coreStack d b coreStack_injective 1).trans hbout
  · exact (embedState_stack coreRegister coreStack d b coreStack_injective 2).trans hbclause
  · intro i hi1 hi2
    exact (embedState_stack coreRegister coreStack d b coreStack_injective i).trans
      (hbclear i hi1 hi2)
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j, hj⟩
    have hval := congrArg (fun i : Fin 11 => i.val) hj
    simp only [coreStack] at hval
    omega
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j, hj⟩
    have hval := congrArg (fun i : Fin 13 => i.val) hj
    have hjlt := j.isLt
    simp only [coreRegister, Fin.val_castAdd] at hval
    omega

theorem transfer_eval (source target : Fin 11) (hne : source ≠ target) (d : Data) :
    Eval (transfer source target) (3 * (d.stacks source).length + 3)
      d (transferred source target d) := by
  have h := StackRoutines.transferProgram_trace (r := 13) (s := 11) source target 0 1
    hne (by decide) d.regs d.stacks
  have hh := StackRoutines.halt_after_trace (transferProgram source target) h 3 rfl rfl
  apply Eval.call
  simpa [transferProgram, StackRoutines.transferResult, transferred,
    StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem clear_eval (port : Fin 11) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace (r := 13) (s := 11) port 0 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace (clearProgram port) h 2 rfl rfl
  apply Eval.call
  simpa [clearProgram, StackRoutines.clearResult, cleared,
    StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem emitRegister_injective : Function.Injective emitRegister := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun i : Fin 13 => i.val) h
  simp only [emitRegister] at he
  omega

theorem emitStack_injective : Function.Injective emitStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [emitStack]

theorem emitCall_eval (bits : List Bool) (d : Data) (hpayload : d.stacks 1 = bits.reverse) :
    ∃ e : Data,
      Eval emitCall (SubexpNormalizeProgram.emitIfSelectedSteps (d.regs 12) bits + 1) d e ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = (if d.regs 12 then true :: (Encoding.frame bits ++ d.stacks 2)
        else d.stacks 2) ∧
      (∀ i : Fin 11, 3 ≤ i.val → e.stacks i = d.stacks i) ∧
      e.regs 10 = false ∧ e.regs 11 = true ∧ e.regs 12 = false := by
  let a := SubexpNormalizeProgram.filterState (d.regs 10) (d.regs 11) (d.regs 12)
    (d.stacks 0) (d.stacks 3) (d.stacks 2) bits.reverse
  let b := SubexpNormalizeProgram.filterState false true false
    (d.stacks 0) (d.stacks 3)
    (if d.regs 12 then true :: (Encoding.frame bits ++ d.stacks 2) else d.stacks 2) []
  have ha : a = ⟨d.regs ∘ emitRegister, d.stacks ∘ emitStack⟩ := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> simp [
        SubexpPostfixControl.quadruple, emitStack, hpayload]
  let e := embedState emitRegister emitStack d b
  have he := eval_call_lifted SubexpNormalizeProgram.emitIfSelectedProgram
    emitRegister emitStack d emitRegister_injective emitStack_injective
    (SubexpNormalizeProgram.emitIfSelected_trace (d.regs 12) bits (d.stacks 0)
      (d.stacks 3) (d.stacks 2) (d.regs 10) (d.regs 11))
  change Eval emitCall (SubexpNormalizeProgram.emitIfSelectedSteps (d.regs 12) bits + 1)
    (embedState emitRegister emitStack d a) e at he
  rw [ha, embed_restricted _ _ emitRegister_injective emitStack_injective] at he
  refine ⟨e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact embedState_stack emitRegister emitStack d b emitStack_injective 0
  · exact embedState_stack emitRegister emitStack d b emitStack_injective 3
  · exact embedState_stack emitRegister emitStack d b emitStack_injective 2
  · intro i hi
    by_cases h3 : i = 3
    · subst i
      exact embedState_stack emitRegister emitStack d b emitStack_injective 1
    · apply embedState_stack_frame
      rintro ⟨j, hj⟩
      fin_cases j <;> simp [emitStack] at hj <;> subst i <;> omega
  · exact embedState_register emitRegister emitStack d b emitRegister_injective 0
  · exact embedState_register emitRegister emitStack d b emitRegister_injective 1
  · exact embedState_register emitRegister emitStack d b emitRegister_injective 2

theorem select_eval (d : Data) :
    Eval (RecordPrograms.atom (.bnot 12 9)) 1 d (selected d) := by
  have h : (StructuredProgram.Atom.bnot (r := 13) (s := 11) 12 9).eval d = selected d := rfl
  rw [← h]
  exact .base (.atom _ _)

theorem callback_eval (C : List ℕ) (d : Data)
    (hpayload : d.stacks 1 = (SubexpTautologyProgram.encodedClause C).reverse)
    (valid : invariant d) :
    ∃ n ≤ perClauseCost (SubexpTautologyProgram.encodedClause C), ∃ e : Data,
      Eval callback n d e ∧ invariant e ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = (if keepClause (SubexpTautologyProgram.encodedClause C) then
        true :: (Encoding.frame (SubexpTautologyProgram.encodedClause C) ++ d.stacks 2)
        else d.stacks 2) ∧
      e.regs 10 = false ∧ e.regs 11 = true ∧ e.regs 12 = false := by
  let a := transferred 1 3 d
  have ha3 : a.stacks 3 = SubexpTautologyProgram.encodedClause C := by
    simp [a, transferred, StackRoutines.transferStacks, hpayload, valid 3 (by decide)]
  have haReady : ∀ i : Fin 8, i ≠ 0 → a.stacks (coreStack i) = [] := by
    intro i hi
    have hv : 0 < i.val := by
      have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      omega
    have hneq1 : coreStack i ≠ 1 := by
      intro h
      have := congrArg (fun j : Fin 11 => j.val) h
      simp only [coreStack] at this
      omega
    have hneq3 : coreStack i ≠ 3 := by
      intro h
      have := congrArg (fun j : Fin 11 => j.val) h
      simp only [coreStack] at this
      omega
    simpa [a, transferred, StackRoutines.transferStacks, hneq1, hneq3] using
      valid (coreStack i) (by simp [coreStack])
  obtain ⟨m, hm, b, hcore, hbreg, hb4, hb5, hbclear, hbframe, hbregs⟩ :=
    coreCall_eval C a ha3 haReady
  let c := transferred 5 1 b
  let f := selected (cleared 4 c)
  have hb1 : b.stacks 1 = [] := by
    simpa [a, transferred, StackRoutines.transferStacks] using hbframe 1 (by decide)
  have hc1 : c.stacks 1 = (SubexpTautologyProgram.encodedClause C).reverse := by
    simp [c, transferred, StackRoutines.transferStacks, hb1, hb5]
  have hc4 : c.stacks 4 = [ExecCNF.tautology SubexpFrontend.negateCode C] := by
    simpa [c, transferred, StackRoutines.transferStacks] using hb4
  have hf1 : f.stacks 1 = (SubexpTautologyProgram.encodedClause C).reverse := by
    simpa [f, selected, cleared, StackRoutines.clearStacks] using hc1
  have hf12 : f.regs 12 = !(ExecCNF.tautology SubexpFrontend.negateCode C) := by
    simp [f, selected, cleared, transferred, c, readRegs, hbreg]
  have hf0 : f.stacks 0 = d.stacks 0 := by
    simpa [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
      StackRoutines.transferStacks, a] using hbframe 0 (by decide)
  have hf2 : f.stacks 2 = d.stacks 2 := by
    simpa [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
      StackRoutines.transferStacks, a] using hbframe 2 (by decide)
  have hvalidf : invariant f := by
    intro i hi
    fin_cases i
    · simp at hi
    · simp at hi
    · simp at hi
    · simpa [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
        StackRoutines.transferStacks, coreStack] using hbclear 0 (by decide) (by decide)
    · simp [f, selected, cleared, StackRoutines.clearStacks]
    · simp [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
        StackRoutines.transferStacks]
    · simpa [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
        StackRoutines.transferStacks, coreStack] using hbclear 3 (by decide) (by decide)
    · simpa [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
        StackRoutines.transferStacks, coreStack] using hbclear 4 (by decide) (by decide)
    · simpa [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
        StackRoutines.transferStacks, coreStack] using hbclear 5 (by decide) (by decide)
    · simpa [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
        StackRoutines.transferStacks, coreStack] using hbclear 6 (by decide) (by decide)
    · simpa [f, selected, cleared, c, transferred, StackRoutines.clearStacks,
        StackRoutines.transferStacks, coreStack] using hbclear 7 (by decide) (by decide)
  obtain ⟨e, hemit, he0, he1, he2, heframe, he10, he11, he12⟩ :=
    emitCall_eval (SubexpTautologyProgram.encodedClause C) f hf1
  let n := (3 * (d.stacks 1).length + 3) +
    (m + ((3 * (b.stacks 5).length + 3) +
      ((2 * (c.stacks 4).length + 3) +
        (1 + (SubexpNormalizeProgram.emitIfSelectedSteps (f.regs 12)
          (SubexpTautologyProgram.encodedClause C) + 1)))))
  refine ⟨n, ?_, e, ?_, ?_, he0.trans hf0, he1, ?_, he10, he11, he12⟩
  · have hecost := SubexpNormalizeProgram.emitIfSelected_steps_le (f.regs 12)
      (SubexpTautologyProgram.encodedClause C)
    dsimp [n, perClauseCost]
    rw [hpayload, hb5, hc4]
    simp only [List.length_reverse, List.length_cons, List.length_nil]
    have hsquare : (SubexpTautologyProgram.encodedClause C).length + 1 ≤
        ((SubexpTautologyProgram.encodedClause C).length + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hslack : 11 * (SubexpTautologyProgram.encodedClause C).length + 24 ≤
        50 * ((SubexpTautologyProgram.encodedClause C).length + 1) ^ 2 := by
      calc
        11 * (SubexpTautologyProgram.encodedClause C).length + 24 ≤
            50 * ((SubexpTautologyProgram.encodedClause C).length + 1) := by omega
        _ ≤ 50 * ((SubexpTautologyProgram.encodedClause C).length + 1) ^ 2 :=
          Nat.mul_le_mul_left 50 hsquare
    omega
  · exact (transfer_eval 1 3 (by decide) d).seq
      (hcore.seq ((transfer_eval 5 1 (by decide) b).seq
        ((clear_eval 4 c).seq ((select_eval (cleared 4 c)).seq hemit))))
  · intro i hi
    exact (heframe i hi).trans (hvalidf i hi)
  · simpa [hf12, hf2] using he2

theorem callback_contract :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false)
      perClauseCost invariant (SubexpNormalizeProgram.FilterEffect 2 keepClause) ClausePayload := by
  intro bits tail base hbits hbase
  obtain ⟨C, rfl⟩ := hbits
  let d := RecordPrograms.state ports base false true false tail
    (SubexpTautologyProgram.encodedClause C).reverse
  have hd1 : d.stacks 1 = (SubexpTautologyProgram.encodedClause C).reverse := by
    simp [d, RecordPrograms.state, ports]
  have hd0 : d.stacks 0 = tail := by simp [d, RecordPrograms.state, ports]
  have hd2 : d.stacks 2 = base.stacks 2 := by simp [d, RecordPrograms.state, ports]
  have hdvalid : invariant d := by
    intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; omega
    have h1 : i ≠ 1 := by intro h; subst i; omega
    simpa [d, RecordPrograms.state, ports, h0, h1] using hbase i hi
  obtain ⟨n, hn, e, he, hv, he0, he1, he2, he10, he11, he12⟩ :=
    callback_eval C d hd1 hdvalid
  have heState : RecordPrograms.state ports e false true false tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ he10 he11 he12 (he0.trans hd0) he1
  refine ⟨n, e, hn, hv, ?_, ?_⟩
  · simpa [SubexpNormalizeProgram.FilterEffect, hd2] using he2
  · rw [heState]
    exact he

theorem encodedFormula_records (F : List (List ℕ)) :
    encodedFormula F = Encoding.encodeList id (formulaRecords F) := by
  induction F with
  | nil => rfl
  | cons C F ih => simpa [encodedFormula, formulaRecords, Encoding.encodeList] using ih

theorem valid_formulaRecords (F : List (List ℕ)) :
    ∀ bits ∈ formulaRecords F, ClausePayload bits := by
  intro bits hb
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hb
  exact ⟨C, rfl⟩

theorem filtered_formulaRecords (F : List (List ℕ)) :
    (formulaRecords F).filter keepClause =
      formulaRecords (ExecCNF.removeTautologies SubexpFrontend.negateCode F) := by
  change (F.map SubexpTautologyProgram.encodedClause).filter keepClause =
    (F.filter (fun C => !(ExecCNF.tautology SubexpFrontend.negateCode C))).map
      SubexpTautologyProgram.encodedClause
  induction F with
  | nil => rfl
  | cons C F ih =>
    cases h : !(ExecCNF.tautology SubexpFrontend.negateCode C) <;>
      simp [ h, ih]

theorem filter_budget_le (records : List (List Bool)) :
    3 + RecordPrograms.budget perClauseCost records ≤
      300 * ((Encoding.encodeList id records).length + 1) ^ 2 := by
  induction records with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]
  | cons bits records ih =>
    simp only [RecordPrograms.budget, perClauseCost, Encoding.length_encodeList_cons, id_eq]
    have hproduct : 0 ≤ bits.length * (Encoding.encodeList id records).length := Nat.zero_le _
    nlinarith

theorem encoded_filter_length_le (records : List (List Bool)) :
    (Encoding.encodeList id (records.filter keepClause)).length ≤
      (Encoding.encodeList id records).length := by
  induction records with
  | nil => rfl
  | cons bits records ih =>
    cases h : keepClause bits <;>
      simp [ h, Encoding.length_encodeList_cons] <;> omega

theorem encoded_reverse_length (records : List (List Bool)) :
    (Encoding.encodeList id records.reverse).length = (Encoding.encodeList id records).length := by
  change (ProgramEncoding.encodeRecords records.reverse).length =
    (ProgramEncoding.encodeRecords records).length
  simp [ProgramEncoding.encodeRecords_length, List.map_reverse]

theorem scan_eval (records acc : List (List Bool)) (d : Data)
    (valid : invariant d) (hacc : d.stacks 2 = Encoding.encodeList id acc)
    (hrecords : ∀ bits ∈ records, ClausePayload bits) (v p f : Bool) :
    ∃ n ≤ 300 * ((Encoding.encodeList id records).length + 1) ^ 2, ∃ next : Data,
      invariant next ∧
      next.stacks 2 = Encoding.encodeList id ((records.filter keepClause).reverse ++ acc) ∧
      Eval scan n
        (RecordPrograms.state ports d v p f (Encoding.encodeList id records) [])
        (RecordPrograms.state ports next false true false [] []) := by
  obtain ⟨n, next, hn, hnext, hhistory, he⟩ := RecordPrograms.iterate_run_with_on
    ports callback (fun _ => false) perClauseCost invariant
    (SubexpNormalizeProgram.FilterEffect 2 keepClause) ClausePayload callback_contract
    records [] d hrecords valid v p f
  have hout := SubexpNormalizeProgram.filterVisits_result 2 keepClause hhistory acc hacc
  have hany : records.any (fun _ => false) = false := by
    induction records <;> simp_all
  exact ⟨n, hn.trans (filter_budget_le records), next, hnext, hout,
    by simpa [scan, hany, SubexpNormalizeProgram.unread_false] using he⟩

theorem reverseStack_injective : Function.Injective reverseStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [reverseStack]

theorem reverseCall_eval (records acc : List (List Bool)) (d : Data)
    (hsource : d.stacks 2 = Encoding.encodeList id records)
    (houtput : d.stacks 0 = Encoding.encodeList id acc) (hpayload : d.stacks 1 = []) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length, ∃ e : Data,
      Eval reverseCall n d e ∧
      e.stacks 0 = Encoding.encodeList id (records.reverse ++ acc) ∧
      e.stacks 1 = [] ∧ e.stacks 2 = [] ∧
      (∀ i : Fin 11, 3 ≤ i.val → e.stacks i = d.stacks i) := by
  let a : State 3 4 := ⟨d.regs ∘ emitRegister, d.stacks ∘ reverseStack⟩
  have ha : a = SubexpNormalizeProgram.filterState (d.regs 10) (d.regs 11) (d.regs 12)
      (Encoding.encodeList id records) (d.stacks 3) (Encoding.encodeList id acc) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [ emitRegister ]
    · funext i
      fin_cases i <;> simp [ reverseStack,
        hsource, houtput, hpayload]
  obtain ⟨n, hn, ht⟩ := SubexpNormalizeProgram.reverseRecords_runsIn records acc []
    (d.stacks 3) (d.regs 10) (d.regs 11) (d.regs 12)
  simp only [List.append_nil] at ht
  rw [← ha] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.reverseRecordsProgram
    emitRegister reverseStack d emitRegister_injective reverseStack_injective ht
  rw [embed_restricted _ _ emitRegister_injective reverseStack_injective] at he
  let b := SubexpNormalizeProgram.filterState false true false [] (d.stacks 3)
    (Encoding.encodeList id (records.reverse ++ acc)) []
  let e := embedState emitRegister reverseStack d b
  have hstack (i : Fin 4) : e.stacks (reverseStack i) = b.stacks i :=
    embedState_stack _ _ _ _ reverseStack_injective i
  refine ⟨n, hn, e, he, ?_, ?_, ?_, ?_⟩
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 2
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 3
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 0
  · intro i hi
    by_cases h3 : i = 3
    · subst i
      simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 1
    · apply embedState_stack_frame
      rintro ⟨j, hj⟩
      fin_cases j <;> simp [reverseStack] at hj <;> subst i <;> omega

theorem pushFalse_eval (stack : Fin 11) (d : Data) : Eval (pushFalse stack) 2 d (pushed stack d) := by
  let middle : Data := ⟨Function.update d.regs 0 false, d.stacks⟩
  have h1 : Eval (RecordPrograms.atom (.set 0 false)) 1 d middle := by
    apply Eval.base
    simpa [middle, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.set (r := 13) (s := 11) 0 false) d
  have h2 : Eval (RecordPrograms.atom (.push stack 0)) 1 middle (pushed stack d) := by
    apply Eval.base
    simpa [middle, pushed, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 13) (s := 11) stack 0) middle
  exact Eval.seq h1 h2

theorem ready_iff (d : Data) : Ready d ↔ ∀ i : Fin 11, i ≠ 0 → d.stacks i = [] := by
  constructor
  · rintro ⟨hc, h1, h2⟩ i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact h1
    · exact h2
    · exact hc 3 (by decide)
    · exact hc 4 (by decide)
    · exact hc 5 (by decide)
    · exact hc 6 (by decide)
    · exact hc 7 (by decide)
    · exact hc 8 (by decide)
    · exact hc 9 (by decide)
    · exact hc 10 (by decide)
  · intro h
    refine ⟨?_, h 1 (by decide), h 2 (by decide)⟩
    intro i hi
    apply h i
    intro he
    subst i
    contradiction

theorem filter_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 0 = encodedFormula F) (hready : Ready d) :
    ∃ n ≤ 399 * ((encodedFormula F).length + 1) ^ 2, ∃ e : Data,
      Eval filter n d e ∧ Ready e ∧
      e.stacks 0 = encodedFormula (ExecCNF.removeTautologies SubexpFrontend.negateCode F) := by
  rcases hready with ⟨hvalid, hpayload, houtput⟩
  let a := pushed 2 d
  have ha : invariant a := by
    intro i hi
    have hne : i ≠ 2 := by intro h; subst i; omega
    simpa [a, pushed, hne] using hvalid i hi
  have ha2 : a.stacks 2 = Encoding.encodeList id [] := by
    simp [a, pushed, houtput, Encoding.encodeList]
  obtain ⟨n, hn, next, hnext, hout, hscan⟩ := scan_eval (formulaRecords F) [] a ha ha2
    (valid_formulaRecords F) (a.regs 10) (a.regs 11) (a.regs 12)
  have hstart : RecordPrograms.state ports a (a.regs 10) (a.regs 11) (a.regs 12)
      (Encoding.encodeList id (formulaRecords F)) [] = a :=
    RecordPrograms.state_eq_self ports a _ _ _ _ _ rfl rfl rfl
      (by
        change Function.update d.stacks 2 (false :: d.stacks 2) ports.source =
          Encoding.encodeList id (formulaRecords F)
        rw [show ports.source = (0 : Fin 11) from rfl]
        simpa [← encodedFormula_records] using hsource)
      (by
        change Function.update d.stacks 2 (false :: d.stacks 2) ports.payload = []
        rw [show ports.payload = (1 : Fin 11) from rfl]
        simpa using hpayload)
  rw [hstart] at hscan
  let b := RecordPrograms.state ports next false true false [] []
  let c := pushed 0 b
  have hcvalid : invariant c := by
    intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; omega
    have h1 : i ≠ 1 := by intro h; subst i; omega
    simpa [c, pushed, b, RecordPrograms.state, ports, h0, h1] using hnext i hi
  have hc2 : c.stacks 2 =
      Encoding.encodeList id ((formulaRecords F).filter keepClause).reverse := by
    simpa [c, pushed, b, RecordPrograms.state, ports] using hout
  have hc0 : c.stacks 0 = Encoding.encodeList id [] := by
    simp [c, pushed, b, RecordPrograms.state, ports, Encoding.encodeList]
  have hc1 : c.stacks 1 = [] := by simp [c, pushed, b, RecordPrograms.state, ports]
  obtain ⟨m, hm, e, hreverse, he0, he1, he2, heframe⟩ :=
    reverseCall_eval ((formulaRecords F).filter keepClause).reverse [] c hc2 hc0 hc1
  have hfilterlen := encoded_filter_length_le (formulaRecords F)
  rw [encoded_reverse_length] at hm
  refine ⟨2 + (n + (2 + m)), ?_, e, ?_, ?_, ?_⟩
  · rw [← encodedFormula_records] at hn hfilterlen
    nlinarith
  · exact (pushFalse_eval 2 d).seq (hscan.seq ((pushFalse_eval 0 b).seq hreverse))
  · refine ⟨?_, he1, he2⟩
    intro i hi
    exact (heframe i hi).trans (hcvalid i hi)
  · simpa [filtered_formulaRecords, ← encodedFormula_records] using he0

theorem filtered_length_le (F : List (List ℕ)) :
    (encodedFormula (ExecCNF.removeTautologies SubexpFrontend.negateCode F)).length ≤
      (encodedFormula F).length := by
  rw [encodedFormula_records, ← filtered_formulaRecords, encodedFormula_records]
  exact encoded_filter_length_le _

end SubexponentialSAT.SubexpTautologyFilterProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizationPrefixProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!+# Actual literal cleanup followed by tautology removal

This is a fixed program on the original declared variable universe. Its two
stages use the same input/output port and restore empty work stacks. The exact
list order and the length bound are retained for subsequent clause absorption.
-/

namespace SubexponentialSAT.SubexpNormalizationPrefixProgram

open BitProgram StructuredCalls

theorem preprocess_length_le (F : List (List ℕ)) :
    (formulaCode (preprocess F)).length ≤ (formulaCode F).length :=
  (SubexpTautologyFilterProgram.filtered_length_le (ExecCNF.cleanLiterals F)).trans
    (ExecCleanLiteralsProgram.cleaned_length_le F)

theorem command_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 0 = formulaCode F) (hready : Ready d) :
    ∃ n ≤ 999 * ((formulaCode F).length + 1) ^ 2, ∃ e : Data,
      Eval command n d e ∧ Ready e ∧ e.stacks 0 = formulaCode (preprocess F) := by
  obtain ⟨n, hn, middle, hclean, hmiddle, hout⟩ :=
    ExecCleanLiteralsProgram.clean_eval F d hsource hready
  have hnext : SubexpTautologyFilterProgram.Ready middle :=
    (SubexpTautologyFilterProgram.ready_iff middle).mpr
      ((ExecCleanLiteralsProgram.ready_iff middle).mp hmiddle)
  obtain ⟨m, hm, e, hfilter, he, heout⟩ :=
    SubexpTautologyFilterProgram.filter_eval (ExecCNF.cleanLiterals F) middle hout hnext
  have hlen := ExecCleanLiteralsProgram.cleaned_length_le F
  have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 2
  have hm' : m ≤ 399 * ((formulaCode F).length + 1) ^ 2 :=
    hm.trans (Nat.mul_le_mul_left 399 hsq)
  refine ⟨n + m, ?_, e, hclean.seq hfilter, ?_, heout⟩
  · nlinarith
  · exact (ExecCleanLiteralsProgram.ready_iff e).mpr
      ((SubexpTautologyFilterProgram.ready_iff e).mp he)

theorem program_runsIn (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 0 = formulaCode F) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 0 = formulaCode (preprocess F) ∧
      RunsIn program (1000 * ((formulaCode F).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  obtain ⟨n, hn, e, he, hready', hout⟩ := command_eval F d hsource hready
  refine ⟨e, hready', hout, n + 1, ?_, compiled_halt_trace he 0 0⟩
  have hpos : 0 < ((formulaCode F).length + 1) ^ 2 := pow_pos (by omega) _
  omega

end SubexponentialSAT.SubexpNormalizationPrefixProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizationProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!+# Fixed-control encoded CNF normalization

The common boundary uses stack 13 for the formula and empty work stacks.
Literal cleanup and tautology removal are lifted into that boundary here;
clause deduplication and strict-subset deletion use the same boundary.
-/

namespace SubexponentialSAT.SubexpNormalizationProgram

open BitProgram StructuredCalls

theorem clauseCode_fields (C : List ℕ) :
    ExecClauseRelationScan.encodeClause (C.map Encoding.encodeNat) =
      ExecCleanLiteralsProgram.clauseCode C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    simpa [ExecClauseRelationScan.encodeClause, ExecCleanLiteralsProgram.clauseCode,
      Encoding.encodeList] using ih

theorem formulaCode_fields (F : List (List ℕ)) :
    ExecClauseRelationScan.encodeFormula (bitFields F) = formulaCode F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    simpa [ExecClauseRelationScan.encodeFormula, bitFields, formulaCode,
      ExecCleanLiteralsProgram.formulaCode, Encoding.encodeList, clauseCode_fields] using ih

theorem removeSupersets_dedup (F : List (List ℕ)) :
    removeSupersets (ExecCNF.dedupClauses F) = ExecCNF.absorb F :=
  (ExecCNF.absorb_eq_filter_dedup F).symm

theorem dedup_length_le (F : List (List ℕ)) :
    (formulaCode (ExecCNF.dedupClauses F)).length ≤ (formulaCode F).length :=
  ExecCNF.length_encodeList_dedupClauses_le _ _

theorem prefixRegister_injective : Function.Injective prefixRegister := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 15 => i.val) h)

theorem prefixStack_injective : Function.Injective prefixStack := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun i : Fin 16 => i.val) h
  simp only [prefixStack] at he
  omega

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stackValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem prefixCall_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode F) (hready : Ready d) :
    ∃ n ≤ 1000 * ((formulaCode F).length + 1) ^ 2, ∃ e : Data,
      Eval prefixCall n d e ∧ Ready e ∧
      e.stacks 13 = formulaCode (SubexpNormalizationPrefixProgram.preprocess F) := by
  let a : SubexpNormalizationPrefixProgram.Data :=
    ⟨d.regs ∘ prefixRegister, d.stacks ∘ prefixStack⟩
  have ha0 : a.stacks 0 = formulaCode F := hsource
  have ha : SubexpNormalizationPrefixProgram.Ready a := by
    apply (ExecCleanLiteralsProgram.ready_iff a).mpr
    intro i hi
    exact hready (prefixStack i) (fun he => hi (prefixStack_injective he))
  obtain ⟨b, hbready, hbout, n, hn, hbtrace⟩ :=
    SubexpNormalizationPrefixProgram.program_runsIn F a ha0 ha
  let e := embedState prefixRegister prefixStack d b
  have he := eval_call_lifted SubexpNormalizationPrefixProgram.program prefixRegister prefixStack d
    prefixRegister_injective prefixStack_injective hbtrace
  rw [embed_restricted _ _ prefixRegister_injective prefixStack_injective] at he
  refine ⟨n, hn, e, he, ?_, ?_⟩
  · intro i hi
    by_cases hp : ∃ j, prefixStack j = i
    · obtain ⟨j, rfl⟩ := hp
      have hj : j ≠ 0 := by
        intro h
        subst j
        exact hi rfl
      exact (embedState_stack prefixRegister prefixStack d b prefixStack_injective j).trans
        ((ExecCleanLiteralsProgram.ready_iff b).mp hbready j hj)
    · exact (embedState_stack_frame prefixRegister prefixStack d b i hp).trans (hready i hi)
  · exact (embedState_stack prefixRegister prefixStack d b prefixStack_injective 0).trans hbout

theorem dedupCall_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode F) (hready : Ready d) :
    ∃ n ≤ 1200 * ((formulaCode F).length + 1) ^ 2, ∃ e : Data,
      Eval dedupCall n d e ∧ Ready e ∧
      e.stacks 13 = formulaCode (ExecCNF.dedupClauses F) := by
  obtain ⟨e, he, hout, n, hn, ht⟩ := ExecClauseDedupProgram.program_runsIn F d hsource hready
  exact ⟨n, hn, e, .call _ ht, he, hout⟩

theorem filtered_fields (F : List (List ℕ)) :
    ExecClauseFiltersProgram.filtered .strictSubset (bitFields F) (bitFields F) =
      bitFields (removeSupersets F) := by
  simp only [ExecClauseFiltersProgram.filtered, bitFields, removeSupersets,
    List.filter_map, List.any_map, Function.comp_def, ExecClauseRelationScan.test,
    ExecCNFCodeTransport.strictSubset_map Encoding.encodeNat Encoding.encodeNat_injective]

theorem removeSupersetsCall_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode F) (hready : Ready d) :
    ∃ n ≤ 1000 * ((formulaCode F).length + 1) ^ 2, ∃ e : Data,
      Eval removeSupersetsCall n d e ∧ Ready e ∧
      e.stacks 13 = formulaCode (removeSupersets F) := by
  have hs : d.stacks 13 = ExecClauseRelationScan.encodeFormula (bitFields F) := by
    simpa only [formulaCode_fields] using hsource
  obtain ⟨e, he, hout, n, hn, ht⟩ :=
    ExecClauseFiltersProgram.selfFilter_runsIn .strictSubset (bitFields F) d hs hready
  rw [filtered_fields, formulaCode_fields] at hout
  rw [formulaCode_fields] at hn
  exact ⟨n, hn, e, .call _ ht, he, hout⟩

theorem command_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode F) (hready : Ready d) :
    ∃ n ≤ 3200 * ((formulaCode F).length + 1) ^ 2, ∃ e : Data,
      Eval command n d e ∧ Ready e ∧
      e.stacks 13 = formulaCode (ExecCNF.normalize SubexpFrontend.negateCode F) := by
  obtain ⟨n, hn, a, hprefix, ha, haout⟩ := prefixCall_eval F d hsource hready
  obtain ⟨m, hm, b, hdup, hb, hbout⟩ :=
    dedupCall_eval (SubexpNormalizationPrefixProgram.preprocess F) a haout ha
  obtain ⟨q, hq, e, hfilter, he, heout⟩ := removeSupersetsCall_eval
    (ExecCNF.dedupClauses (SubexpNormalizationPrefixProgram.preprocess F)) b hbout hb
  have hpre := SubexpNormalizationPrefixProgram.preprocess_length_le F
  have hdupLen := (dedup_length_le (SubexpNormalizationPrefixProgram.preprocess F)).trans hpre
  have hm' : m ≤ 1200 * ((formulaCode F).length + 1) ^ 2 :=
    hm.trans (Nat.mul_le_mul_left 1200
      (Nat.pow_le_pow_left (Nat.add_le_add_right hpre 1) 2))
  have hq' : q ≤ 1000 * ((formulaCode F).length + 1) ^ 2 :=
    hq.trans (Nat.mul_le_mul_left 1000
      (Nat.pow_le_pow_left (Nat.add_le_add_right hdupLen 1) 2))
  refine ⟨n + (m + q), by omega, e, hprefix.seq (hdup.seq hfilter), he, ?_⟩
  simpa only [removeSupersets_dedup, SubexpNormalizationPrefixProgram.preprocess,
    ExecCNF.normalize] using heout

theorem program_runsIn (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode F) (hready : Ready d) :
    ∃ e : Data, Ready e ∧
      e.stacks 13 = formulaCode (ExecCNF.normalize SubexpFrontend.negateCode F) ∧
      RunsIn program (3300 * ((formulaCode F).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  obtain ⟨n, hn, e, he, hready', hout⟩ := command_eval F d hsource hready
  refine ⟨e, hready', hout, n + 1, ?_, compiled_halt_trace he 13 13⟩
  have hpos : 0 < ((formulaCode F).length + 1) ^ 2 := pow_pos (by omega) _
  omega

theorem inputData_ready (bits : List Bool) : Ready (inputData bits) := by
  intro i hi
  simp [inputData, hi]

/-- Exact ordered refinement to the typed worklist's input, including its
redundant final literal-cleanup pass. No finite-set-only equality is used. -/
theorem typed_program_runsIn {n : ℕ} (F : List (List (SAT.Literal (Fin n)))) (d : Data)
    (hsource : d.stacks 13 = formulaCode (F.map (List.map Encoding.literalCode)))
    (hready : Ready d) :
    ∃ e : Data, Ready e ∧
      e.stacks 13 = formulaCode
        ((ExecSparsifyWorklist.normalizedInput F).map (List.map Encoding.literalCode)) ∧
      RunsIn program (3300 * ((formulaCode (F.map (List.map Encoding.literalCode))).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  obtain ⟨e, he, hout, hrun⟩ := program_runsIn (F.map (List.map Encoding.literalCode)) d hsource hready
  rw [← ExecCNFCodeTransport.normalizedInput_literalCode F] at hout
  exact ⟨e, he, hout, hrun⟩

end SubexponentialSAT.SubexpNormalizationProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCoreChildProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded construction of the core child

The caller supplies a forward encoded core clause on stack 9, an encoded
selected family on stack 12, and the parent formula on stack 13. All other
stacks are empty. The program builds the core record, removes every clause
equivalent to a selected clause, restores record order, and calls the concrete
absorber. The result is on stack 13; every other stack is empty.

The finite program does not depend on any of its three input values. The
equivalence tests, framing, reversal, and absorption are actual bit programs.
-/

namespace SubexponentialSAT.ExecCoreChildProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram


/-- Set semantics of the exact list output, valid even with reordered or
repeated literals and repeated clauses in any of the supplied lists. -/
theorem result_set {α : Type*} [DecidableEq α]
    (F selected : List (List α)) (H : List α) :
    ExecCNF.formulaSet (result F selected H) =
      (insert (ExecCNF.clauseSet H) (ExecCNF.formulaSet F \ ExecCNF.formulaSet selected)).filter
        (fun C => ¬ ∃ D ∈ insert (ExecCNF.clauseSet H)
          (ExecCNF.formulaSet F \ ExecCNF.formulaSet selected), D ⊂ C) := by
  simp only [result, ExecCNF.formulaSet_absorb, ExecCNF.formulaSet_cons,
    ExecCNF.formulaSet_eraseClauses]

end SubexponentialSAT.ExecCoreChildProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecBranchControllerSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual copying, child calls, and framed output for the two-child controller.
Ports 0--6 hold pending work, leaves, both outputs, parent, core, and selection.
Ports 7--22 are a reusable 16-stack child workspace. -/

namespace SubexponentialSAT.ExecBranchControllerSupport

open BitProgram StructuredCalls


@[simp] theorem reset_reset (regs : Regs) : reset (reset regs) = reset regs :=
  StackRoutines.readRegs_reset _ _ _ _

end SubexponentialSAT.ExecBranchControllerSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalChildProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual construction of the petal child. The core, selected family, and
parent occupy the same three ports as the core-child program. -/
namespace SubexponentialSAT.ExecPetalChildProgram
open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram

theorem petals_set {α : Type*} [DecidableEq α] (selected : List (List α)) (H : List α) :
    ExecCNF.formulaSet (petals selected H) =
      (ExecCNF.formulaSet selected).image (fun C => C \ ExecCNF.clauseSet H) :=
  ExecCNFCodeTransport.petal_family_set selected H

theorem result_set {α : Type*} [DecidableEq α]
    (F selected : List (List α)) (H : List α) :
    let P := (ExecCNF.formulaSet selected).image (fun C => C \ ExecCNF.clauseSet H)
    let G := P ∪ (ExecCNF.formulaSet F \ ExecCNF.formulaSet selected)
    ExecCNF.formulaSet (result F selected H) = G.filter (fun C => ¬ ∃ D ∈ G, D ⊂ C) := by
  simp only [result, ExecCNF.formulaSet_absorb, ExecCNF.formulaSet_append,
    ExecCNF.formulaSet_eraseClauses, petals_set]

end SubexponentialSAT.ExecPetalChildProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointSparsifyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! List-level outputs for the concrete disjoint splitter.
The declared variable universe is retained by the surrounding controller.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram

open OAI.Algorithms.SubexponentialSAT.SAT

theorem negatedUnits_set {V : Type*} [DecidableEq V] (H : List (Literal V)) :
    ExecCNF.formulaSet (negatedUnits Literal.negate H) =
      DisjointBranch.negatedCoreUnits (ExecCNF.clauseSet H) := by
  ext C
  simp [negatedUnits, ExecCNF.formulaSet, ExecCNF.clauseSet,
    DisjointBranch.negatedCoreUnits, Finset.mem_image]

theorem resultA_set {V : Type*} [DecidableEq V]
    (F S : List (List (Literal V))) (H : List (Literal V)) (c : ℕ)
    (hS : ExecCNF.formulaSet S =
      DisjointBranch.selected (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H)) :
    ExecCNF.formulaSet (ExecCoreChildProgram.result F S H) =
      DisjointBranch.childA (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) := by
  simpa only [hS, DisjointBranch.childA, SAT.absorb] using
    ExecCoreChildProgram.result_set F S H

theorem units_disjoint_selected {V : Type*} [DecidableEq V]
    (F : CNF V) (c : ℕ) (H : Clause V) (hc : 2 ≤ c) :
    Disjoint (DisjointBranch.negatedCoreUnits H) (DisjointBranch.selected F c H) := by
  apply Finset.disjoint_left.mpr
  intro U hU hsel
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hU
  have hcard := (DisjointBranch.mem_selected.mp hsel).2.1
  rw [Finset.card_singleton] at hcard
  omega

theorem resultB_set {V : Type*} [DecidableEq V]
    (F S : List (List (Literal V))) (H : List (Literal V)) (c : ℕ) (hc : 2 ≤ c)
    (hS : ExecCNF.formulaSet S =
      DisjointBranch.selected (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H)) :
    ExecCNF.formulaSet (resultB Literal.negate F S H) =
      DisjointBranch.childB (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) := by
  have hdisj := units_disjoint_selected (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) hc
  have hdiff :
      (DisjointBranch.negatedCoreUnits (ExecCNF.clauseSet H) ∪ ExecCNF.formulaSet F) \
        DisjointBranch.selected (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) =
      DisjointBranch.negatedCoreUnits (ExecCNF.clauseSet H) ∪
        (ExecCNF.formulaSet F \
          DisjointBranch.selected (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H)) := by
    rw [Finset.union_sdiff_distrib, hdisj.sdiff_eq_left]
  unfold resultB
  rw [ExecPetalChildProgram.result_set]
  change SAT.absorb (_ ∪ (_ \ _)) = _
  rw [ExecCNF.formulaSet_append, negatedUnits_set, hS, hdiff]
  unfold DisjointBranch.childB DisjointBranch.petals SunflowerBranch.petalFamily
  apply congrArg SAT.absorb
  ac_rfl

theorem resultA_clause_nodup {α : Type*} [DecidableEq α]
    (F S : List (List α)) (H : List α) :
    ((ExecCoreChildProgram.result F S H).map ExecCNF.clauseSet).Nodup :=
  ExecCNF.absorb_map_nodup _

theorem resultB_clause_nodup {α : Type*} [DecidableEq α]
    (negate : α → α) (F S : List (List α)) (H : List α) :
    ((resultB negate F S H).map ExecCNF.clauseSet).Nodup :=
  ExecCNF.absorb_map_nodup _

theorem resultA_literal_nodup {α : Type*} [DecidableEq α]
    (F S : List (List α)) (H : List α)
    (hF : ∀ C ∈ F, C.Nodup) (hH : H.Nodup) :
    ∀ C ∈ ExecCoreChildProgram.result F S H, C.Nodup := by
  intro C hC
  have h := ExecCNF.absorb_subset _ hC
  rcases List.mem_cons.mp h with rfl | h
  · exact hH
  · exact hF C (List.mem_filter.mp h).1

theorem resultB_literal_nodup {α : Type*} [DecidableEq α]
    (negate : α → α) (F S : List (List α)) (H : List α)
    (hF : ∀ C ∈ F, C.Nodup) (hS : ∀ C ∈ S, C.Nodup) :
    ∀ C ∈ resultB negate F S H, C.Nodup := by
  intro C hC
  have h := ExecCNF.absorb_subset _ hC
  rcases List.mem_append.mp h with h | h
  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h
    exact (hS D hD).filter _
  · have hmem := (List.mem_filter.mp h).1
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hmem
      exact List.nodup_singleton _
    · exact hF C hmem

open BitProgram StructuredCalls

open ExecBranchControllerSupport

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_CountDFS
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Typed refinement of the concrete streaming frontier.

Depths and derivation trees below are proof indices. The physical pending tape
contains only formula bodies, and every formula keeps the same declared `Fin n`.
The selector and leaf execution contracts must still be supplied by their actual
finite programs; this module does not postulate a final counting service.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement

open SAT SparsePriorityProgram BitProgram StructuredCalls

variable {n : ℕ}

theorem childA_set (F : RawCNF n) (c : ℕ) (H : List (Literal (Fin n)))
    (hnodup : ∀ C ∈ F, C.Nodup) :
    ExecCNF.formulaSet (childA F c H) =
      DisjointBranch.childA (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) :=
  DisjointBranchProgram.resultA_set F (selectedRaw F c H) H c
    (selectedRaw_set F c H hnodup)

theorem childB_set (F : RawCNF n) (c : ℕ) (H : List (Literal (Fin n)))
    (hc : 2 ≤ c) (hnodup : ∀ C ∈ F, C.Nodup) :
    ExecCNF.formulaSet (childB F c H) =
      DisjointBranch.childB (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H) :=
  DisjointBranchProgram.resultB_set F (selectedRaw F c H) H c hc
    (selectedRaw_set F c H hnodup)

theorem Transition.model {k M : ℕ} {s t : Frontier n} (h : Transition k M s t) :
    SparseCountProgram.Transition s.model t.model := by
  cases h with
  | leaf node rest total _ => exact .leaf node.model (rest.map Node.model) total
  | branch node rest total c H hv hp =>
      have hc : 2 ≤ c := by have := hp.core_nonempty; have := hp.core_proper; omega
      have ha := childA_set node.formula c H hv.literal_nodup
      have hb := childB_set node.formula c H hc hv.literal_nodup
      simpa only [Frontier.model, Node.model, List.map_cons, ha, hb] using
        SparseCountProgram.Transition.branch node.model (rest.map Node.model) total c
          (ExecCNF.clauseSet H)

theorem Transitions.model {k M visits : ℕ} {s t : Frontier n}
    (h : Transitions k M visits s t) :
    SparseCountProgram.Transitions visits s.model t.model := by
  induction h with
  | refl => exact .refl _
  | cons first _ ih => exact .cons first.model ih

theorem Transitions.finished_count {k M visits total : ℕ} {F : RawCNF n}
    (h : Transitions k M visits ⟨[⟨F, 0⟩], 0⟩ ⟨[], total⟩) :
    total = rawCount F := by
  have hm := h.model.mass_eq
  simpa [Frontier.model, Node.model, SparseCountProgram.mass, rawCount] using hm


theorem Valid.normalize (F : RawCNF n) {k : ℕ} (hw : ∀ C ∈ F, C.length ≤ k) :
    Valid k (ExecCNF.normalize Literal.negate F) := by
  refine ⟨ExecCNF.normalize_literal_nodup _ _, ExecCNF.normalize_map_nodup _ _,
    normalize_width_le F hw, ?_, ?_⟩
  · rw [ExecCNF.normalize_set]
    exact SunflowerBranch.antichain_normalize _
  · rw [ExecCNF.normalize_set]
    exact fun _ hC => SAT.normalize_not_tautology hC

theorem width_of_formulaSet (F : RawCNF n) {k : ℕ}
    (hnodup : ∀ C ∈ F, C.Nodup) (hw : WidthAtMost k (ExecCNF.formulaSet F)) :
    ∀ C ∈ F, C.length ≤ k := by
  intro C hC
  have h := hw (ExecCNF.clauseSet C) (ExecCNF.mem_formulaSet.mpr ⟨C, hC, rfl⟩)
  simpa only [ExecCNF.clauseSet, List.toFinset_card_of_nodup (hnodup C hC)] using h

theorem Valid.children {k M c : ℕ} {F : RawCNF n} {H : List (Literal (Fin n))}
    (hv : Valid k F) (hp : RawPriority k F M c H) (hM : 0 < M) :
    Valid k (childA F c H) ∧ Valid k (childB F c H) := by
  have hpriority := hp.toPriority hM hv.width hv.literal_nodup hv.clause_nodup
  obtain ⟨C, hCF, _, hsub⟩ := rawCandidate_spec k F c H hp.candidate
  have hH := hsub.nodup (hv.literal_nodup C hCF)
  have hc : 2 ≤ c := by have := hp.core_nonempty; have := hp.core_proper; omega
  have ha := childA_set F c H hv.literal_nodup
  have hb := childB_set F c H hc hv.literal_nodup
  have hna := DisjointBranchProgram.resultA_literal_nodup F (selectedRaw F c H) H
    hv.literal_nodup hH
  have hnb := DisjointBranchProgram.resultB_literal_nodup Literal.negate F (selectedRaw F c H) H
    hv.literal_nodup (fun D hD => hv.literal_nodup D (selectedRaw_subset F c H hD))
  have pathA : SparseCharging.SelectedPath M (ExecCNF.formulaSet F) [false]
      (DisjointBranch.childA (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H)) :=
    .step false hpriority (.nil _)
  have pathB : SparseCharging.SelectedPath M (ExecCNF.formulaSet F) [true]
      (DisjointBranch.childB (ExecCNF.formulaSet F) c (ExecCNF.clauseSet H)) :=
    .step true hpriority (.nil _)
  have ia := SparseCountProgram.selectedPath_invariants pathA hv.antichain hv.not_tautological
    (formulaSet_width_le F hv.width)
  have ib := SparseCountProgram.selectedPath_invariants pathB hv.antichain hv.not_tautological
    (formulaSet_width_le F hv.width)
  rw [← ha] at ia
  rw [← hb] at ib
  exact ⟨⟨hna, DisjointBranchProgram.resultA_clause_nodup _ _ _,
      width_of_formulaSet _ hna ia.2.2, ia.1, ia.2.1⟩,
    ⟨hnb, DisjointBranchProgram.resultB_clause_nodup _ _ _ _,
      width_of_formulaSet _ hnb ib.2.2, ib.1, ib.2.1⟩⟩

theorem Derivation.toPriority {k M : ℕ} {F : RawCNF n} {tree : BranchTree.Tree}
    (h : Derivation k M F tree) (hM : 0 < M) :
    SparseCountProgram.PriorityDerivation M (ExecCNF.formulaSet F) tree := by
  induction h with
  | leaf hnone => exact .leaf hnone
  | @branch F c H A B hv hp _ _ ihA ihB =>
      have hc : 2 ≤ c := by have := hp.core_nonempty; have := hp.core_proper; omega
      rw [childA_set F c H hv.literal_nodup] at ihA
      rw [childB_set F c H hc hv.literal_nodup] at ihB
      exact .branch (hp.toPriority hM hv.width hv.literal_nodup hv.clause_nodup) ihA ihB


theorem Transition.pending_valid {k M : ℕ} {s t : Frontier n}
    (h : Transition k M s t) (hM : 0 < M)
    (hvalid : ∀ node ∈ s.pending, Valid k node.formula) :
    ∀ node ∈ t.pending, Valid k node.formula := by
  cases h with
  | leaf node rest total _ => exact fun e he => hvalid e (List.mem_cons_of_mem _ he)
  | branch node rest total c H hv hp =>
      have hc := hv.children hp hM
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hc.1
      rcases List.mem_cons.mp he with rfl | he
      · exact hc.2
      · exact hvalid e (List.mem_cons_of_mem _ he)

theorem Derivation.nodeCount_bound {F : RawCNF n} {tree : BranchTree.Tree}
    (k : ℕ) (σ : ℚ) (hk : 2 ≤ k) (hσ : 0 < σ)
    (h : Derivation k (SparseBudget.chooseForSigma k σ hσ) F tree) (hv : Valid k F) :
    (tree.nodeCount : ℝ) ≤
      ((SparseCharging.depthConstant k (SparseBudget.chooseForSigma k σ hσ) * n + 1 : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ ((σ : ℝ) * n) := by
  have hM : 2 ≤ SparseBudget.chooseForSigma k σ hσ :=
    (SparseBudget.chooseM_spec k σ.num.natAbs σ.den
      (SparseBudget.rational_data σ hσ).1).1
  exact (h.toPriority (by omega)).nodeCount_bound k σ hk hσ
    hv.antichain hv.not_tautological (formulaSet_width_le F hv.width)


open SparseDFSProgram

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_DFSCompletedTree
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A completed concrete transition history determines a proof-only branch
forest backwards. This transfers the sharp tree-node bound to the actual
number of visits, without storing a tree or list of visits on the machine.
-/
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSCompletedTree

open SparseDFSRefinement
variable {n : ℕ}

theorem transition_backward {k M : ℕ} {s t : Frontier n} {trees : List BranchTree.Tree}
    (h : Transition k M s t) (hf : Forest k M t.pending trees) :
    ∃ earlier, Forest k M s.pending earlier ∧ nodes earlier = nodes trees + 1 := by
  cases h with
  | leaf node rest total hnone =>
    refine ⟨.leaf :: trees, .cons (.leaf hnone) hf, ?_⟩
    simp [nodes, BranchTree.Tree.nodeCount, Nat.add_comm]
  | branch node rest total c H hv hp =>
    cases hf with
    | cons left tail =>
      cases tail with
      | cons right tail =>
        refine ⟨_ :: _, .cons (.branch hv hp left right) tail, ?_⟩
        simp only [nodes, List.map_cons, List.sum_cons, BranchTree.Tree.nodeCount]
        omega

theorem transitions_backward {k M visits : ℕ} {s t : Frontier n}
    (h : Transitions k M visits s t) {trees : List BranchTree.Tree}
    (hf : Forest k M t.pending trees) :
    ∃ earlier, Forest k M s.pending earlier ∧ nodes earlier = visits + nodes trees := by
  induction h generalizing trees with
  | refl => exact ⟨trees, hf, by omega⟩
  | cons first _ ih =>
    obtain ⟨middle, hm, hsum⟩ := ih hf
    obtain ⟨earlier, he, hnodes⟩ := transition_backward first hm
    exact ⟨earlier, he, by omega⟩

/-- Exact visit count, independent of the physical selector's tie breaking. -/
theorem completed_tree {k M visits total : ℕ} {F : RawCNF n}
    (h : Transitions k M visits ⟨[⟨F, 0⟩], 0⟩ ⟨[], total⟩) :
    ∃ tree, Derivation k M F tree ∧ tree.nodeCount = visits := by
  obtain ⟨trees, ht, hnodes⟩ := transitions_backward h Forest.nil
  cases ht with
  | cons root tail =>
    cases tail
    exact ⟨_, root, by simpa [nodes] using hnodes⟩

theorem completed_visits_bound {F : RawCNF n} {visits total : ℕ}
    (k : ℕ) (σ : ℚ) (hk : 2 ≤ k) (hσ : 0 < σ) (hv : Valid k F)
    (h : Transitions k (SparseBudget.chooseForSigma k σ hσ) visits
      ⟨[⟨F, 0⟩], 0⟩ ⟨[], total⟩) :
    (visits : ℝ) ≤
      ((SparseCharging.depthConstant k (SparseBudget.chooseForSigma k σ hσ) * n + 1 : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ ((σ : ℝ) * n) := by
  obtain ⟨tree, ht, hcount⟩ := completed_tree h
  rw [← hcount]
  exact ht.nodeCount_bound k σ hk hσ hv

/-- The parameter program produces the threshold for the reciprocal budget.
This form matches its natural-number output without rational representation
assumptions at the native interface. -/
theorem completed_visits_reciprocal {F : RawCNF n} {visits total : ℕ}
    (k s : ℕ) (hk : 2 ≤ k) (hs : 0 < s) (hv : Valid k F)
    (h : Transitions k (SparseBudget.chooseM k 1 s (by decide)) visits
      ⟨[⟨F, 0⟩], 0⟩ ⟨[], total⟩) :
    (visits : ℝ) ≤
      ((SparseCharging.depthConstant k (SparseBudget.chooseM k 1 s (by decide)) * n + 1 : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ ((n : ℝ) / s) := by
  have hσ : (0 : ℚ) < 1 / s := div_pos (by norm_num) (by exact_mod_cast hs)
  have hthreshold := SparseBudget.chooseForSigma_reciprocal k s hs hσ
  have bound := completed_visits_bound k (1 / s) hk hσ hv (hthreshold.symm ▸ h)
  simpa only [hthreshold, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    one_div_mul_eq_div] using bound

theorem transition_potential_lt {k M : ℕ} {s t : Frontier n}
    (h : Transition k M s t) (hM : 2 ≤ M) : potential t < potential s := by
  cases h with
  | leaf node rest total hnone =>
    have hp : 0 < 3 ^ SunflowerBranch.literalMass (ExecCNF.formulaSet node.formula) :=
      Nat.pow_pos (by decide)
    simp only [potential, SparseCountProgram.potential, Frontier.model, Node.model,
      List.map_cons, List.sum_cons]
    omega
  | branch node rest total c H hv hp =>
    have priority := hp.toPriority (by omega) hv.width hv.literal_nodup hv.clause_nodup
    have hc : 2 ≤ c := by have := hp.core_nonempty; have := hp.core_proper; omega
    obtain ⟨ha, hb⟩ := SparseCountProgram.priority_literalMass_lt hM priority
    rw [← childA_set node.formula c H hv.literal_nodup] at ha
    rw [← childB_set node.formula c H hc hv.literal_nodup] at hb
    have powers : 3 ^ SunflowerBranch.literalMass (ExecCNF.formulaSet (childA node.formula c H)) +
        3 ^ SunflowerBranch.literalMass (ExecCNF.formulaSet (childB node.formula c H)) <
        3 ^ SunflowerBranch.literalMass (ExecCNF.formulaSet node.formula) := by
      generalize SunflowerBranch.literalMass (ExecCNF.formulaSet node.formula) = m at *
      cases m with
      | zero => omega
      | succ m =>
        have hpa := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_lt_succ ha)
        have hpb := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_lt_succ hb)
        have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide)
        rw [Nat.pow_succ]
        omega
    simp only [potential, SparseCountProgram.potential, Frontier.model, Node.model,
      List.map_cons, List.sum_cons]
    omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSCompletedTree
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Sparsification
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Variable-count sparsification estimates for Middle, Theorem 3.2

Use the repository's disjoint counting traversal with arbitrary reciprocal
budget s. A sparse leaf operation still needs its characteristic-zero Port
implementation and a bit-time analysis.
-/

namespace OAI.Computability.MultitapeWeakETH

open OAI.Algorithms.SubexponentialSAT
open SqrtLogSpace SqrtLogSpace.DisjointReuse SparseDFSRefinement

/-- For width three the threshold chosen for budget 1/s gives O(s⁴)
occurrences per variable and at most poly(v,s) 2^(v/s) visits. -/
theorem disjoint_sparsification_bounds :
    ∃ K : ℕ, ∀ (s : ℕ) (hs : 0 < s),
      let M := SparseBudget.chooseM 3 1 s (by decide)
      (∀ {v} (F : SAT.CNF (Fin v)), SAT.WidthAtMost 3 F →
        SparsePriority.select F M = none → ∀ x, SAT.occurrences x F ≤ 4*K^2*s^4) ∧
      (∀ {v visits total : ℕ} {F : RawCNF v}, Valid 3 F →
        Transitions 3 M visits ⟨[⟨F,0⟩],0⟩ ⟨[],total⟩ →
        (visits:ℝ) ≤ ((24*K*s^2*v + 1 : ℕ) : ℝ)^2 * (2:ℝ)^((v:ℝ)/s)) := by
  obtain ⟨K,T,control⟩ := SparseBudget.choose_encoding_bounds 3
  refine ⟨K,fun s hs => ?_⟩
  let M := SparseBudget.chooseM 3 1 s (by decide)
  have small : M ≤ K*s^2 := (control 1 s (by decide) hs).1
  have two : 2 ≤ M := (SparseBudget.chooseM_spec 3 1 s (by decide)).1
  constructor
  · intro v F width terminal x
    have occ := SparseBudget.leaf_occurrences_le_power F 3 M (by decide) two width terminal x
    calc
      SAT.occurrences x F ≤ 4*M^2 := occ
      _ ≤ 4*(K*s^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2)
      _ = _ := by ring
  · intro v visits total F valid history
    have depth : SparseCharging.depthConstant 3 M ≤ 24*M := by
      simpa using SparseBudget.depthConstant_le 3 M two
    have d : SparseCharging.depthConstant 3 M ≤ 24*K*s^2 :=
      depth.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left 24 small)
    apply (DFSCompletedTree.completed_visits_reciprocal 3 s (by decide) hs valid history).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right v d) 1)) 2) (by positivity)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A dyadic, integer-computable choice of the sparsification budget -/

namespace OAI.Computability.MultitapeWeakETH

theorem sparseBudget_bounds {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    let s := sparseBudget q n
    (s:ℝ) ≤ (n:ℝ)^((q:ℝ)⁻¹) ∧ (n:ℝ)^((q:ℝ)⁻¹) ≤ 2*s := by
  let m := Nat.log 2 n
  let s := sparseBudget q n
  have small : s^q ≤ n := by
    dsimp [s,sparseBudget]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans (Nat.pow_log_le_self _ hn.ne')
  have large : n ≤ (2*s)^q := by
    dsimp [s,sparseBudget]
    rw [← pow_succ',← pow_mul]
    apply (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans
    apply Nat.pow_le_pow_right (by decide)
    change m+1 ≤ (m/q+1)*q
    have h := Nat.mod_lt m hq
    have e := Nat.mod_add_div m q
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (m/q)]
    omega
  constructor
  · apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast small
  · apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast large

/-- The same fixed exponent saving absorbs both the number of visits and
the volume-dependent leaf search after width-three sparsification. -/
theorem sparse_clock {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ q : ℕ, 1 < q ∧ ∀ C : ℝ, 0 ≤ C → ∀ n : ℕ, 0 < n →
      let s := sparseBudget q n
      let η := (q:ℝ)⁻¹
      (n:ℝ)/s + (C*n*(s:ℝ)^4)^(1-δ) ≤ (2+C^(1-δ))*(n:ℝ)^(1-η) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (8/δ)
  have large : 8 < (q:ℝ)*δ := (div_lt_iff₀ hδ).mp hq
  have qpos : (0:ℝ) < q := lt_trans (by positivity) hq
  have qtwo : (1:ℝ) < q := by nlinarith
  let η := (q:ℝ)⁻¹
  have pos : 0 < η := inv_pos.mpr qpos
  have saving : η ≤ δ/8 := by
    dsimp only [η]; rw [inv_eq_one_div,div_le_iff₀ qpos]; nlinarith
  have budget : (1+η*4)*(1-δ) ≤ 1-η := by nlinarith [mul_nonneg pos.le hδ.le]
  refine ⟨q,by exact_mod_cast qtwo,?_⟩
  intro C hC n hn s _
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have positive : (0:ℝ) < n := by positivity
  have sp : (0:ℝ) < s := by dsimp [s,sparseBudget] <;> positivity
  obtain ⟨lo,hi⟩ := sparseBudget_bounds (by exact_mod_cast qpos) hn
  have tree : (n:ℝ)/s ≤ 2*(n:ℝ)^(1-η) := by
    apply (div_le_iff₀ sp).mpr
    calc
      (n:ℝ) = (n:ℝ)^(1-η)*(n:ℝ)^η := by rw [← Real.rpow_add positive, sub_add_cancel,Real.rpow_one]
      _ ≤ (n:ℝ)^(1-η)*(2*s) := by gcongr
      _ = _ := by ring
  have leaf : (C*n*(s:ℝ)^4)^(1-δ) ≤ C^(1-δ)*(n:ℝ)^(1-η) := by
    calc
      _ ≤ (C*n*((n:ℝ)^η)^4)^(1-δ) := by gcongr
      _ = C^(1-δ)*(n:ℝ)^((1+η*4)*(1-δ)) := by
        rw [mul_assoc,Real.mul_rpow hC (by positivity),← Real.rpow_mul_natCast positive.le,
          ← Real.rpow_one_add' positive.le (by positivity),← Real.rpow_mul positive.le]
        norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ 2*(n:ℝ)^(1-η)+C^(1-δ)*(n:ℝ)^(1-η) := add_le_add tree leaf
    _ = _ := by ring

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Depth-first tape traversal of the placed child packets in a local witness -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

private theorem data_poly {A : Type} [Codec A] [Inhabited A] : Poly (data? (A:=A)) :=
  (NearSquareRoot.PhaseTable.easyOption default id Easy.identity).poly

private theorem present_poly {A : Type} [Codec A] : Poly (present (A:=A)) :=
  (NearSquareRoot.PhaseTable.easyOption false _ (Easy.const true)).poly

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ModularArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Binary long division with finite-bit operations

The executable functions below inspect Bool/list constructors only: they do not
call Nat division, multiplication, comparison, or subtraction on encoded values.
Natural arithmetic appears solely in specifications and event-count proofs.
The event count is not asserted to be a primitive Turing-machine runtime.
-/

namespace SubexponentialSAT.ModularArithmetic

open SubexponentialSAT.BinaryArithmetic

theorem bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by
  cases b <;> decide

theorem toNat_lt_pow_length (xs : List Bool) : BinaryArithmetic.toNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have hb := bitVal_le_one b
    simp only [toNat_cons, List.length_cons, pow_succ]
    omega

/-! A measured finite-control subtraction transducer. -/

/-! Instrumentation with events carrying only finitely many Boolean values.
The logs record every padding/subtraction cell and each shift/selection.
They are not a primitive-machine simulation certificate. -/

/-! Modular addition and multiplication combine the concrete binary
arithmetic runs with the concrete long-division run. -/

/-! An explicit finite ring expression for geometric correction. Its
operation-node count is a ring-operation bound, separately from bit costs. -/

end SubexponentialSAT.ModularArithmetic

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Source-preserving arithmetic calls on fixed Boolean-stack ports

Operands are copied into distinct work ports before the actual finite adder or
multiplier runs. The source ports may coincide. The only final stack change is
the output word; every work port is restored to its incoming empty state.
-/

namespace SubexponentialSAT.ArithmeticCalls

open BitProgram StructuredCalls

theorem copyAt_eval {S : ℕ} (source target scratch : Fin S) (d : Data S)
    (hst : source ≠ target) (hss : source ≠ scratch) (hts : scratch ≠ target)
    (ht : d.stacks target = []) (hs : d.stacks scratch = []) :
    Eval (copyAt source target scratch) (7 * (d.stacks source).length + 5)
      d (afterCopy source target d) := by
  have h := ListRegisterProgram.copy_run source target scratch (0 : Fin 8) 1
    hst hss hts (by decide) d.regs d.stacks hs
  apply Eval.call
  simpa [afterCopy, ListRegisterProgram.Run, StructuredProgram.State.withPC,
    StackRoutines.copyStacks, ht] using h

end SubexponentialSAT.ArithmeticCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CounterPredProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Saturating predecessor by fixed Boolean-stack code

A preserving zero scan guards the verified borrow routine.  Zero words, including
arbitrarily padded zero representations, are retained; positive words are
decremented without increasing their length. The callback-free code is total.
-/

namespace SubexponentialSAT.CounterPredProgram

open BitProgram StructuredProgram CounterPrograms CounterForPrograms

variable {R S : ℕ}

@[simp] theorem zeroResult_counter (p : Ports R S) (d : Data R S) :
    (zeroResult p d).stacks p.counter = d.stacks p.counter := by simp [zeroResult]

@[simp] theorem zeroResult_scratch (p : Ports R S) (d : Data R S) :
    (zeroResult p d).stacks p.scratch = [] := by simp [zeroResult]

@[simp] theorem zeroResult_flag (p : Ports R S) (d : Data R S) :
    (zeroResult p d).regs (p.register 2) = isZero (d.stacks p.counter) := by
  simp [zeroResult]

end SubexponentialSAT.CounterPredProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_ParameterBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed Boolean-stack arithmetic in a 19-word data bank and 13 scratch stacks. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram

open BitProgram StructuredCalls BinaryArithmetic

theorem state_work (r : Regs) (w : Words) (i : Fin 32) (hi : 19 ≤ i.val) :
    (state r w).stacks i = [] := by simp [state, show ¬ i.val < 19 by omega]

theorem state_update (r rf : Regs) (w : Words) (i : Fin 19) (word : List Bool) :
    (⟨rf, Function.update (state r w).stacks (port i) word⟩ : Data) =
      state rf (Function.update w i word) := by
  apply CounterForPrograms.data_ext <;> try rfl
  funext j
  by_cases hj : j.val < 19
  · simp [state, Function.update_apply, port, hj, Fin.ext_iff]
  · have hji : j ≠ port i := by
      intro he
      have he' : j.val = i.val := congrArg (fun x : Fin 32 => x.val) he
      have hi := i.isLt
      omega
    simp [state, Function.update_apply, hj, hji]

theorem work_lower_bound (m : ℕ) (hm : m ≤ 13) (i : Fin m) :
    19 ≤ (work m hm i).val := by
  rw [work_val]
  omega

theorem load_eval (r : Regs) (w : Words) (o : Fin 19)
    (word : List Bool) (ho : w o = []) :
    ∃ rf, Eval (loadCmd o word) (2 * word.length) (state r w)
      (state rf (Function.update w o word)) := by
  obtain ⟨rf, he⟩ := ArithmeticExpressionSupport.pushWord_eval (port o) word (state r w)
  refine ⟨rf, ?_⟩
  simpa only [loadCmd, state_port, ho, List.append_nil, state_update] using he




theorem copy_eval (r : Regs) (w : Words) (a o : Fin 19) (hoa : o ≠ a) (ho : w o = []) :
    ∃ rf, Eval (copyCmd a o) (7*(w a).length+5) (state r w)
        (state rf (Function.update w o (w a))) := by
  have hh := ArithmeticCalls.copyAt_eval (port a) (port o) (work 1 (by decide) 0) (state r w)
    (by intro h; exact hoa ((Fin.castAdd_injective 19 13) h.symm))
    (work_ne_port 1 (by decide) 0 a).symm
    (work_ne_port 1 (by decide) 0 o)
    (by simpa using ho)
    (state_work r w (work 1 (by decide) 0) (work_lower_bound 1 (by decide) 0))
  refine ⟨readRegs r 0 1 none, ?_⟩
  simpa only [copyCmd, ArithmeticCalls.afterCopy, state_regs, state_port, state_update] using hh


theorem compareStacks_injective {a b : Fin 19} (hab : a ≠ b) :
    Function.Injective (compareStacks a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [compareStacks, port, Fin.ext_iff]

theorem compare_eval (r : Regs) (w : Words) (a b : Fin 19) (hab : a ≠ b) :
    ∃ rf, Eval (compareCmd a b) (10 * max (w a).length (w b).length + 6)
        (state r w) (state rf (Function.update (Function.update w a []) b [])) ∧
      (rf 0 = true ↔ toNat (w a) < toNat (w b)) := by
  obtain ⟨out, he, hv, _, hf, hz⟩ := OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram.compare_call id
    (compareStacks a b) Function.injective_id (compareStacks_injective hab) (state r w)
  have hout : out = state out.regs (Function.update (Function.update w a []) b []) := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i
      by_cases ha : i = port a
      · subst i
        simpa [compareStacks, state, port, hab, Ne.symm hab] using hz 0
      · by_cases hb : i = port b
        · subst i
          simpa [compareStacks, state, port] using hz 1
        · have hi : ¬ ∃ j, compareStacks a b j = i := by
            rintro ⟨j, hj⟩
            fin_cases j <;> simp_all [compareStacks]
          rw [hf i hi]
          simp only [state]
          split_ifs with h
          · have hia : (⟨i.val, h⟩ : Fin 19) ≠ a := by
              intro e
              apply ha
              exact Fin.ext (congrArg (fun x : Fin 19 => x.val) e)
            have hib : (⟨i.val, h⟩ : Fin 19) ≠ b := by
              intro e
              apply hb
              exact Fin.ext (congrArg (fun x : Fin 19 => x.val) e)
            simp [hia, hib]
          · rfl
  rw [hout] at he
  refine ⟨out.regs, ?_, ?_⟩
  · simpa [compareCmd, compareStacks] using he
  · simpa [compareStacks] using hv


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudgetProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Concrete finite-control construction of the Appendix A dyadic search.
The input budget is `1 / s`; the search uses only exact binary arithmetic.
This file separates command construction from theorems about its execution.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram

open BitProgram StructuredCalls BinaryArithmetic
open ParametersProgram
open scoped BigOperators

theorem test_eval (k : ℕ) (hk : 2 ≤ k) (r : Regs) (s M : List Bool)
    (hM : 0 < toNat M) :
    ∃ t rf, Eval (test k) t (state r (prepared k s M))
        (state rf (prepared k s M)) ∧
      (rf 0 = true ↔ toNat M < SparseCharging.rightConstant k ∨
        toNat M < SparseCharging.rightConstant k *
          Nat.clog 2 (4 * SparseCharging.depthConstant k (toNat M) * toNat M) * toNat s) ∧
      t ≤ 12000 * (k + 1) * candidateWidth k s M ^ 2 := by
  let w := prepared k s M
  obtain ⟨r₁, he₁⟩ := copy_eval r w 1 8 (by decide) (by simp [w, prepared])
  let w₁ := Function.update w 8 (w 1)
  obtain ⟨r₂, he₂⟩ := copy_eval r₁ w₁ 7 9 (by decide) (by simp [w₁, w, prepared])
  let w₂ := Function.update w₁ 9 (w₁ 7)
  obtain ⟨r₃, he₃, hf₃⟩ := compare_eval r₂ w₂ 8 9 (by decide)
  have hframe : Function.update (Function.update w₂ 8 []) 9 [] = w := by
    funext i
    fin_cases i <;> simp [w₂, w₁, w, prepared]
  rw [hframe] at he₃
  have hflag : r₃ 0 = true ↔ toNat M < SparseCharging.rightConstant k := by
    simpa [w₂, w₁, w, prepared, ArithmeticExpressionSupport.bits_value] using hf₃
  let L := candidateWidth k s M
  have hL : 20 ≤ L := by dsimp [L, candidateWidth]; omega
  have hML : M.length ≤ L := by dsimp [L, candidateWidth]; omega
  have hΓL : (SparseCharging.rightConstant k).bits.length ≤ L := by
    dsimp [L, candidateWidth]; omega
  have hmax : max M.length (SparseCharging.rightConstant k).bits.length ≤ L :=
    max_le hML hΓL
  have hself : L ≤ L ^ 2 := by nlinarith
  cases hreg : r₃ 0 with
  | false =>
    obtain ⟨t, rf, he, hf, ht⟩ := budgetTest_eval k hk r₃ s M hM
    refine ⟨_, rf, he₁.seq (he₂.seq (he₃.seq (.ite_false hreg he))), ?_, ?_⟩
    · have hn : ¬ toNat M < SparseCharging.rightConstant k := by
        intro h
        have := hflag.mpr h
        simp [hreg] at this
      simpa only [hn, false_or] using hf
    · simp [w₂, w₁, w, prepared]
      change _ ≤ 12000 * (k + 1) * L ^ 2
      change t ≤ 10000 * (k + 1) * L ^ 2 at ht
      nlinarith
  | true =>
    refine ⟨_, r₃, he₁.seq (he₂.seq (he₃.seq (.ite_true hreg
        (Eval.base (StructuredProgram.Eval.skip (state r₃ w)))))), ?_, ?_⟩
    · exact ⟨fun _ => Or.inl (hflag.mp hreg), fun _ => hreg⟩
    · simp [w₂, w₁, w, prepared]
      change _ ≤ 12000 * (k + 1) * L ^ 2
      nlinarith

theorem test_dyadic_eval (k : ℕ) (hk : 2 ≤ k) (r : Regs) (s : List Bool) (e : ℕ) :
    ∃ t rf, Eval (test k) t (state r (prepared k s (dyadicWord e)))
        (state rf (prepared k s (dyadicWord e))) ∧
      (rf 0 = true ↔ SparseBudget.parameterTest k 1 (toNat s) e = false) ∧
      t ≤ 12000 * (k + 1) * candidateWidth k s (dyadicWord e) ^ 2 := by
  obtain ⟨t, rf, he, hf, ht⟩ := test_eval k hk r s (dyadicWord e) (by simp)
  refine ⟨t, rf, he, hf.trans ?_, ht⟩
  have hΓ := SparseBudget.four_le_rightConstant k hk
  simp only [dyadicWord_value, SparseBudget.parameterTest, decide_eq_false_iff_not, one_mul]
  omega

theorem double_eval (r : Regs) (w : Words) :
    Eval double 2 (state r w)
      (state (Function.update r 0 false) (Function.update w 1 (false :: w 1))) := by
  have hs := Eval.base (StructuredProgram.Eval.atom (.set (0 : Fin 8) false) (state r w))
  have hp := Eval.base (StructuredProgram.Eval.atom (.push (port 1) (0 : Fin 8))
    ((StructuredProgram.Atom.set (0 : Fin 8) false).eval (state r w)))
  have h : Eval double 2 (state r w)
      (⟨Function.update r 0 false, Function.update (state r w).stacks (port 1)
        (false :: w 1)⟩ : Data) := by
    simpa [double, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr] using hs.seq hp
  simpa only [state_update] using h

theorem double_prepared_eval (k : ℕ) (r : Regs) (s : List Bool) (e : ℕ) :
    Eval double 2 (state r (prepared k s (dyadicWord e)))
      (state (Function.update r 0 false) (prepared k s (dyadicWord (e + 1)))) := by
  have h := double_eval r (prepared k s (dyadicWord e))
  have heq : Function.update (prepared k s (dyadicWord e)) 1
      (false :: prepared k s (dyadicWord e) 1) = prepared k s (dyadicWord (e + 1)) := by
    funext i
    by_cases hi : i = 1
    · subst i
      simp [prepared, dyadicWord]
    · simp [hi, prepared]
  simpa only [heq] using h

/-- Termination follows from the proved first-passing index; every loop iteration
is an actual doubling trace followed by the concrete test trace. -/
theorem loop_eval (k : ℕ) (hk : 2 ≤ k) (s : List Bool) (e left : ℕ)
    (hstop : e + left = SparseBudget.chooseExponent k 1 (toNat s) (by decide))
    (r : Regs) (hr : r 0 = true ↔ SparseBudget.parameterTest k 1 (toNat s) e = false) :
    ∃ t rf, Eval (.while 0 (.seq double (test k))) t
        (state r (prepared k s (dyadicWord e)))
        (state rf (prepared k s (dyadicWord
          (SparseBudget.chooseExponent k 1 (toNat s) (by decide))))) ∧
      t ≤ (left + 1) * (12000 * (k + 1) * candidateWidth k s
        (dyadicWord (SparseBudget.chooseExponent k 1 (toNat s) (by decide))) ^ 2 + 3) := by
  induction left generalizing e r with
  | zero =>
    have he : e = SparseBudget.chooseExponent k 1 (toNat s) (by decide) := by omega
    have hp := SparseBudget.chooseExponent_spec k 1 (toNat s) (by decide)
    have hrfalse : r 0 = false := by
      cases h : r 0
      · rfl
      · have hbad := hr.mp h
        rw [he, hp] at hbad
        cases hbad
    refine ⟨1, r, ?_, by omega⟩
    simpa only [he] using Eval.while_false (body := .seq double (test k)) hrfalse
  | succ left ih =>
    have he : e < SparseBudget.chooseExponent k 1 (toNat s) (by decide) := by omega
    have hfail : SparseBudget.parameterTest k 1 (toNat s) e = false := by
      have hn := Nat.find_min (SparseBudget.exists_parameter k 1 (toNat s) (by decide)) he
      cases h : SparseBudget.parameterTest k 1 (toNat s) e
      · rfl
      · exact False.elim (hn h)
    have hd := double_prepared_eval k r s e
    obtain ⟨t, r₁, ht, hf, htime⟩ := test_dyadic_eval k hk (Function.update r 0 false) s (e + 1)
    obtain ⟨u, rf, hu, hutime⟩ := ih (e + 1) (by omega) r₁ hf
    refine ⟨2 + t + u + 1, rf, Eval.while_true (hr.mpr hfail) (hd.seq ht) hu, ?_⟩
    have hwidth : candidateWidth k s (dyadicWord (e + 1)) ≤
        candidateWidth k s (dyadicWord
          (SparseBudget.chooseExponent k 1 (toNat s) (by decide))) := by
      simp only [candidateWidth, dyadicWord_length]
      have hh := Nat.mul_le_mul_left (k - 1)
        (show e + 1 + 1 + 6 ≤
          SparseBudget.chooseExponent k 1 (toNat s) (by decide) + 1 + 6 by omega)
      omega
    have hcost := Nat.mul_le_mul_left (12000 * (k + 1)) (Nat.pow_le_pow_left hwidth 2)
    let C := 12000 * (k + 1) * candidateWidth k s
      (dyadicWord (SparseBudget.chooseExponent k 1 (toNat s) (by decide))) ^ 2
    have htC : t ≤ C := htime.trans (by simpa only [C] using hcost)
    have huC : u ≤ (left + 1) * (C + 3) := by simpa only [C] using hutime
    change 2 + t + u + 1 ≤ (left + 2) * (C + 3)
    calc
      2 + t + u + 1 ≤ 3 + C + (left + 1) * (C + 3) := by omega
      _ = (left + 2) * (C + 3) := by ring

theorem initCmd_eval (k : ℕ) (r : Regs) (s : List Bool) :
    ∃ t rf, Eval (initCmd k) t (state r (inputWords s))
      (state rf (prepared k s (dyadicWord 0))) ∧
      t ≤ 2 * (SparseCharging.rightConstant k).bits.length + 18 := by
  let w := inputWords s
  obtain ⟨r₁, he₁⟩ := load_eval r w 1 [true] (by simp [w, inputWords])
  let w₁ := Function.update w 1 [true]
  obtain ⟨r₂, he₂⟩ := load_eval r₁ w₁ 4 (3 : ℕ).bits (by simp [w₁, w, inputWords])
  let w₂ := Function.update w₁ 4 (3 : ℕ).bits
  obtain ⟨r₃, he₃⟩ := load_eval r₂ w₂ 5 [true] (by simp [w₂, w₁, w, inputWords])
  let w₃ := Function.update w₂ 5 [true]
  obtain ⟨r₄, he₄⟩ := load_eval r₃ w₃ 6 (16 : ℕ).bits
    (by simp [w₃, w₂, w₁, w, inputWords])
  let w₄ := Function.update w₃ 6 (16 : ℕ).bits
  obtain ⟨rf, he₅⟩ := load_eval r₄ w₄ 7 (SparseCharging.rightConstant k).bits
    (by simp [w₄, w₃, w₂, w₁, w, inputWords])
  have hframe : Function.update w₄ 7 (SparseCharging.rightConstant k).bits =
      prepared k s (dyadicWord 0) := by
    funext i
    fin_cases i <;> simp [w₄, w₃, w₂, w₁, w, inputWords, prepared, dyadicWord]
  refine ⟨_, rf, by
    simpa only [initCmd, hframe] using he₁.seq (he₂.seq (he₃.seq (he₄.seq he₅))), ?_⟩
  simp only [bits_three_length, bits_sixteen_length, List.length_singleton]
  omega

theorem search_eval (k : ℕ) (hk : 2 ≤ k) (r : Regs) (s : List Bool) :
    ∃ t rf, Eval (search k) t (state r (inputWords s))
      (state rf (prepared k s (dyadicWord
        (SparseBudget.chooseExponent k 1 (toNat s) (by decide))))) ∧
      t ≤ searchCost k s := by
  obtain ⟨t₁, r₁, he₁, ht₁⟩ := initCmd_eval k r s
  obtain ⟨t₂, r₂, he₂, hf₂, ht₂⟩ := test_dyadic_eval k hk r₁ s 0
  obtain ⟨t₃, rf, he₃, ht₃⟩ := loop_eval k hk s 0
    (SparseBudget.chooseExponent k 1 (toNat s) (by decide)) (by omega) r₂ hf₂
  refine ⟨t₁ + (t₂ + t₃), rf, he₁.seq (he₂.seq he₃), ?_⟩
  have hwidth : candidateWidth k s (dyadicWord 0) ≤ candidateWidth k s
      (dyadicWord (SparseBudget.chooseExponent k 1 (toNat s) (by decide))) := by
    simp only [candidateWidth, dyadicWord_length]
    have := Nat.mul_le_mul_left (k - 1)
      (show 0 + 1 + 6 ≤ SparseBudget.chooseExponent k 1 (toNat s) (by decide) + 1 + 6 by omega)
    omega
  have hcost := Nat.mul_le_mul_left (12000 * (k + 1)) (Nat.pow_le_pow_left hwidth 2)
  dsimp [searchCost]
  nlinarith

theorem chooseExponent_input_bits (k : ℕ) :
    ∃ T : ℕ, ∀ s : List Bool, 0 < toNat s →
      SparseBudget.chooseExponent k 1 (toNat s) (by decide) ≤ T + 2 * s.length := by
  obtain ⟨K, T, h⟩ := SparseBudget.choose_encoding_bounds k
  refine ⟨T, ?_⟩
  intro s hs
  have hb := ModularArithmetic.toNat_lt_pow_length s
  have hl := Nat.log_lt_of_lt_pow (ne_of_gt hs) hb
  have hn := (h 1 (toNat s) (by decide) hs).2
  omega

/-- Constants are chosen before the binary input. This is polynomial in encoding
length, not in the integer represented by the input word. -/
theorem searchCost_polynomial (k : ℕ) :
    ∃ K : ℕ, ∀ s : List Bool, 0 < toNat s → searchCost k s ≤ K * (s.length + 1) ^ 3 := by
  obtain ⟨T, hT⟩ := chooseExponent_input_bits k
  let g := (SparseCharging.rightConstant k).bits.length
  let D := (k + 2) * (T + g + 32)
  let E := 12000 * (k + 1) * D ^ 2 + 2 * g + 21
  refine ⟨(T + 5) * E, ?_⟩
  intro s hs
  let N := SparseBudget.chooseExponent k 1 (toNat s) (by decide)
  have hN : N ≤ T + 2 * s.length := hT s hs
  have hN' : N + 3 ≤ (T + 5) * (s.length + 1) := by nlinarith
  have hwidth : candidateWidth k s (dyadicWord N) ≤ D * (s.length + 1) := by
    simp only [candidateWidth, dyadicWord_length]
    have hsub := Nat.mul_le_mul_right (N + 1 + 6) (Nat.sub_le k 1)
    have hscaled := Nat.mul_le_mul_left (k + 1) hN
    have hD₁ : 2 * k + 3 ≤ D := by dsimp [D] <;> nlinarith
    have hD₂ : (k + 1) * T + 7 * k + g + 21 ≤ D := by dsimp [D] <;> nlinarith
    have hD₃ := Nat.mul_le_mul_right s.length hD₁
    change _ ≤ D * (s.length + 1)
    change _ + _ + _ + g + _ ≤ _
    nlinarith
  have hsq := Nat.pow_le_pow_left hwidth 2
  have hone : 1 ≤ (s.length + 1) ^ 2 := by nlinarith
  have hconstant := Nat.mul_le_mul_left (2 * g + 21) hone
  have hterm : 12000 * (k + 1) * candidateWidth k s (dyadicWord N) ^ 2 + 2 * g + 21 ≤
      E * (s.length + 1) ^ 2 := by
    dsimp [E]
    rw [mul_pow] at hsq
    have hscaled := Nat.mul_le_mul_left (12000 * (k + 1)) hsq
    nlinarith
  have hprod := Nat.mul_le_mul hN' hterm
  dsimp [searchCost]
  change (N + 3) * _ ≤ _
  calc
    _ ≤ ((T + 5) * (s.length + 1)) * (E * (s.length + 1) ^ 2) := hprod
    _ = (T + 5) * E * (s.length + 1) ^ 3 := by ring

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizationCorrectness
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPredProgram.zeroResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterPredProgram.zeroResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPredProgram.zeroResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!+# Canonical-input correctness of the encoded normalizer

The program consumes the body left by the separate header parser. The output
is exactly the typed sparsifier's ordered normalized input. The declared
variable universe is retained, so unused coordinates require no renaming.
-/

namespace SubexponentialSAT.SubexpNormalizationCorrectness

open BitProgram
open SubexpNormalizationProgram (Data Ready formulaCode program)

theorem canonical_body_eq {n : ℕ} (F : SAT.CNF (Fin n)) :
    formulaCode ((ExecQuantitativeSparsify.formulaList F).map (List.map Encoding.literalCode)) =
      Encoding.encodeCNFBody F :=
  ExecQuantitativeSparsify.encode_formulaList F

/-- The output is the exact ordered list that initializes the typed worklist. -/
theorem canonical_body_runsIn {n : ℕ} (F : SAT.CNF (Fin n)) (d : Data)
    (hsource : d.stacks 13 = Encoding.encodeCNFBody F) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 13 = normalizedBody F ∧
      RunsIn program (3300 * ((Encoding.encodeCNFBody F).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  have hs : d.stacks 13 =
      formulaCode ((ExecQuantitativeSparsify.formulaList F).map (List.map Encoding.literalCode)) := by
    simpa only [canonical_body_eq] using hsource
  obtain ⟨e, he, hout, hrun⟩ := SubexpNormalizationProgram.typed_program_runsIn
    (ExecQuantitativeSparsify.formulaList F) d hs hready
  rw [canonical_body_eq] at hrun
  exact ⟨e, he, hout, hrun⟩

theorem canonical_raw_body_runsIn {n : ℕ} (F : SAT.CNF (Fin n)) :
    ∃ e : Data, Ready e ∧ e.stacks 13 = normalizedBody F ∧
      RunsIn program (3300 * ((Encoding.encodeCNFBody F).length + 1) ^ 2)
        (initial program (Encoding.encodeCNFBody F)) (e.withPC none) := by
  let d := SubexpNormalizationProgram.inputData (Encoding.encodeCNFBody F)
  obtain ⟨e, he, hout, hrun⟩ := canonical_body_runsIn F d
    (by simp [d, SubexpNormalizationProgram.inputData])
    (SubexpNormalizationProgram.inputData_ready _)
  exact ⟨e, he, hout, hrun⟩

end SubexponentialSAT.SubexpNormalizationCorrectness

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparsePreparation
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executable threshold selection and normalization for variable-count sparsification -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry StackInterpreter BitInterpreter
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open scoped Classical
noncomputable section

theorem word_length {X A : Type} [Codec X] [Codec A] {f : X → List A} (hf : Poly f) :
    Realizes (tapeReg X) (fun x => (f x).length) := by
  change Poly (fun x => tally (f x).length)
  have eq (q : List A) : tally q.length = ruler q := by
    simpa only [ruler_length] using recover_tally (ruler q)
  simpa only [eq,id_eq] using hf.compose (Easy.ruler (X:=A) Easy.identity).poly

theorem unary_pow {X : Type} [Codec X] {f : X → ℕ} (hf : Realizes (tapeReg X) f) (D : ℕ) :
    Realizes (tapeReg X) (fun x => (f x)^D) := by
  induction D with
  | zero => simpa using (Realizes.fix (r:=tapeReg X) 1)
  | succ j ih => simpa only [pow_succ] using ih.times hf

theorem clockWord_poly (K D : ℕ) : Poly (clockWord K D) :=
  ((Realizes.fix K).times (unary_pow ((word_length (Poly.identity (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word))).plus (Realizes.fix 1)) D)).plus (Realizes.fix 1)

theorem initial_poly {r s l : ℕ} (P : BitProgram.Program r s l) : Poly (initial_image P) := by
  unfold initial_image image
  exact (Code.Poly.const (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) (Label.mk ((some P.entry,fun _ => false) : Control r l))).pair (pack_poly (fun j w => (BitProgram.initial P w).stacks j) (by
    intro j
    by_cases h : j=P.inputStack <;> simp only [h,ite_true, if_true,ite_false, if_false]
    · exact Poly.identity
    · exact Code.Poly.const _))

attribute [local irreducible] SubexpNormalizationProgram.program

private theorem readBack_poly {r s l : ℕ} (P : BitProgram.Program r s l) (port : Fin s) (K D : ℕ) :
    Poly (readBack P port K D) :=
  (((clockWord_poly K D).pair (initial_poly P)).compose (BitInterpreter.run_poly P)).sndCompose.compose (get_easy port).poly

/-- This consumes the body from the canonical Weak ETH encoding and returns
the normalized body in the sparse leaf syntax. -/
theorem normalization :
    ∃ norm : _root_.OAI.Computability.IntegerMultiplication.Bits.Word → _root_.OAI.Computability.IntegerMultiplication.Bits.Word, Poly norm ∧ ∀ {n : ℕ} (F : SAT.CNF (Fin n)),
      norm (Encoding.encodeCNFBody F) = SparseCountProgram.encodeBody
        (ExecCNF.normalize SAT.Literal.negate (ExecQuantitativeSparsify.formulaList F)) := by
  refine ⟨readBack SubexpNormalizationProgram.program 13 3300 2,readBack_poly _ _ _ _,?_⟩
  intro n F
  obtain ⟨e,_,result,t,ht,trace⟩ := SubexpNormalizationCorrectness.canonical_raw_body_runsIn F
  dsimp only [readBack,initial_image,clockWord]
  rw [BitInterpreter.run_eq _ trace rfl _ (by omega)]
  change get _ (pack e.stacks) = _
  rw [get_pack,result]
  simp only [SubexpNormalizationCorrectness.normalizedBody,SubexpNormalizationCorrectness.normalizedFormula,
    ExecCNFCodeTransport.normalizedInput_eq_normalize]
  rfl

private theorem initialBudget_poly : Poly (fun w => stateImage (initialBudget w)) := by
  apply (Code.Poly.const (Label.mk (fun _ : Fin 8 => false))).pair (pack_poly (fun i w => (initialBudget w).stacks i) _)
  intro i
  by_cases h : i.val<19
  · by_cases e : i=0
    · simpa [initialBudget,ParametersProgram.state,h,SparseBudgetProgram.inputWords,e] using (Poly.identity (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word))
    · simpa [initialBudget,ParametersProgram.state,h,SparseBudgetProgram.inputWords,e] using (Code.Poly.const (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) ([]:_root_.OAI.Computability.IntegerMultiplication.Bits.Word))
  · simpa [initialBudget,ParametersProgram.state,h] using (Code.Poly.const (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) ([]:_root_.OAI.Computability.IntegerMultiplication.Bits.Word))

/-- The physical dyadic threshold search is uniform over the reciprocal
budget word and runs in polynomial time in its encoding. -/
theorem threshold_program :
    ∃ threshold : _root_.OAI.Computability.IntegerMultiplication.Bits.Word → _root_.OAI.Computability.IntegerMultiplication.Bits.Word, Poly threshold ∧ ∀ w, 0 < BinaryArithmetic.toNat w →
      BinaryArithmetic.toNat (threshold w) = SparseBudget.chooseM 3 1 (BinaryArithmetic.toNat w) (by decide) := by
  obtain ⟨K,bound⟩ := SparseBudgetProgram.searchCost_polynomial 3
  let cmd := SparseBudgetProgram.search 3
  let pos := ParametersProgram.port 1
  let g (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) := get pos (call cmd 0 (clockWord K 3 w,stateImage (initialBudget w))).2
  refine ⟨g,(((clockWord_poly K 3).pair initialBudget_poly).compose (call_poly cmd 0)).sndCompose.compose (get_easy pos).poly,?_⟩
  intro w hp
  obtain ⟨t,rf,he,ht⟩ := SparseBudgetProgram.search_eval 3 (by decide) (fun _ => false) w
  have lim := bound w hp
  unfold g clockWord
  rw [call_eq _ _ he _ (by omega)]
  simp only [stateImage,get_pack,pos,ParametersProgram.state_port]
  exact SparseBudgetProgram.dyadicWord_value _

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseIteration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite-cost disjoint worklist on sparse counting tapes -/

namespace OAI.Computability.MultitapeWeakETH.SparseIteration

open IntegerMultiplication Code Bits Strip
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data_poly)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present_poly)
open scoped Classical
noncomputable section

private theorem front_poly : Poly front := by
  convert (Easy.listCase (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) [] Easy.fst).poly using 1
  all_goals try with_reducible_and_instances rfl
  funext xs; cases xs <;> rfl

private theorem tail_poly : Poly (List.tail (α:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word)) := by
  convert (Easy.listCase (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) [] Easy.snd).poly using 1
  all_goals try with_reducible_and_instances rfl
  funext xs; cases xs <;> rfl

private theorem empty_poly : Poly (List.isEmpty (α:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word)) := by
  convert (Easy.listCase (X:=_root_.OAI.Computability.IntegerMultiplication.Bits.Word) true (Easy.const false)).poly using 1
  all_goals try with_reducible_and_instances rfl
  funext xs; cases xs <;> rfl

private theorem prepend_poly : Poly prepend := by
  have cap : Poly (fun q : (Tally × List _root_.OAI.Computability.IntegerMultiplication.Bits.Word) × List _root_.OAI.Computability.IntegerMultiplication.Bits.Word => q.1.1) := by fun_prop
  have rows : Poly (fun q : (Tally × List _root_.OAI.Computability.IntegerMultiplication.Bits.Word) × List _root_.OAI.Computability.IntegerMultiplication.Bits.Word => q.1.2) := by fun_prop
  have cut : Poly (fun q : Tally × _root_.OAI.Computability.IntegerMultiplication.Bits.Word => clipped q.1 q.2) := (easy_cut Easy.identity).poly.fstCompose
  have a := (cap.pair (rows.compose front_poly)).compose cut
  have b := (cap.pair ((rows.compose tail_poly).compose front_poly)).compose cut
  exact (a.pair ((b.pair Easy.snd.poly).compose Easy.cons.poly)).compose Easy.cons.poly

private theorem positive_poly : Poly positive := by
  have empty : Poly (List.isEmpty (α:=Bool)) := by
    convert (Easy.listCase (X:=Bool) true (Easy.const false)).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext xs; cases xs <;> rfl
  exact ((Poly.filter id (Poly.identity (X:=Bool))).compose empty).compose Iter.negate.poly

private theorem positive_eq (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : positive w = decide (0 < value w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [positive,value_cons,digit] at ih ⊢
    omega

variable (split : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word → Option (List _root_.OAI.Computability.IntegerMultiplication.Bits.Word))
  (leaf : NativeGrid.CountQuery → _root_.OAI.Computability.IntegerMultiplication.Bits.Word)

theorem visit_poly (ps : Poly split) (pl : Poly leaf) : Poly (visit split leaf) := by
  have rows : Poly (fun q : Input => q.2.1) := by fun_prop
  have w := rows.compose front_poly
  have sel : Poly (test split) := ((show Poly (fun q : Input => q.1.1.2) by fun_prop).pair w).compose ps
  have args := ((show Poly (fun q : Input => q.1.1.1.1.1) by fun_prop).pair
    ((show Poly (fun q : Input => q.1.1.1.1.2) by fun_prop).pair w)).pair
      (show Poly (fun q : Input => q.1.1.1.2) by fun_prop)
  have yes : Poly (answer leaf) := (args.compose pl).compose positive_poly
  have hit : Poly (fun q : Input => q.2.2) := by fun_prop
  have rest := rows.compose tail_poly
  have children := (((show Poly (fun q : Input => q.1.2) by fun_prop).pair (sel.compose data_poly)).pair rest).compose prepend_poly
  exact Poly.choose (rows.compose empty_poly) Easy.snd.poly (Poly.choose (sel.compose present_poly)
    (children.pair hit) (rest.pair ((hit.pair yes).compose (Easy.finite (fun p : Bool × Bool => p.1 || p.2)).poly)))

private theorem word_size (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : size w=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih,Nat.mul_add]; omega

private theorem visit_size (c : Param × Tally) (w : Work) :
    size (visit split leaf (c,w)) ≤ 8*size c+size w := by
  rcases w with ⟨xs,b⟩
  cases xs with
  | nil => simp [visit]
  | cons x xs =>
    have bit (b : Bool) : size b=1 := rfl
    have cut (y : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : size (clipped c.2 y) ≤ 2*c.2.length+1 := by
      simp [clipped,cutLists,word_size]
    simp only [visit,List.isEmpty_cons,Bool.cond_false,List.tail_cons]
    cases hit : present (test split (c,x::xs,b)) with
    | true =>
      simp only [Bool.cond_true,prepend,size_prod,size_cons,size_tally,bit]
      have a := cut (front (data? (test split (c,x::xs,b))))
      have d := cut (front (data? (test split (c,x::xs,b))).tail)
      omega
    | false => simp [size_prod,bit]; omega

theorem execute_poly (ps : Poly split) (pl : Poly leaf) : Poly (execute split leaf) :=
  (Poly.bounder _ (visit_poly split leaf ps pl) 8 (visit_size split leaf)).sndCompose

end
end OAI.Computability.MultitapeWeakETH.SparseIteration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseRun
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A completed run of the tape worklist has the disjoint traversal's visit bound -/

namespace OAI.Computability.MultitapeWeakETH.SparseIteration

open IntegerMultiplication Code Bits Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse
open SparseDFSRefinement SparsePriorityProgram
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (positive)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (positive_eq)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (clipped)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (prepend)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (answer)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (test)
open _root_.OAI.Computability.MultitapeWeakETH.SparseIteration (front)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present)
open scoped Classical
noncomputable section

variable {n : ℕ}
  (split : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word → Option (List _root_.OAI.Computability.IntegerMultiplication.Bits.Word))
  (leaf : NativeGrid.CountQuery → _root_.OAI.Computability.IntegerMultiplication.Bits.Word)
  (N h : ℕ)
  (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word)

private theorem full_body (F : RawCNF n) (valid : Valid 3 F) :
    clipped (tally (SparseCountProgram.formulaBound n 3)) (SparseCountProgram.encodeBody F) =
      SparseCountProgram.encodeBody F := by
  have enough := SparseCountProgram.encodeBody_length_le F 3 valid.literal_nodup valid.clause_nodup
    (formulaSet_width_le F valid.width)
  simp [clipped,cutLists,List.take_of_length_le enough]

private theorem one_visit (branches : Branches n split w) (counts : Leaves n leaf N h w)
    (two : 2≤BinaryArithmetic.toNat w) (node : Node n) (rest : List (Node n)) (total : ℕ)
    (valid : Valid 3 node.formula) :
    ∃ next, Transition 3 (BinaryArithmetic.toNat w) ⟨node::rest,total⟩ next ∧
      visit split leaf (parameters n N h w,work ⟨node::rest,total⟩) = work next := by
  let F := node.formula
  rcases branches F valid with ⟨no,term⟩ | ⟨c,H,priority,found⟩
  · refine ⟨_,.leaf node rest total term,?_⟩
    have eq := counts F valid term
    change split (w,SparseCountProgram.encodeBody node.formula) = none at no
    simp only [visit,work,parameters,List.map_cons,List.isEmpty_cons,Bool.cond_false,test,front,
      List.headD_cons,no,present,Option.elim_none,List.tail_cons,answer,positive_eq]
    change (_,decide (0<total) || decide (0<value (leaf ((tally N,tally n,SparseCountProgram.encodeBody F),tally h)))) = _
    rw [eq]
    have sum : (0<total+rawCount F) ↔ (0<total ∨ 0 < rawCount F) := by omega
    change (_,decide (0<total) || decide (0 < rawCount F)) = (_,decide (0<total+rawCount F))
    simp [sum]
  · refine ⟨_,.branch node rest total c H valid priority,?_⟩
    obtain ⟨vA,vB⟩ := valid.children priority (by omega)
    change split (w,SparseCountProgram.encodeBody node.formula) = _ at found
    simp only [visit,work,parameters,List.map_cons,List.isEmpty_cons,Bool.cond_false,test,front,
      List.headD_cons,found,present,Option.elim_some,Bool.cond_true,data?,List.tail_cons,prepend,id_eq]
    rw [full_body _ vA,full_body _ vB]

/-- Every accepted step decreases the mathematical DFS potential. The
natural visit count below is both a completed trace and a sufficient tape
clock for every larger externally constructed cutoff. -/
theorem completed (branches : Branches n split w) (counts : Leaves n leaf N h w)
    (two : 2≤BinaryArithmetic.toNat w) (F : RawCNF n) (valid : Valid 3 F) :
    ∃ j, Transitions 3 (BinaryArithmetic.toNat w) j ⟨[⟨F,0⟩],0⟩ ⟨[],rawCount F⟩ ∧
      ∀ u, j≤u → execute split leaf (tally u,parameters n N h w,([SparseCountProgram.encodeBody F],false)) =
        decide (0 < rawCount F) := by
  let step (a : Work) := visit split leaf (parameters n N h w,a)
  have finish (s : Frontier n) (good : ∀ a ∈ s.pending, Valid 3 a.formula) :
      ∃ j b, Transitions 3 (BinaryArithmetic.toNat w) j s ⟨[],b⟩ ∧
        step^[j] (work s) = work (n:=n) ⟨[],b⟩ := by
    generalize hm : DFSCompletedTree.potential s = m
    induction m using Nat.strong_induction_on generalizing s with
    | h m ih =>
      rcases s with ⟨pending,b⟩
      cases pending with
      | nil => exact ⟨0,b,.refl _,rfl⟩
      | cons a rest =>
        obtain ⟨next,move,eq⟩ := one_visit split leaf N h w branches counts two a rest b (good a List.mem_cons_self)
        have dec := DFSCompletedTree.transition_potential_lt move two
        obtain ⟨j,t,path,run⟩ := ih _ (hm ▸ dec) next (move.pending_valid (by omega) good) rfl
        exact ⟨j+1,t,.cons move path,by rw [Function.iterate_succ_apply]; exact (congrArg (step^[j]) eq).trans run⟩
  obtain ⟨j,b,trace,run⟩ := finish ⟨[⟨F,0⟩],0⟩ (by simpa using valid)
  obtain rfl := trace.finished_count
  refine ⟨j,trace,?_⟩
  intro u le
  have fixed : step (work (n:=n) ⟨[],rawCount F⟩) = work (n:=n) ⟨[],rawCount F⟩ := rfl
  have frozen := Function.iterate_fixed (f:=step) (x:=work (n:=n) ⟨[],rawCount F⟩) fixed (u-j)
  change (step^[(tally u).length] (work (n:=n) ⟨[⟨F,0⟩],0⟩)).2 = _
  rw [tally_length,show u = u-j+j by omega,Function.iterate_add_apply,run,frozen]
  rfl

end
end OAI.Computability.MultitapeWeakETH.SparseIteration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VariableClock
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the traversal and the sparse searches to the original variable count -/

namespace OAI.Computability.MultitapeWeakETH.VariableClock

open IntegerMultiplication Code
noncomputable section

/-- One uniform exponent bound includes the finite small-volume padding. -/
theorem exponent_bound (cut K d : ℕ) (hd : 1<d) :
    ∃ q : ℕ, 1<q ∧ ∃ A C : ℕ, ∀ n : ℕ,
      (exponent cut K d q n:ℝ) ≤ A+C*(n:ℝ)^(1-(q:ℝ)⁻¹) := by
  have h : (1:ℝ)<d := by exact_mod_cast hd
  let δ := 1/(d:ℝ)
  have pos : 0<δ := by dsimp [δ] <;> positivity
  have small : δ<1 := (div_lt_one (by linarith)).mpr h
  obtain ⟨q,hq,clock⟩ := sparse_clock pos small
  let k := cut+32*K^2+3
  obtain ⟨C,hC⟩ := exists_nat_ge (2+(k:ℝ)^(1-δ))
  refine ⟨q,hq,exponent cut K d q 0,C,?_⟩
  intro n
  by_cases hn : n=0
  · subst n; exact le_add_of_nonneg_right (by positivity)
  let s := sparseBudget q n
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by dsimp [s,sparseBudget] <;> positivity)
  have h1 : 1 ≤ n*s^4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : n ≤ n*s^4 := Nat.le_mul_of_pos_right n (by positivity)
  have v : volume cut K n s ≤ k*n*s^4 := by
    have a := Nat.mul_le_mul_left cut h1
    dsimp [volume,k]
    nlinarith only [a,h1,h2]
  have vr : (volume cut K n s : ℝ) ≤ (k:ℝ)*n*(s:ℝ)^4 := by exact_mod_cast v
  have dlim : (depth d (volume cut K n s):ℝ) ≤ ((k:ℝ)*n*(s:ℝ)^4)^(1-δ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) vr (by linarith))
  have nlim : ((n/s:ℕ):ℝ) ≤ (n:ℝ)/s := by
    apply (le_div_iff₀ (by exact_mod_cast hs : (0:ℝ) < s)).mpr
    exact_mod_cast Nat.div_mul_le_self n s
  change ((n/s+depth d (volume cut K n s):ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  apply (add_le_add nlim dlim).trans
  apply (clock k (by positivity) n (by omega)).trans
  exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans (le_add_of_nonneg_left (by positivity))

/-- A polynomial in the charged integer scale gives exactly the multiplicative
input-length factor and variable-count running time in deterministic Weak ETH. -/
theorem charge {I : Type} {n base exp time : I → ℕ} (eta : ℝ) (A C : ℕ)
    (baseTwo : ∀ i, 2 ≤ base i)
    (cost : Dom (fun i => base i+2^(exp i)) time)
    (saving : ∀ i, (exp i:ℝ) ≤ A+C*(n i:ℝ)^(1-eta)) :
    ∃ c d : ℕ, ∀ i, (time i:ℝ) ≤ (2:ℝ)^(c*(n i:ℝ)^(1-eta)) * (base i:ℝ)^d := by
  obtain ⟨D,U,lim⟩ := cost
  let P := U*3^D*2^(D*A)
  refine ⟨D*C,P+D,?_⟩
  intro i
  let b := base i
  let e := exp i
  have hb : 2≤b := baseTwo i
  have power : 1≤2^e := Nat.one_le_two_pow
  have cap : b+2^e+1 ≤ 3*b*2^e := by nlinarith [Nat.mul_le_mul_left b power,Nat.mul_le_mul_right (2^e) hb]
  have t := (lim i).trans (Nat.mul_le_mul_left U (Nat.pow_le_pow_left cap D))
  have u : time i ≤ U*3^D*b^D*2^(D*e) := by
    simpa only [mul_pow,← pow_mul,Nat.mul_comm e D,mul_assoc] using t
  let v := (n i:ℝ)^(1-eta)
  have h := mul_le_mul_of_nonneg_left (saving i) (Nat.cast_nonneg D)
  have expBound : (2:ℝ)^(D*e) ≤ (2:ℝ)^(D*A)*(2:ℝ)^(((D*C:ℕ):ℝ)*v) := by
    rw [← Real.rpow_natCast (2:ℝ) (D*e),← Real.rpow_natCast (2:ℝ) (D*A),← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    dsimp [e,v]
    linarith only [h]
  have absorb : P ≤ b^P :=
    (Nat.lt_two_pow_self (n:=P)).le.trans (Nat.pow_le_pow_left hb P)
  calc
    (time i:ℝ) ≤ (U:ℝ)*3^D*(b:ℝ)^D*(2:ℝ)^(D*e) := by exact_mod_cast u
    _ ≤ (U:ℝ)*3^D*(b:ℝ)^D*((2:ℝ)^(D*A)*(2:ℝ)^(((D*C:ℕ):ℝ)*v)) := by gcongr
    _ = (2:ℝ)^(((D*C:ℕ):ℝ)*v)*(P:ℝ)*(b:ℝ)^D := by dsimp [P]; push_cast <;> ring
    _ ≤ (2:ℝ)^(((D*C:ℕ):ℝ)*v)*(b:ℝ)^P*(b:ℝ)^D := by gcongr; exact_mod_cast absorb
    _ = _ := by rw [pow_add]; ring

end
end OAI.Computability.MultitapeWeakETH.VariableClock
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VariableInput
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the variable count and constructing the dyadic reciprocal sparsification budget -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry
open Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

private theorem advance_poly : Poly advance := by unfold advance; fun_prop

private theorem advance_size (s : Scan) (b : Bool) : size (advance (s,b)) ≤ size s+2 := by
  rcases s with ⟨r,n,x⟩
  have snoc (bit : Bool) : size (x++[bit]) = size x+2 := by
    have h := size_append_right x [bit]
    simp only [size_cons,size_nil,show size bit=1 from rfl] at h
    omega
  cases r <;> cases b <;> simp [advance,snoc,show size ()=1 from rfl] <;> omega

private theorem scanning_poly : Poly (fun q : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × Scan => scanning q.1 q.2) := by
  apply Poly.fold_left advance_poly 5 1
  rintro ⟨w,s⟩ l h
  have cost (bs : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) (s : Scan) : size (scanning bs s) ≤ size s+2*bs.length := by
    induction bs generalizing s with
    | nil => simp [scanning]
    | cons b bs ih =>
      change size (scanning bs (advance (s,b))) ≤ _
      have hs := advance_size s b
      specialize ih (advance (s,b))
      simp only [List.length_cons,Nat.mul_add] at *
      omega
  have hl := h.length_le
  change l.length ≤ w.length at hl
  have sz := duration w
  exact (cost l s).trans (by simp only [size_prod,pow_one]; omega)

theorem header_poly : Poly header :=
  ((Poly.identity.pair (Code.Poly.const _)).compose scanning_poly).sndCompose

theorem header_eq (n : ℕ) (body : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : header (Encoding.encodeNat n++body) = (tally n,body) := by
  have read (w acc : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) (n : Tally) : scanning w (false,n,acc) = (false,n,acc++w) := by
    induction w generalizing acc with
    | nil => simp [scanning]
    | cons b w ih =>
      change scanning w (false,n,acc++[b]) = _
      rw [ih,List.append_assoc]; rfl
  have scanOnes (i j : ℕ) : scanning (Encoding.encodeNat i++body) (true,tally j,[]) =
      (false,tally (j+i),body) := by
    induction i generalizing j with
    | zero => simpa [Encoding.encodeNat,scanning,List.foldl_cons,advance] using read body [] (tally j)
    | succ i ih =>
      change scanning ((List.replicate (i+1) true ++ [false])++body) (true,tally j,[]) = _
      rw [List.replicate_succ,List.cons_append,List.cons_append]
      change scanning (Encoding.encodeNat i++body) (true,tally (j+1),[]) = _
      rw [ih,show j+1+i=j+(i+1) by omega]
  simpa only [header,Nat.zero_add,show tally 0=[] from rfl] using congrArg Prod.snd (scanOnes n 0)

private theorem floor_log (n : ℕ) : Nat.log 2 n = Nat.clog 2 (n+1)-1 := by
  by_cases hn : n=0
  · subst n; simp
  have upper := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    (show n+1 ≤ 2^(Nat.log 2 n+1) from Nat.lt_pow_succ_log_self (by decide) n)
  have lower := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr
    (show 2^(Nat.log 2 n) < n+1 from Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hn))
  omega

theorem reciprocal {I : Type} {r : Regime I} {n : I → ℕ} (known : Realizes r n) (q : ℕ) :
    Figure r (fun i => sparseBudget q (n i)) := by
  let bits := ((Figure.of_spoken known).added (Figure.natural 1)).short_log
  let logs := (Figure.of_spoken bits).subtracted (Figure.natural 1)
  let exps := logs.quotients (Figure.natural q)
  have lim := (diameter _ bits).mono (fun i => (Nat.div_le_self _ q).trans (Nat.sub_le _ 1))
  convert (Figure.natural 2).repeated (exps.pay lim) using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  rw [sparseBudget,floor_log]

theorem reciprocal_le (q n : ℕ) : sparseBudget q n ≤ n+1 := by
  by_cases hn : n=0
  · subst n; simp [sparseBudget]
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_self _ _)).trans ((Nat.pow_log_le_self 2 hn).trans (by omega))

theorem binary_value (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : BinaryArithmetic.toNat w = value w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [BinaryArithmetic.toNat,ih]

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VariableSetup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building the actual padded inputs from the canonical formula alone -/

namespace OAI.Computability.MultitapeWeakETH.VariableSetup

open IntegerMultiplication Code Bits Strip Staff Carry DyadicBudget VariableClock SparsePreparation SparseIteration
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse
open scoped Classical
noncomputable section

theorem visits_enough (K n s j : ℕ) (hs : 0 < s)
    (hj : (j:ℝ) ≤ ((24*K*s^2*n+1:ℕ):ℝ)^2*(2:ℝ)^((n:ℝ)/s)) : j ≤ visits K n s := by
  have rem := Nat.mod_lt n hs
  have eq := Nat.mod_add_div n s
  have le : n ≤ (n/s+1)*s := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/s) s]; omega
  have real : (n:ℝ)/s ≤ ((n/s+1:ℕ):ℝ) := (div_le_iff₀ (by exact_mod_cast hs)).mpr (by exact_mod_cast le)
  have pow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) real
  rw [Real.rpow_natCast] at pow
  exact_mod_cast hj.trans (mul_le_mul_of_nonneg_left pow (sq_nonneg _))

/-- A single charged program prepares both unary clocks, the tape parameters
and the initial normalized frontier. Its only input is the canonical CNF. -/
theorem prepare (cut K d q : ℕ) (hd : 1<d) :
    ∃ w : Case → _root_.OAI.Computability.IntegerMultiplication.Bits.Word, (∀ i, BinaryArithmetic.toNat (w i) = SparseBudget.chooseM 3 1 (sparseBudget q i.1) (by decide)) ∧
      (regime cut K d q).Has (query cut K d q w) := by
  let r := regime cut K d q
  let n (i : Case) := i.1
  let s (i : Case) := sparseBudget q (n i)
  let N (i : Case) := volume cut K (n i) (s i)
  let L (i : Case) := depth d (N i)
  have original : r.Has input := r.self
  have read : r.Has (fun i => (tally (n i),Encoding.encodeCNFBody i.2.val)) := by
    convert original.thenDo header_poly using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    exact (header_eq ..).symm
  have vars : Realizes r n := read.ez Easy.fst
  have nf := Figure.of_spoken vars
  have sf := reciprocal vars q
  obtain ⟨recipWord,pr,correct⟩ := sf
  obtain ⟨theta,pt,thetaEq⟩ := threshold_program
  let w (i : Case) := theta (recipWord i)
  have thresh : r.Has w := pr.thenDo pt
  refine ⟨w,fun i => ?_,?_⟩
  · have eq : BinaryArithmetic.toNat (recipWord i) = s i := (binary_value _).trans (correct i)
    simpa only [w,eq] using thetaEq (recipWord i) (eq ▸ (show 0 < s i by dsimp [s,sparseBudget] <;> positivity))
  have sd : Dom r.scale s := ((diameter n vars).add (Dom.const _ 1)).mono (fun i => reciprocal_le q (n i))
  have su : Realizes r s := (show Figure r s from ⟨recipWord,pr,correct⟩).pay sd
  let four := (su.times su).times (su.times su)
  have vol : Realizes r N := by
    convert (((Realizes.fix cut).plus ((Realizes.fix 2).times vars)).plus
      ((Realizes.fix 8).times (vars.times ((Realizes.fix (4*K^2)).times four)))).plus (Realizes.fix 1) using 1
    all_goals try with_reducible_and_instances rfl
    funext i; dsimp [N,VariableClock.volume] <;> ring
  have dep : Realizes r L := by
    have prog := Regime.Has.thenDo (g:=fun i => tally (N i)) vol (searchWidth_poly d)
    simpa only [searchWidth_eq _ _ hd,L,VariableClock.depth,Realizes,box,Function.comp_def] using prog
  have power (e : Case → ℕ) (le : ∀ i, e i ≤ exponent cut K d q (n i)) :
      Dom r.scale (fun i => 2^e i) := (Dom.base _).mono (fun i =>
        (Nat.pow_le_pow_right (by decide) (le i)).trans (Nat.le_add_left _ _))
  have pool : Realizes r (fun i => 2^L i) := ((Figure.natural 2).repeated dep).pay (power L (fun i => Nat.le_add_left ..))
  have ratio := nf.quotients (Figure.of_spoken su)
  have div : Realizes r (fun i => n i/s i) := ratio.pay ((diameter n vars).mono (fun i => Nat.div_le_self ..))
  have bins : Realizes r (fun i => 2^(n i/s i+1)) := ((Figure.natural 2).repeated (div.plus (Realizes.fix 1))).pay (by
    apply ((power (fun i => n i/s i) (fun i => Nat.le_add_right ..)).mul (Dom.const _ 2)).mono
    intro i; rw [pow_succ])
  let tree := (((Realizes.fix (24*K)).times (su.times su)).times vars).plus (Realizes.fix 1)
  have fuel : Realizes r (fun i => visits K (n i) (s i)) := by
    convert (tree.times tree).times bins using 1
    all_goals try with_reducible_and_instances rfl
    funext i; dsimp [visits] <;> ring
  have cap : Realizes r (fun i => SparseCountProgram.formulaBound (n i) 3) := by
    let p := ((Realizes.fix 2).times vars).plus (Realizes.fix 1)
    convert (vars.plus (Realizes.fix 2)).plus
      (((Realizes.fix 4).plus ((((Realizes.fix 8).times vars).plus (Realizes.fix 8)).times (Realizes.fix 3))).times
        ((Realizes.fix 4).times ((p.times p).times p))) using 1
    all_goals try with_reducible_and_instances rfl
    funext i; dsimp [SparseCountProgram.formulaBound] <;> ring
  obtain ⟨norm,pnorm,normEq⟩ := normalization
  have body : r.Has (fun i => SparseCountProgram.encodeBody (raw i)) := by
    convert (read.ez Easy.snd).thenDo pnorm using 1
    all_goals try with_reducible_and_instances rfl
    funext i; exact (normEq _).symm
  have stack := (body.pair (r.fixed ([] : List _root_.OAI.Computability.IntegerMultiplication.Bits.Word))).ez Easy.cons
  exact Regime.Has.pair fuel ((Regime.Has.pair ((Regime.Has.pair (Regime.Has.pair vol vars) pool).pair thresh) cap).pair
    (stack.pair (r.fixed false)))

end
end OAI.Computability.MultitapeWeakETH.VariableSetup
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseDecision
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From exact sparse counts to a single variable-count deterministic decision machine -/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication Code Bits Strip Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse
open SparseDFSRefinement SparsePreparation SparseIteration VariableSetup Filter
open scoped Classical
noncomputable section

/-- A polynomial counting tape with a power-saving unary search allowance
can be used on every width-three formula through the disjoint traversal. -/
theorem variable_count_decision_oai {d : ℕ} (hd : 1<d)
    (leaf : NativeGrid.CountQuery → _root_.OAI.Computability.IntegerMultiplication.Bits.Word) (pl : Poly leaf)
    (good : ∀ᶠ N : ℕ in atTop, ∀ {n b : ℕ} (F : RawCNF n), Valid 3 F →
      SAT.OccurrenceAtMost b (ExecCNF.formulaSet F) → 2*n+8*(n*b)+1 ≤ N →
      ∀ h : ℕ, 2^⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊ ≤ 2*h →
        value (leaf ((tally N,tally n,SparseCountProgram.encodeBody F),tally h)) = SAT.count (ExecCNF.formulaSet F))
    (split : _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word → Option (List _root_.OAI.Computability.IntegerMultiplication.Bits.Word)) (ps : Poly split)
    (branch : ∀ {n : ℕ} (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word), 2≤BinaryArithmetic.toNat w → Branches n split w) :
    PowerSavingDecision (fun _ F => decide (0<SAT.count F)) := by
  obtain ⟨cut,after⟩ := eventually_atTop.mp good
  obtain ⟨K,disjoint⟩ := disjoint_sparsification_bounds
  obtain ⟨q,hq,A,C,exps⟩ := VariableClock.exponent_bound cut K d hd
  obtain ⟨w,magnitude,start⟩ := prepare cut K d q hd
  let r := regime cut K d q
  have program : r.Has (fun i => decide (0<SAT.count i.2.val)) := by
    convert start.thenDo (execute_poly split leaf ps pl) using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    let n := i.1
    let s := sparseBudget q n
    let N := VariableClock.volume cut K n s
    let h := 2^VariableClock.depth d N
    let F := raw i
    have pos : 0 < s := by dsimp [s,sparseBudget] <;> positivity
    have two := (SparseBudget.chooseM_spec 3 1 s (by decide)).1
    have two' : 2≤BinaryArithmetic.toNat (w i) := (magnitude i) ▸ two
    have valid : Valid 3 F := Valid.normalize _ (ExecQuantitativeSparsify.formulaList_width i.2.val 3 i.2.property)
    have root : rawCount F = SAT.count i.2.val := by
      rw [show F = ExecCNF.normalize SAT.Literal.negate (ExecQuantitativeSparsify.formulaList i.2.val) from rfl,
        rawCount_normalize,rawCount,ExecQuantitativeSparsify.formulaList_set]
    obtain ⟨occ,tree⟩ := disjoint s pos
    have terminal : Leaves n leaf N h (w i) := by
      intro G vg missing
      have none := (magnitude i) ▸ missing
      have sparse : SAT.OccurrenceAtMost (4*K^2*s^4) (ExecCNF.formulaSet G) :=
        occ _ (formulaSet_width_le G vg.width) none
      have large : cut ≤ N := by dsimp [N,VariableClock.volume]; omega
      have fits : 2*n+8*(n*(4*K^2*s^4))+1 ≤ N := by dsimp [N,VariableClock.volume]; omega
      exact after N large G vg sparse fits h (by dsimp [h,VariableClock.depth]; omega)
    obtain ⟨j,path,run⟩ := completed split leaf N h (w i) (branch (w i) two')
      terminal two' F valid
    have clock := visits_enough K n s j pos (tree valid (magnitude i ▸ path))
    exact (congrArg (fun c : ℕ => decide (0 < c)) root.symm).trans (run _ clock).symm
  obtain ⟨M,time,bound,decides⟩ := DecisionTapes.compile_word_decision r.scale input
    (fun i => decide (0<SAT.count i.2.val)) (input_le cut K d q) program
  have baseTwo (i : Case) : 2≤base i := by
    simp only [base,input,Encoding.encodeCNF,Encoding.encodeNat,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  obtain ⟨c,k,cost⟩ := VariableClock.charge (n:=fun i : Case => i.1) (base:=base)
    (exp:=fun i => VariableClock.exponent cut K d q i.1) (q:ℝ)⁻¹ A C baseTwo bound (fun i => exps i.1)
  have large : (1:ℝ)<q := by exact_mod_cast hq
  refine ⟨(q:ℝ)⁻¹,c,k,M,by positivity,inv_lt_one_of_one_lt₀ large,?_⟩
  intro n F width
  let i : Case := ⟨n,F,width⟩
  exact ⟨time i,decides i,cost i⟩

end
end OAI.Computability.MultitapeWeakETH
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.variable_count_decision_oai := @OAI.Computability.MultitapeWeakETH.variable_count_decision_oai
