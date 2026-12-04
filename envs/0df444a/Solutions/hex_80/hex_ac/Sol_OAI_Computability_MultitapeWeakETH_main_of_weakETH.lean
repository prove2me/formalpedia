-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.main_of_weakETH
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:46:39.337465+00:00
-- url     : https://prove2.me/submissions/157934e2-22ee-42a1-9a0d-266adb5e8f88
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Expect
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
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Torsor.Defs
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Defs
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
import Mathlib.Data.Fin.Rev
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
import Mathlib.Data.Int.ConditionallyCompleteOrder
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
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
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
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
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
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Basic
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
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
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_d9.hex_f9.Def_OAIMultitapeWeakETH
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_67.hex_ad.Def_OAIQ684E007
import Theorems.hex_a5.hex_78.Thm_OAI_Computability_MultitapeWeakETH_FoldedNetwork_folded_geometry
import Theorems.hex_90.hex_04.Thm_OAI_Computability_MultitapeWeakETH_price_of_variable_weakETH

section
-- module Solutions.OAIQ684.IntegerMultiplication_TMModel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

namespace TM

namespace Tape
variable {A : Type*}

theorem absolute_apply (op : A × Move) (T : Tape A) (i : ℤ) :
    absolute (apply op T) i = if i = T.pos then op.1 else T.absolute i := by
  simp only [absolute, apply]
  have h : i - (T.pos + op.2.shift) + op.2.shift = i - T.pos := by omega
  simp only [h, sub_eq_zero]

end Tape

end TM

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexFiniteEntropy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_succ _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_succ_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_zero_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.MatrixMultiplication.Foundation.entropyTerm_one _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.Foundation

open scoped BigOperators

theorem entropyTerm_mul (p q : ℝ) :
    entropyTerm (p * q) = q * entropyTerm p + p * entropyTerm q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  rw [entropyTerm, Real.log_mul hp hq]
  unfold entropyTerm
  ring

theorem finiteEntropy_chain {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : A → B → ℝ) (hq : ∀ a, ∑ b, q a b = 1) :
    finiteEntropy (fun ab : A × B => p ab.1 * q ab.1 ab.2) =
      finiteEntropy p + ∑ a, p a * finiteEntropy (q a) := by
  simp only [finiteEntropy, Fintype.sum_prod_type, entropyTerm_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq, one_mul]

namespace FiniteLaw

variable {A B : Type*} [Fintype A] [Fintype B]

theorem map_mass_apply (p : FiniteLaw A) (f : A → B)
    (hf : Function.Injective f) (a : A) : (p.map f).mass (f a) = p.mass a := by
  classical
  simp [map_mass, hf.eq_iff]

theorem map_entropy_of_injective (p : FiniteLaw A) (f : A → B)
    (hf : Function.Injective f) : finiteEntropy (p.map f).mass = finiteEntropy p.mass := by
  classical
  have hterm (b : B) : entropyTerm ((p.map f).mass b) =
      ∑ a, if f a = b then entropyTerm (p.mass a) else 0 := by
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [map_mass_apply p f hf]
      simp [hf.eq_iff]
    · simp [map_mass, not_exists.mp hb]
  unfold finiteEntropy
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp

theorem joint_entropy (p : FiniteLaw A) (q : A → FiniteLaw B) :
    finiteEntropy (p.joint q).mass =
      finiteEntropy p.mass + ∑ a, p.mass a * finiteEntropy (q a).mass :=
  finiteEntropy_chain p.mass (fun a => (q a).mass) (fun a => (q a).total)

theorem mass_le_map_mass (p : FiniteLaw A) (f : A → B) (a : A) :
    p.mass a ≤ (p.map f).mass (f a) := by
  classical
  rw [map_mass]
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset A))
    (f := fun a' => if f a' = f a then p.mass a' else 0)
    (fun a' _ => by
      split_ifs
      · exact p.nonneg a'
      · exact le_rfl)
    (Finset.mem_univ a)
  simpa using h

theorem map_mass_mul_conditional [DecidableEq B]
    (p : FiniteLaw A) (f : A → B) (b : B) (a : A) :
    (p.map f).mass b * (p.conditional f b).mass a =
      if f a = b then p.mass a else 0 := by
  classical
  by_cases hzero : (p.map f).mass b = 0
  · have ha : f a = b → p.mass a = 0 := by
      intro hab
      have hle := p.mass_le_map_mass f a
      rw [hab, hzero] at hle
      exact le_antisymm hle (p.nonneg a)
    rw [hzero, zero_mul]
    by_cases hab : f a = b
    · rw [ite_eq_left hab, ha hab]
    · rw [ite_eq_right hab]
  · simp only [conditional, hzero, ↓reduceDIte]
    by_cases hab : f a = b
    · simpa only [hab, ite_true, if_true] using (mul_div_cancel₀ (p.mass a) hzero)
    · simp only [hab, ite_false, if_false, zero_div, mul_zero]

theorem entropy_eq_map_add_conditional (p : FiniteLaw A) (f : A → B) :
    finiteEntropy p.mass = finiteEntropy (p.map f).mass +
      ∑ b, (p.map f).mass b * finiteEntropy (p.conditional f b).mass := by
  classical
  let graph : A → B × A := fun a => (f a, a)
  have hinj : Function.Injective graph := fun _ _ h => congrArg Prod.snd h
  have hmass : ((p.map f).joint (p.conditional f)).mass = (p.map graph).mass := by
    funext ba
    rcases ba with ⟨b, a⟩
    change (p.map f).mass b * (p.conditional f b).mass a = (p.map graph).mass (b, a)
    rw [map_mass_mul_conditional, map_mass, Finset.sum_eq_single a]
    · simp only [graph, Prod.mk.injEq, and_true]
    · intro x _ hxa
      simp only [graph, Prod.mk.injEq, hxa, and_false, ite_false, if_false]
    · intro ha
      exact (ha (Finset.mem_univ a)).elim
  calc
    finiteEntropy p.mass = finiteEntropy (p.map graph).mass :=
      (p.map_entropy_of_injective graph hinj).symm
    _ = finiteEntropy ((p.map f).joint (p.conditional f)).mass := by rw [hmass]
    _ = _ := (p.map f).joint_entropy (p.conditional f)

end FiniteLaw
end MatrixMultiplication.Foundation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexEntropyContinuity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_succ _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_succ_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_zero_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

open scoped Topology
open Filter

namespace MatrixMultiplication.Foundation

theorem mul_entropyTerm_inv (x : ℝ) : x * entropyTerm x⁻¹ = Real.log x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [entropyTerm, Real.log_inv]
    calc
      _ = (x * x⁻¹) * Real.log x := by ring
      _ = Real.log x := by rw [mul_inv_cancel₀ hx, one_mul]

theorem finiteEntropy_uniform {A : Type*} [Fintype A] :
    finiteEntropy (fun _a : A => (Fintype.card A : ℝ)⁻¹) =
      Real.log (Fintype.card A) := by
  simp only [finiteEntropy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_entropyTerm_inv (Fintype.card A)

theorem entropyTerm_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ entropyTerm p :=
  Real.negMulLog_nonneg hp₀ hp₁

theorem concaveOn_entropyTerm : ConcaveOn ℝ (Set.Ici 0) entropyTerm :=
  Real.concaveOn_negMulLog

theorem tendsto_finiteEntropy_of_tendsto {I A : Type*} [Fintype A]
    {l : Filter I} {p : I → A → ℝ} {q : A → ℝ}
    (h : ∀ a, Tendsto (fun i => p i a) l (𝓝 (q a))) :
    Tendsto (fun i => finiteEntropy (p i)) l (𝓝 (finiteEntropy q)) :=
  continuous_finiteEntropy.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)

theorem finiteEntropy_nonneg {A : Type*} [Fintype A] (p : A → ℝ)
    (hp₀ : ∀ a, 0 ≤ p a) (hp₁ : ∀ a, p a ≤ 1) : 0 ≤ finiteEntropy p := by
  exact Finset.sum_nonneg fun a _ => entropyTerm_nonneg (hp₀ a) (hp₁ a)

theorem finiteEntropy_le_log_card {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (htotal : ∑ a, p a = 1) :
    finiteEntropy p ≤ Real.log (Fintype.card A) := by
  classical
  have hcard : 0 < Fintype.card A := by
    by_contra h
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    simp at htotal
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr hcard
  have hw : ∑ _a : A, (Fintype.card A : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn.ne']
  have hJ := concaveOn_entropyTerm.le_map_sum
    (t := (Finset.univ : Finset A))
    (w := fun _a : A => (Fintype.card A : ℝ)⁻¹) (p := p)
    (fun _a _ha => (inv_pos.mpr hn).le) hw (fun a _ha => hp a)
  have hJ' : (Fintype.card A : ℝ)⁻¹ * finiteEntropy p ≤
      entropyTerm (Fintype.card A : ℝ)⁻¹ := by
    simpa only [smul_eq_mul, ← Finset.mul_sum, htotal, mul_one, finiteEntropy] using hJ
  calc
    finiteEntropy p = (Fintype.card A : ℝ) *
        ((Fintype.card A : ℝ)⁻¹ * finiteEntropy p) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    _ ≤ (Fintype.card A : ℝ) * entropyTerm (Fintype.card A : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hJ' hn.le
    _ = Real.log (Fintype.card A) := mul_entropyTerm_inv (Fintype.card A)

namespace FiniteLaw

variable {A : Type*} [Fintype A]

@[simp] theorem uniform_entropy [Nonempty A] :
    finiteEntropy (uniform A).mass = Real.log (Fintype.card A) :=
  finiteEntropy_uniform

theorem mass_le_one (p : FiniteLaw A) (a : A) : p.mass a ≤ 1 := by
  calc
    p.mass a ≤ ∑ b, p.mass b :=
      Finset.single_le_sum (fun b _hb => p.nonneg b) (Finset.mem_univ a)
    _ = 1 := p.total

theorem entropy_nonneg (p : FiniteLaw A) : 0 ≤ finiteEntropy p.mass :=
  finiteEntropy_nonneg p.mass p.nonneg p.mass_le_one

theorem entropy_le_log_card (p : FiniteLaw A) :
    finiteEntropy p.mass ≤ Real.log (Fintype.card A) :=
  finiteEntropy_le_log_card p.mass p.nonneg p.total

theorem map_entropy_le {B : Type*} [Fintype B] (p : FiniteLaw A) (f : A → B) :
    finiteEntropy (p.map f).mass ≤ finiteEntropy p.mass := by
  calc
    finiteEntropy (p.map f).mass ≤ finiteEntropy (p.map f).mass +
        ∑ b, (p.map f).mass b * finiteEntropy (p.conditional f b).mass :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun b _ =>
        mul_nonneg ((p.map f).nonneg b) ((p.conditional f b).entropy_nonneg))
    _ = finiteEntropy p.mass := (p.entropy_eq_map_add_conditional f).symm

theorem entropy_tendsto {I : Type*} {l : Filter I}
    {p : I → FiniteLaw A} {q : FiniteLaw A}
    (h : ∀ a, Tendsto (fun i => (p i).mass a) l (𝓝 (q.mass a))) :
    Tendsto (fun i => finiteEntropy (p i).mass) l (𝓝 (finiteEntropy q.mass)) :=
  tendsto_finiteEntropy_of_tendsto h

end FiniteLaw
end MatrixMultiplication.Foundation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexHierarchyEntropy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.labelRecordZero_subsingleton
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.appendCode_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.appendPrefix_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.decodedFine_eq_geometryDecode _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.encodeSourceWord_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.finePrefix_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.mem_conditionalFinset _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.oldPrefix_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.rootPrefixWord_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.sourcePrefixEquiv_apply_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.sourcePrefixEquiv_symm_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.sourceSymbol_encodeSourceWord _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.sourceSymbol_record _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_entropy _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.MatrixMultiplication.Foundation.entropyTerm_one _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

namespace MatrixMultiplication.Foundation

open scoped BigOperators

universe u v

noncomputable section

namespace FiniteLaw

theorem map_mass_mul_conditional_map {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (p : FiniteLaw A) (f : A → B) (g : A → C) (b : B) (c : C) :
    (p.map f).mass b * ((p.conditional f b).map g).mass c =
      (p.map (fun a => (f a, g a))).mass (b, c) := by
  classical
  rw [map_mass (p.conditional f b) g c, Finset.mul_sum,
    map_mass p (fun a => (f a, g a)) (b, c)]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hgc : g a = c
  · rw [ite_eq_left hgc, map_mass_mul_conditional]
    simp only [Prod.mk.injEq, hgc, and_true]
  · rw [ite_eq_right hgc, mul_zero]
    have hpair : (f a, g a) ≠ (b, c) :=
      fun he => hgc (congrArg Prod.snd he)
    rw [ite_eq_right hpair]

end FiniteLaw

namespace FiniteLabelHierarchy

variable {Label : ℕ → Type u} [∀ n, Fintype (Label n)] {depth : ℕ}

theorem refinementEntropy_eq (h : FiniteLabelHierarchy Label depth)
    (n : ℕ) (hn : n < depth) :
    h.refinementEntropy n =
      ∑ r, (h.prefixLaw n (Nat.le_of_lt hn)).mass r *
        finiteEntropy (h.conditional n hn r).mass := by
  simp only [refinementEntropy, dite_eq_left hn]

theorem prefixLaw_entropy_succ (h : FiniteLabelHierarchy Label depth)
    (n : ℕ) (hn : n + 1 ≤ depth) :
    finiteEntropy (h.prefixLaw (n + 1) hn).mass =
      finiteEntropy (h.prefixLaw n (Nat.le_of_succ_le hn)).mass +
        h.refinementEntropy n := by
  rw [refinementEntropy_eq h n (Nat.lt_of_succ_le hn)]
  exact FiniteLaw.joint_entropy (h.prefixLaw n (Nat.le_of_succ_le hn))
    (h.conditional n (Nat.lt_of_succ_le hn))

theorem prefixLaw_entropy (h : FiniteLabelHierarchy Label depth)
    (n : ℕ) (hn : n ≤ depth) :
    finiteEntropy (h.prefixLaw n hn).mass =
      ∑ j ∈ Finset.range n, h.refinementEntropy j := by
  induction n with
  | zero =>
      simp [prefixLaw, finiteEntropy, entropyTerm, LabelRecord]
  | succ n ih =>
      rw [prefixLaw_entropy_succ h n hn,
        ih (Nat.le_of_succ_le hn), Finset.sum_range_succ]

theorem recordLaw_entropy (h : FiniteLabelHierarchy Label depth) :
    finiteEntropy h.recordLaw.mass =
      ∑ j ∈ Finset.range depth, h.refinementEntropy j :=
  h.prefixLaw_entropy depth le_rfl

theorem refinementEntropy_sum_of_injective_record
    {A : Type v} [Fintype A] (h : FiniteLabelHierarchy Label depth)
    (p : FiniteLaw A) (record : A → LabelRecord Label depth)
    (hinjective : Function.Injective record)
    (hmass : h.recordLaw.mass = (p.map record).mass) :
    (∑ j ∈ Finset.range depth, h.refinementEntropy j) = finiteEntropy p.mass := by
  calc
    (∑ j ∈ Finset.range depth, h.refinementEntropy j) =
        finiteEntropy h.recordLaw.mass := h.recordLaw_entropy.symm
    _ = finiteEntropy (p.map record).mass := congrArg finiteEntropy hmass
    _ = finiteEntropy p.mass := p.map_entropy_of_injective record hinjective

theorem ofLawLabels_prefixLaw_mass {A : Type v} [Fintype A]
    (p : FiniteLaw A) (labels : ∀ n, A → Label n)
    (depth n : ℕ) (hn : n ≤ depth) :
    ((ofLawLabels p labels depth).prefixLaw n hn).mass =
      (p.map (labelRecordOf labels n)).mass := by
  classical
  induction n with
  | zero =>
      funext r
      rw [prefixLaw_zero_mass, FiniteLaw.map_mass]
      refine p.total.symm.trans ?_
      apply Finset.sum_congr rfl
      intro a _
      rw [ite_eq_left (show labelRecordOf labels 0 a = r by cases r; rfl)]
  | succ n ih =>
      funext rs
      rcases rs with ⟨r, s⟩
      rw [prefixLaw_succ_mass]
      change ((ofLawLabels p labels depth).prefixLaw n
          (Nat.le_of_succ_le hn)).mass r *
        ((p.conditional (labelRecordOf labels n) r).map (labels n)).mass s =
          (p.map (labelRecordOf labels (n + 1))).mass (r, s)
      rw [ih (Nat.le_of_succ_le hn)]
      exact p.map_mass_mul_conditional_map
        (labelRecordOf labels n) (labels n) r s

theorem ofLawLabels_refinementEntropy_eq {A : Type v} [Fintype A]
    (p : FiniteLaw A) (labels : ∀ n, A → Label n)
    (depth n : ℕ) (hn : n < depth) :
    (ofLawLabels p labels depth).refinementEntropy n =
      ∑ r : LabelRecord Label n, (p.map (labelRecordOf labels n)).mass r *
        finiteEntropy ((p.conditional (labelRecordOf labels n) r).map (labels n)).mass := by
  rw [refinementEntropy_eq _ n hn,
    ofLawLabels_prefixLaw_mass p labels depth n (Nat.le_of_lt hn)]
  rfl

theorem ofLawLabels_refinementEntropy_sum {A : Type v} [Fintype A]
    (p : FiniteLaw A) (labels : ∀ n, A → Label n) (depth : ℕ)
    (hinjective : Function.Injective (labelRecordOf labels depth)) :
    (∑ j ∈ Finset.range depth,
      (ofLawLabels p labels depth).refinementEntropy j) = finiteEntropy p.mass := by
  apply (ofLawLabels p labels depth).refinementEntropy_sum_of_injective_record
    p (labelRecordOf labels depth) hinjective
  exact ofLawLabels_prefixLaw_mass p labels depth depth le_rfl

end FiniteLabelHierarchy

end
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Duality_EntropyHelpers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Dual matrix multiplication exponents and finite rectangular constructions. -/

noncomputable section

namespace MatrixMultiplication.DualEntropyHelpers

open MatrixMultiplication.Foundation
open scoped BigOperators

variable {A B C X : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype X]

theorem map_comp_mass (p : FiniteLaw A) (f : A → B) (g : B → C) :
    ((p.map f).map g).mass = (p.map (fun a => g (f a))).mass := by
  classical
  funext c
  simp only [FiniteLaw.map_mass]
  calc
    (∑ b, if g b = c then ∑ a, if f a = b then p.mass a else 0 else 0) =
        ∑ b, ∑ a, if f a = b then (if g b = c then p.mass a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : g b = c <;> simp [h]
    _ = ∑ a, ∑ b, if f a = b then (if g b = c then p.mass a else 0) else 0 :=
      Finset.sum_comm
    _ = ∑ a, if g (f a) = c then p.mass a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp

end MatrixMultiplication.DualEntropyHelpers

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexConditionalTypeCounting
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

namespace MatrixMultiplication.Foundation

open scoped BigOperators

variable {A B I : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

omit [DecidableEq A] [DecidableEq B] in
theorem multinomial_prod_counts (counts : A × B → ℕ) :
    Nat.multinomial Finset.univ counts =
      Nat.multinomial Finset.univ (fun a => ∑ b, counts (a, b)) *
        ∏ a, Nat.multinomial Finset.univ (fun b => counts (a, b)) := by
  apply Nat.mul_left_cancel (Nat.prod_factorial_pos Finset.univ counts)
  rw [Nat.multinomial_spec]
  symm
  calc
    (∏ ab, (counts ab).factorial) *
        (Nat.multinomial Finset.univ (fun a => ∑ b, counts (a, b)) *
          ∏ a, Nat.multinomial Finset.univ (fun b => counts (a, b))) =
        ((∏ a, ∏ b, (counts (a, b)).factorial) *
          ∏ a, Nat.multinomial Finset.univ (fun b => counts (a, b))) *
          Nat.multinomial Finset.univ (fun a => ∑ b, counts (a, b)) := by
      rw [Fintype.prod_prod_type]
      ac_rfl
    _ = (∏ a, ((∏ b, (counts (a, b)).factorial) *
          Nat.multinomial Finset.univ (fun b => counts (a, b)))) *
          Nat.multinomial Finset.univ (fun a => ∑ b, counts (a, b)) := by
      rw [Finset.prod_mul_distrib]
    _ = (∏ a, (∑ b, counts (a, b)).factorial) *
          Nat.multinomial Finset.univ (fun a => ∑ b, counts (a, b)) := by
      congr 1
      apply Finset.prod_congr rfl
      intro a _
      exact Nat.multinomial_spec Finset.univ (fun b => counts (a, b))
    _ = (∑ a, ∑ b, counts (a, b)).factorial :=
      Nat.multinomial_spec Finset.univ (fun a => ∑ b, counts (a, b))
    _ = (∑ ab, counts ab).factorial := by rw [Fintype.sum_prod_type]

end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexSeparationAsymptotics
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.Foundation.Separation

open Filter

theorem log_nat_prod {I : Type*} (s : Finset I) (a : I → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) :
    Real.log ((∏ i ∈ s, a i : ℕ) : ℝ) = ∑ i ∈ s, Real.log (a i : ℝ) := by
  rw [Nat.cast_prod]
  exact Real.log_prod (s := s) (f := fun i => (a i : ℝ)) fun i hi =>
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ha i hi))

theorem tendsto_log_nat_prod_div_nat {I : Type*} (s : Finset I)
    {K : I → ℕ → ℕ} {H : I → ℝ}
    (hK : ∀ i ∈ s, ∀ N, 0 < K i N)
    (hpop : ∀ i ∈ s,
      Tendsto (fun N => Real.log (K i N : ℝ) / (N : ℝ)) atTop (nhds (H i))) :
    Tendsto (fun N => Real.log ((∏ i ∈ s, K i N : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds (∑ i ∈ s, H i)) := by
  have hsum := tendsto_finsetSum s hpop
  apply hsum.congr
  intro N
  rw [log_nat_prod s (fun i => K i N) (fun i hi => hK i hi N)]
  simp only [div_eq_mul_inv, Finset.sum_mul]

end MatrixMultiplication.Foundation.Separation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexFiniteControl
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

namespace MatrixMultiplication.Foundation
namespace FiniteControl

open scoped BigOperators

theorem exists_common_bank_multiple {Node : Type*} [Fintype Node]
    (denominator blockSize : Node → ℕ)
    (denominator_pos : ∀ node, 0 < denominator node)
    (blockSize_pos : ∀ node, 0 < blockSize node) :
    ∃ bank : ℕ, 0 < bank ∧
      ∀ node, denominator node * blockSize node ∣ bank := by
  classical
  refine ⟨∏ node, denominator node * blockSize node, ?_, ?_⟩
  · exact Finset.prod_pos fun node _ =>
      Nat.mul_pos (denominator_pos node) (blockSize_pos node)
  · intro node
    exact Finset.dvd_prod_of_mem (fun node => denominator node * blockSize node)
      (Finset.mem_univ node)

theorem exists_exact_rational_tiling {Node : Type*} [Fintype Node]
    (weight : Node → ℚ) (nonnegative : ∀ node, 0 ≤ weight node)
    (blockSize : Node → ℕ) (blockSize_pos : ∀ node, 0 < blockSize node) :
    ∃ bank : ℕ, 0 < bank ∧ ∀ node, ∃ copies : ℕ,
      (bank : ℚ) * weight node = (copies * blockSize node : ℕ) := by
  obtain ⟨bank, bank_pos, divisible⟩ := exists_common_bank_multiple
    (fun node => (weight node).den) blockSize
    (fun node => (weight node).den_pos) blockSize_pos
  refine ⟨bank, bank_pos, ?_⟩
  intro node
  obtain ⟨multiple, hmultiple⟩ := divisible node
  refine ⟨multiple * (weight node).num.toNat, ?_⟩
  have hnum : ((weight node).num.toNat : ℚ) = ((weight node).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (nonnegative node))
  have hden : ((weight node).den : ℚ) ≠ 0 := by
    exact_mod_cast (weight node).den_ne_zero
  calc
    (bank : ℚ) * weight node =
        (bank : ℚ) * (((weight node).num : ℚ) / ((weight node).den : ℚ)) := by
      rw [(weight node).num_div_den]
    _ = ((multiple * (weight node).num.toNat) * blockSize node : ℕ) := by
      rw [hmultiple]
      push_cast
      rw [hnum]
      field_simp [hden]

end FiniteControl
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexRationalTypes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_succ _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_succ_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLabelHierarchy.prefixLaw_zero_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_entropy _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_mass _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

namespace MatrixMultiplication.Foundation

open scoped BigOperators

namespace RationalLaw

variable {A B : Type*} [Fintype A] [Fintype B]

theorem exists_exact_counts (p : RationalLaw A) :
    ∃ D : ℕ, 0 < D ∧ ∃ counts : A → ℕ,
      (∑ a, counts a) = D ∧
      ∀ a, (counts a : ℚ) = (D : ℚ) * p.mass a := by
  classical
  obtain ⟨D, hD, hcopies⟩ := FiniteControl.exists_exact_rational_tiling
    p.mass p.nonneg (fun _ => 1) (fun _ => Nat.zero_lt_one)
  choose counts hcounts using hcopies
  have hc : ∀ a, (counts a : ℚ) = (D : ℚ) * p.mass a := by
    intro a
    simpa using (hcounts a).symm
  refine ⟨D, hD, counts, ?_, hc⟩
  have hsum : (∑ a, (counts a : ℚ)) = (D : ℚ) := by
    simp_rw [hc]
    rw [← Finset.mul_sum, p.total, mul_one]
  exact_mod_cast hsum

theorem exact_counts_real_mass (p : RationalLaw A) {D : ℕ} (hD : 0 < D)
    {counts : A → ℕ}
    (hcounts : ∀ a, (counts a : ℚ) = (D : ℚ) * p.mass a) (a : A) :
    (counts a : ℝ) / (D : ℝ) = p.toFiniteLaw.mass a := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  apply (div_eq_iff hDr).2
  have hc : (counts a : ℝ) = (D : ℝ) * (p.mass a : ℝ) := by
    exact_mod_cast hcounts a
  simpa only [toFiniteLaw_mass, mul_comm] using hc

theorem exists_type_representation (p : RationalLaw A) :
    ∃ counts : A → ℕ, 0 < ∑ a, counts a ∧
      ∀ a, (counts a : ℝ) / (∑ a, counts a : ℕ) = p.toFiniteLaw.mass a := by
  obtain ⟨D, hD, counts, hsum, hcounts⟩ := p.exists_exact_counts
  refine ⟨counts, by simpa only [hsum] using hD, ?_⟩
  intro a
  rw [hsum]
  exact p.exact_counts_real_mass hD hcounts a

end RationalLaw

private theorem exists_nonnegative_rat_below (x : ℝ) (hx : 0 ≤ x)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) ≤ x ∧ (r = 0 ↔ x = 0) ∧
      |(r : ℝ) - x| < δ := by
  by_cases hx0 : x = 0
  · subst x
    exact ⟨0, le_rfl, by simp, by simp, by simpa using hδ⟩
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hlo : max 0 (x - δ) < x := max_lt hxpos (by linarith)
  obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn hlo
  have hrpos : (0 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hrlo
  have hrposq : (0 : ℚ) < r := by exact_mod_cast hrpos
  refine ⟨r, hrposq.le, hrhi.le,
    iff_of_false (ne_of_gt hrposq) hx0, ?_⟩
  have hrlo' : x - δ < r := lt_of_le_of_lt (le_max_right _ _) hrlo
  rw [abs_of_nonpos (sub_nonpos.mpr hrhi.le)]
  linarith

namespace FiniteLaw

variable {A : Type*} [Fintype A]

theorem exists_rational_approximation (p : FiniteLaw A) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : RationalLaw A,
      (∀ a, q.mass a = 0 ↔ p.mass a = 0) ∧
      ∀ a, |(q.mass a : ℝ) - p.mass a| < ε := by
  classical
  have hpivot : ∃ a, 0 < p.mass a := by
    by_contra h
    have hnonpos : ∀ a, p.mass a ≤ 0 :=
      fun a => le_of_not_gt (fun ha => h ⟨a, ha⟩)
    have hsum : (∑ a, p.mass a) ≤ 0 :=
      Finset.sum_nonpos (fun a _ => hnonpos a)
    rw [p.total] at hsum
    norm_num at hsum
  obtain ⟨a₀, ha₀⟩ := hpivot
  let δ : ℝ := ε / ((Fintype.card A : ℝ) + 1)
  have hcard : 0 ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
  have hden : 0 < (Fintype.card A : ℝ) + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have hδε : δ * ((Fintype.card A : ℝ) + 1) = ε :=
    div_mul_cancel₀ ε (ne_of_gt hden)
  have hcardδ : 0 ≤ (Fintype.card A : ℝ) * δ := mul_nonneg hcard hδ.le
  have hδle : δ ≤ ε := by nlinarith
  choose r hrnonneg hrle hrzero hrclose using
    fun a => exists_nonnegative_rat_below (p.mass a) (p.nonneg a) δ hδ
  have hsum : (∑ a, (r a : ℝ)) ≤ 1 := by
    calc
      (∑ a, (r a : ℝ)) ≤ ∑ a, p.mass a :=
        Finset.sum_le_sum (fun a _ => hrle a)
      _ = 1 := p.total
  have hrest : 0 ≤ 1 - ∑ a, (r a : ℝ) := sub_nonneg.mpr hsum
  have hrestq : (0 : ℚ) ≤ 1 - ∑ a, r a := by exact_mod_cast hrest
  have hrest_le : 1 - ∑ a, (r a : ℝ) ≤ (Fintype.card A : ℝ) * δ := by
    calc
      1 - ∑ a, (r a : ℝ) = ∑ a, (p.mass a - (r a : ℝ)) := by
        rw [Finset.sum_sub_distrib, p.total]
      _ ≤ ∑ _a : A, δ := by
        apply Finset.sum_le_sum
        intro a _
        have h := (abs_lt.mp (hrclose a)).1
        linarith
      _ = (Fintype.card A : ℝ) * δ := by simp
  let q : RationalLaw A :=
    { mass := fun a => r a + if a = a₀ then 1 - ∑ b, r b else 0
      nonneg := by
        intro a
        apply add_nonneg (hrnonneg a)
        split_ifs
        · exact hrestq
        · exact le_rfl
      total := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
        ring }
  refine ⟨q, ?_, ?_⟩
  · intro a
    by_cases ha : a = a₀
    · subst a
      have hrpos : 0 < r a₀ :=
        lt_of_le_of_ne (hrnonneg a₀) (Ne.symm (fun hz => (ne_of_gt ha₀) ((hrzero a₀).mp hz)))
      have hqpos : 0 < q.mass a₀ := by
        dsimp [q]
        simp only [ite_true, if_true]
        linarith
      exact iff_of_false (ne_of_gt hqpos) (ne_of_gt ha₀)
    · simpa only [q, ite_eq_right ha, add_zero] using hrzero a
  · intro a
    by_cases ha : a = a₀
    · have hqcast : (q.mass a : ℝ) =
          (r a : ℝ) + (1 - ∑ b, (r b : ℝ)) := by
        simp [q, ha]
      rw [hqcast]
      have habs : |(r a : ℝ) + (1 - ∑ b, (r b : ℝ)) - p.mass a| ≤
          |(r a : ℝ) - p.mass a| + (1 - ∑ b, (r b : ℝ)) := by
        calc
          _ = |((r a : ℝ) - p.mass a) + (1 - ∑ b, (r b : ℝ))| := by
            congr 1
            ring
          _ ≤ |(r a : ℝ) - p.mass a| + |1 - ∑ b, (r b : ℝ)| := abs_add_le _ _
          _ = _ := by rw [abs_of_nonneg hrest]
      have hclose := hrclose a
      nlinarith
    · simpa only [q, ite_eq_right ha, add_zero] using
        lt_of_lt_of_le (hrclose a) hδle

end FiniteLaw

end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Tensor_ComplexFactorialLogBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

namespace MatrixMultiplication.Foundation

open Filter
open scoped Topology

theorem factorialLogRemainder_stirling (n : ℕ) :
    factorialLogRemainder n =
      Real.log (Stirling.stirlingSeq n) + (1 / 2 : ℝ) * Real.log (2 * n) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Stirling.log_stirlingSeq_formula (n + 1)
    rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
    unfold factorialLogRemainder
    linarith

theorem tendsto_factorialLogRemainder_div :
    Tendsto (fun n : ℕ => factorialLogRemainder n / (n : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hstirling :
      Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ))
        atTop (𝓝 0) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop hnat
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have hconstant : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hsum : Tendsto
      (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ) +
        (1 / 2 : ℝ) * (Real.log 2 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hstirling.add ((hconstant.add hlog).const_mul (1 / 2 : ℝ))
  apply hsum.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  rw [factorialLogRemainder_stirling,
    Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hn)]
  ring

theorem tendsto_factorialLogRemainder_mul_div (c : ℕ) :
    Tendsto (fun t : ℕ => factorialLogRemainder (t * c) / (t : ℝ))
      atTop (𝓝 0) := by
  by_cases hc : c = 0
  · subst c
    simp
  have hmul : Tendsto (fun t : ℕ => t * c) atTop atTop :=
    tendsto_id.atTop_mul_const' (Nat.pos_of_ne_zero hc)
  have hscaled : Tendsto
      (fun t : ℕ => factorialLogRemainder (t * c) / (t * c : ℕ) * (c : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_factorialLogRemainder_div.comp hmul).mul_const (c : ℝ)
  apply hscaled.congr
  intro t
  by_cases ht : t = 0
  · simp [ht]
  rw [Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr hc, Nat.cast_ne_zero.mpr ht]

end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexTypeEntropy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

namespace MatrixMultiplication.Foundation

open Filter
open scoped BigOperators Topology

variable {A : Type*} [Fintype A]

theorem log_multinomial (counts : A → ℕ) :
    Real.log (Nat.multinomial Finset.univ counts : ℝ) =
      Real.log (Nat.factorial (∑ a, counts a) : ℝ) -
        ∑ a, Real.log (Nat.factorial (counts a) : ℝ) := by
  have hspec :
      (∏ a, (Nat.factorial (counts a) : ℝ)) *
          (Nat.multinomial Finset.univ counts : ℝ) =
        (Nat.factorial (∑ a, counts a) : ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ counts
  have hprod : (∏ a, (Nat.factorial (counts a) : ℝ)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => by positivity)
  have hmulti : (Nat.multinomial Finset.univ counts : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.multinomial_pos Finset.univ counts))
  have hlog := congrArg Real.log hspec
  rw [Real.log_mul hprod hmulti,
    Real.log_prod (s := Finset.univ) (f := fun a => (Nat.factorial (counts a) : ℝ))
      (fun a _ => by positivity)] at hlog
  linarith

private theorem entropyTerm_div_scalar (x y : ℝ) :
    entropyTerm (x / y) = entropyTerm x / y + (x / y) * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [entropyTerm, Real.log_div hx hy]
  unfold entropyTerm
  ring

theorem finiteEntropy_nat_normalize (counts : A → ℕ)
    (hD : 0 < ∑ a, counts a) :
    finiteEntropy (fun a => (counts a : ℝ) / (∑ a, counts a : ℕ)) =
      Real.log (∑ a, counts a : ℕ) -
        (∑ a, (counts a : ℝ) * Real.log (counts a : ℝ)) /
          (∑ a, counts a : ℕ) := by
  have hD' : ((∑ a, counts a : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hD)
  unfold finiteEntropy
  simp only [entropyTerm_div_scalar]
  simp only [entropyTerm, neg_mul,
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_neg_distrib]
  rw [← Nat.cast_sum, div_self hD']
  ring

theorem log_multinomial_eq_main_add_remainder (counts : A → ℕ) :
    Real.log (Nat.multinomial Finset.univ counts : ℝ) =
      (∑ a, counts a : ℕ) * Real.log (∑ a, counts a : ℕ) -
        (∑ a, (counts a : ℝ) * Real.log (counts a : ℝ)) +
        factorialLogRemainder (∑ a, counts a) -
        ∑ a, factorialLogRemainder (counts a) := by
  rw [log_multinomial]
  unfold factorialLogRemainder
  simp only [Finset.sum_sub_distrib, ← Nat.cast_sum]
  ring

private theorem mul_log_mul (x y : ℝ) :
    (x * y) * Real.log (x * y) =
      (x * Real.log x) * y + x * (y * Real.log y) := by
  calc
    (x * y) * Real.log (x * y) = -entropyTerm (x * y) := by
      simp [entropyTerm]
    _ = -(y * entropyTerm x + x * entropyTerm y) := by
      rw [entropyTerm_mul]
    _ = (x * Real.log x) * y + x * (y * Real.log y) := by
      unfold entropyTerm
      ring

theorem log_multinomial_mul_eq (counts : A → ℕ) (t : ℕ) :
    Real.log (Nat.multinomial Finset.univ (fun a => t * counts a) : ℝ) =
      (t : ℝ) *
          ((∑ a, counts a : ℕ) * Real.log (∑ a, counts a : ℕ) -
            ∑ a, (counts a : ℝ) * Real.log (counts a : ℝ)) +
        factorialLogRemainder (t * ∑ a, counts a) -
        ∑ a, factorialLogRemainder (t * counts a) := by
  have hsum : (∑ a, t * counts a) = t * ∑ a, counts a :=
    (Finset.mul_sum Finset.univ counts t).symm
  have hlogs :
      (∑ a, ((t : ℝ) * counts a) * Real.log ((t : ℝ) * counts a)) =
        ((t : ℝ) * Real.log t) * (∑ a, counts a : ℕ) +
          (t : ℝ) * ∑ a, (counts a : ℝ) * Real.log (counts a : ℝ) := by
    simp only [mul_log_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Nat.cast_sum]
  rw [log_multinomial_eq_main_add_remainder, hsum]
  simp only [Nat.cast_mul]
  rw [mul_log_mul, hlogs]
  ring

theorem tendsto_log_multinomial_mul (counts : A → ℕ)
    (hD : 0 < ∑ a, counts a) :
    Tendsto
      (fun t : ℕ =>
        Real.log (Nat.multinomial Finset.univ (fun a => t * counts a) : ℝ) /
          ((t : ℝ) * (∑ a, counts a : ℕ)))
      atTop
      (𝓝 (finiteEntropy (fun a => (counts a : ℝ) / (∑ a, counts a : ℕ)))) := by
  have hD' : ((∑ a, counts a : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hD)
  have hsum :
      Tendsto (fun t : ℕ => ∑ a, factorialLogRemainder (t * counts a) / (t : ℝ))
        atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun a _ => tendsto_factorialLogRemainder_mul_div (counts a))
  have herror : Tendsto
      (fun t : ℕ =>
        (factorialLogRemainder (t * ∑ a, counts a) / (t : ℝ) -
          ∑ a, factorialLogRemainder (t * counts a) / (t : ℝ)) /
            (∑ a, counts a : ℕ)) atTop (𝓝 0) := by
    simpa using ((tendsto_factorialLogRemainder_mul_div (∑ a, counts a)).sub
      hsum).div_const (∑ a, counts a : ℕ)
  have hlimit : Tendsto
      (fun t : ℕ =>
        finiteEntropy (fun a => (counts a : ℝ) / (∑ a, counts a : ℕ)) +
          (factorialLogRemainder (t * ∑ a, counts a) / (t : ℝ) -
            ∑ a, factorialLogRemainder (t * counts a) / (t : ℝ)) /
              (∑ a, counts a : ℕ))
      atTop
      (𝓝 (finiteEntropy (fun a => (counts a : ℝ) / (∑ a, counts a : ℕ)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add herror
  apply hlimit.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with t ht
  rw [log_multinomial_mul_eq, finiteEntropy_nat_normalize counts hD,
    ← Finset.sum_div]
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  field_simp [ht', hD']
  ring

theorem tendsto_log_exactWords_card_mul [DecidableEq A] (counts : A → ℕ)
    (hD : 0 < ∑ a, counts a) :
    Tendsto
      (fun t : ℕ => Real.log (Fintype.card (ExactWords (fun a => t * counts a)) : ℝ) /
        ((t : ℝ) * (∑ a, counts a : ℕ)))
      atTop
      (𝓝 (finiteEntropy (fun a => (counts a : ℝ) / (∑ a, counts a : ℕ)))) := by
  simpa only [exactWords_card] using tendsto_log_multinomial_mul counts hD

namespace RationalLaw

theorem exists_exactWords_entropy_limit [DecidableEq A] (p : RationalLaw A) :
    ∃ counts : A → ℕ, 0 < ∑ a, counts a ∧
      (∀ a, (counts a : ℝ) / (∑ a, counts a : ℕ) = p.toFiniteLaw.mass a) ∧
      Tendsto
        (fun t : ℕ => Real.log (Fintype.card (ExactWords (fun a => t * counts a)) : ℝ) /
          ((t : ℝ) * (∑ a, counts a : ℕ)))
        atTop (𝓝 (finiteEntropy p.toFiniteLaw.mass)) := by
  obtain ⟨counts, hD, hmass⟩ := p.exists_type_representation
  refine ⟨counts, hD, hmass, ?_⟩
  have hfun : (fun a => (counts a : ℝ) / (∑ a, counts a : ℕ)) =
      p.toFiniteLaw.mass := funext hmass
  rw [← hfun]
  exact tendsto_log_exactWords_card_mul counts hD

end RationalLaw

end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexHierarchyTypeCounting
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.labelRecordZero_subsingleton
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

noncomputable section

namespace MatrixMultiplication.Foundation

open scoped BigOperators

universe u v

theorem pushforwardCounts_sum {A B : Type*} [Fintype A] [Fintype B]
    (counts : A → ℕ) (label : A → B) :
    (∑ b, pushforwardCounts counts label b) = ∑ a, counts a := by
  classical
  unfold pushforwardCounts
  rw [Finset.sum_comm]
  simp

namespace LabelHierarchyCounts

variable {Label : ℕ → Type u} [∀ n, Fintype (Label n)]

theorem multinomial_succ (counts : ∀ n, LabelRecord Label n → ℕ) (n : ℕ)
    (compatible : ∀ r, counts n r = ∑ s : Label n, counts (n + 1) (r, s)) :
    Nat.multinomial Finset.univ (counts (n + 1)) =
      Nat.multinomial Finset.univ (counts n) * refinementCount counts n := by
  classical
  have hrows : (fun r => ∑ s : Label n, counts (n + 1) (r, s)) = counts n :=
    funext fun r => (compatible r).symm
  exact (multinomial_prod_counts
    (A := LabelRecord Label n) (B := Label n) (counts (n + 1))).trans
      (congrArg (fun rows : LabelRecord Label n → ℕ =>
        Nat.multinomial Finset.univ rows * refinementCount counts n) hrows)

end LabelHierarchyCounts
end MatrixMultiplication.Foundation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexHierarchySeparationRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.labelRecordZero_subsingleton
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.Foundation

open Filter
open scoped BigOperators Topology

namespace HierarchySeparationRates

universe u v w

theorem tendsto_log_multinomial_mul_div_repetition {B : Type*} [Fintype B]
    (counts : B → ℕ) :
    Tendsto
      (fun t : ℕ =>
        Real.log (Nat.multinomial Finset.univ (fun b => t * counts b) : ℝ) / (t : ℝ))
      atTop (𝓝 (populationEntropyRate counts)) := by
  by_cases hD : 0 < ∑ b, counts b
  · have hD' : ((∑ b, counts b : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
    have h := (tendsto_log_multinomial_mul counts hD).const_mul
      ((∑ b, counts b : ℕ) : ℝ)
    apply h.congr
    intro t
    by_cases ht : t = 0
    · simp [ht]
    have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
    change ((∑ b, counts b : ℕ) : ℝ) *
        (Real.log (Nat.multinomial Finset.univ (fun b => t * counts b) : ℝ) /
          ((t : ℝ) * (∑ b, counts b : ℕ))) = _
    field_simp [hD', ht']
  · have hz : (∑ b, counts b) = 0 := Nat.eq_zero_of_not_pos hD
    have hc (b : B) : counts b = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc
        counts b ≤ ∑ c, counts c :=
          Finset.single_le_sum (fun c _ => Nat.zero_le _) (Finset.mem_univ b)
        _ = 0 := hz
    simp only [populationEntropyRate, hz, Nat.cast_zero, zero_mul]
    simp [Nat.multinomial, hc]

section FinitePools

variable {I : Type u} [Fintype I] {Alphabet : I → Type v}
  [∀ i, Fintype (Alphabet i)]

omit [Fintype I] in
theorem poolTypeCount_pos (counts : ∀ i, Alphabet i → ℕ) (i : I) (t : ℕ) :
    0 < poolTypeCount counts i t := Nat.multinomial_pos _ _

omit [Fintype I] in
theorem tendsto_log_poolTypeCount_div (counts : ∀ i, Alphabet i → ℕ) (i : I) :
    Tendsto (fun t : ℕ => Real.log (poolTypeCount counts i t : ℝ) / (t : ℝ))
      atTop (𝓝 (populationEntropyRate (counts i))) :=
  tendsto_log_multinomial_mul_div_repetition (counts i)

theorem tendsto_log_pairingProduct_div (counts : ∀ i, Alphabet i → ℕ) :
    Tendsto (fun t : ℕ => Real.log (pairingProduct counts t : ℝ) / (t : ℝ))
      atTop (𝓝 (poolEntropyTotal counts)) := by
  exact Separation.tendsto_log_nat_prod_div_nat Finset.univ
    (fun i _ t => poolTypeCount_pos counts i t)
    (fun i _ => tendsto_log_poolTypeCount_div counts i)

end FinitePools

section SourceHierarchy

variable {A : Type u} [Fintype A] {Label : ℕ → Type v}
  [∀ n, Fintype (Label n)]

theorem pushforwardCounts_mul {B : Type*} (counts : A → ℕ) (label : A → B)
    (t : ℕ) (b : B) :
    pushforwardCounts (fun a => t * counts a) label b =
      t * pushforwardCounts counts label b := by
  classical
  unfold pushforwardCounts
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : label a = b <;> simp [h]

omit [∀ n, Fintype (Label n)] in
theorem sourcePrefixCounts_mul (counts : A → ℕ) (labels : ∀ n, A → Label n)
    (t n : ℕ) (r : LabelRecord Label n) :
    LabelHierarchyCounts.sourcePrefixCounts (fun a => t * counts a) labels n r =
      t * LabelHierarchyCounts.sourcePrefixCounts counts labels n r :=
  pushforwardCounts_mul counts (labelRecordOf labels n) t r

end SourceHierarchy

end HierarchySeparationRates
end MatrixMultiplication.Foundation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexStageHierarchyResources
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.labelRecordZero_subsingleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

noncomputable section

namespace MatrixMultiplication.Foundation.StageHierarchyResources

open Filter HierarchySeparationRates LabelHierarchyCounts
open scoped BigOperators Topology

universe u v

variable {A : Type u} [Fintype A] {Label : ℕ → Type v}
  [∀ n, Fintype (Label n)]

local instance (priority := low) instDecidableEq_solutions_r44e3fd_1 {B : Type*} : DecidableEq B := Classical.decEq B
theorem stageRefinementCount_eq_nodeProduct (counts : A → ℕ)
    (labels : ∀ n, A → Label n) (n t : ℕ) :
    stageRefinementCount counts labels n t = pairingProduct (stageNodeCounts counts labels n) t := by
  unfold stageRefinementCount refinementCount pairingProduct
  apply Finset.prod_congr rfl
  intro r hr
  change Nat.multinomial Finset.univ
      (fun s : Label n => sourcePrefixCounts (fun a => t * counts a) labels (n + 1) (r, s)) =
    Nat.multinomial Finset.univ
      (fun s : Label n => t * sourcePrefixCounts counts labels (n + 1) (r, s))
  apply Nat.multinomial_congr
  intro s hs
  exact sourcePrefixCounts_mul counts labels t (n + 1) (r, s)

theorem stageRefinementCount_pos (counts : A → ℕ) (labels : ∀ n, A → Label n)
    (n t : ℕ) : 0 < stageRefinementCount counts labels n t := by
  unfold stageRefinementCount refinementCount
  exact Finset.prod_pos (fun r _ => Nat.multinomial_pos _ _)

theorem tendsto_log_stageRefinementCount_div (counts : A → ℕ)
    (labels : ∀ n, A → Label n) (n : ℕ) :
    Tendsto (fun t : ℕ => Real.log (stageRefinementCount counts labels n t : ℝ) / (t : ℝ))
      atTop (𝓝 (stageEntropyRate counts labels n)) := by
  simpa only [stageRefinementCount_eq_nodeProduct, stageEntropyRate] using
    tendsto_log_pairingProduct_div (stageNodeCounts counts labels n)

end MatrixMultiplication.Foundation.StageHierarchyResources

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ConditionalContinuity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.labelRecordZero_subsingleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.ConditionalLabels

open MatrixMultiplication.Foundation Filter
open scoped BigOperators Topology Classical

universe u v w
variable {A : Type u} [Fintype A] {Label : ℕ → Type v}
  [∀ n, Fintype (Label n)]

theorem refinementEntropy_eq_prefix_difference (p : FiniteLaw A)
    (labels : ∀ n, A → Label n) (depth n : ℕ) (hn : n < depth) :
    (FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy n =
      finiteEntropy (p.map (labelRecordOf labels (n + 1))).mass -
        finiteEntropy (p.map (labelRecordOf labels n)).mass := by
  have h := (FiniteLabelHierarchy.ofLawLabels p labels depth).prefixLaw_entropy_succ
    n (Nat.succ_le_of_lt hn)
  rw [FiniteLabelHierarchy.ofLawLabels_prefixLaw_mass,
    FiniteLabelHierarchy.ofLawLabels_prefixLaw_mass] at h
  linarith

theorem tendsto_map_entropy {J : Type w} {filter : Filter J}
    {p : J → FiniteLaw A} {q : FiniteLaw A}
    (mass : ∀ a, Tendsto (fun j => (p j).mass a) filter (𝓝 (q.mass a)))
    {B : Type*} [Fintype B] (label : A → B) :
    Tendsto (fun j => finiteEntropy ((p j).map label).mass) filter
      (𝓝 (finiteEntropy (q.map label).mass)) := by
  apply FiniteLaw.entropy_tendsto
  intro b
  simp only [FiniteLaw.map_mass]
  apply tendsto_finsetSum
  intro a _
  by_cases h : label a = b
  · simpa only [h, ite_true, if_true] using mass a
  · simp only [h, ite_false, if_false]
    exact tendsto_const_nhds

theorem exists_rational_law_sequence (p : FiniteLaw A) :
    ∃ q : ℕ → RationalLaw A,
      ∀ a, Tendsto (fun n => (q n).toFiniteLaw.mass a) atTop (𝓝 (p.mass a)) := by
  have hexists (n : ℕ) := p.exists_rational_approximation
    (1 / ((n : ℝ) + 1)) (by positivity)
  choose q _support close using hexists
  refine ⟨q, fun a => ?_⟩
  have hdifference : Tendsto
      (fun n => (q n).toFiniteLaw.mass a - p.mass a) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    simpa only [Real.norm_eq_abs, RationalLaw.toFiniteLaw_mass] using (close n a).le
  simpa only [sub_add_cancel, zero_add] using hdifference.add_const (p.mass a)

end MatrixMultiplication.ConditionalLabels

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ConditionalRateBridge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.labelRecordZero_subsingleton
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.appendCode_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.appendPrefix_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.decodedFine_eq_geometryDecode _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.encodeSourceWord_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.finePrefix_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.mem_conditionalFinset _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.oldPrefix_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.rootPrefixWord_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.sourcePrefixEquiv_apply_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.sourcePrefixEquiv_symm_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.sourceSymbol_encodeSourceWord _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.sourceSymbol_record _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.ConditionalLabels

open MatrixMultiplication.Foundation Filter StageHierarchyResources HierarchySeparationRates
open LabelHierarchyCounts
open scoped BigOperators Topology Classical

universe u v
variable {A : Type u} [Fintype A] {Label : ℕ → Type v}
  [∀ n, Fintype (Label n)]

theorem normalized_prefix_mass (counts : A → ℕ) (p : FiniteLaw A)
    (mass : ∀ a, p.mass a = (counts a : ℝ) / (∑ b, counts b : ℕ))
    (labels : ∀ n, A → Label n) (n : ℕ) (r : LabelRecord Label n) :
    (p.map (labelRecordOf labels n)).mass r =
      (sourcePrefixCounts counts labels n r : ℝ) / (∑ a, counts a : ℕ) := by
  simp only [FiniteLaw.map_mass, mass, sourcePrefixCounts, pushforwardCounts,
    Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : labelRecordOf labels n a = r <;> simp [h]

theorem tendsto_log_prefix_multinomial (counts : A → ℕ)
    (hD : 0 < ∑ a, counts a) (p : FiniteLaw A)
    (mass : ∀ a, p.mass a = (counts a : ℝ) / (∑ b, counts b : ℕ))
    (labels : ∀ n, A → Label n) (n : ℕ) :
    Tendsto (fun t : ℕ => Real.log
      (Nat.multinomial Finset.univ
        (sourcePrefixCounts (fun a => t * counts a) labels n) : ℝ) /
        ((t : ℝ) * (∑ a, counts a : ℕ))) atTop
      (𝓝 (finiteEntropy (p.map (labelRecordOf labels n)).mass)) := by
  have hsum : (∑ r, sourcePrefixCounts counts labels n r) = ∑ a, counts a :=
    pushforwardCounts_sum counts (labelRecordOf labels n)
  have hpositive : 0 < ∑ r, sourcePrefixCounts counts labels n r := by rwa [hsum]
  have hmass : (fun r => (sourcePrefixCounts counts labels n r : ℝ) /
      (∑ r, sourcePrefixCounts counts labels n r : ℕ)) =
      (p.map (labelRecordOf labels n)).mass := by
    funext r
    rw [hsum]
    exact (normalized_prefix_mass counts p mass labels n r).symm
  have h := tendsto_log_multinomial_mul (sourcePrefixCounts counts labels n) hpositive
  rw [hmass, hsum] at h
  have hscale (t : ℕ) : sourcePrefixCounts (fun a => t * counts a) labels n =
      (fun r => t * sourcePrefixCounts counts labels n r) :=
    funext (sourcePrefixCounts_mul counts labels t n)
  simpa only [hscale] using h

theorem stageEntropyRate_div_eq_refinementEntropy (counts : A → ℕ)
    (hD : 0 < ∑ a, counts a) (p : FiniteLaw A)
    (mass : ∀ a, p.mass a = (counts a : ℝ) / (∑ b, counts b : ℕ))
    (labels : ∀ n, A → Label n) (depth n : ℕ) (hn : n < depth) :
    stageEntropyRate counts labels n / (∑ a, counts a : ℕ) =
      (FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy n := by
  have hstage := (tendsto_log_stageRefinementCount_div counts labels n).div_const
    ((∑ a, counts a : ℕ) : ℝ)
  simp only [div_div] at hstage
  have hcoarse := tendsto_log_prefix_multinomial counts hD p mass labels n
  have hfine := tendsto_log_prefix_multinomial counts hD p mass labels (n + 1)
  have heq : finiteEntropy (p.map (labelRecordOf labels (n + 1))).mass =
      finiteEntropy (p.map (labelRecordOf labels n)).mass +
        stageEntropyRate counts labels n / (∑ a, counts a : ℕ) := by
    apply tendsto_nhds_unique hfine
    apply (hcoarse.add hstage).congr
    intro t
    rw [multinomial_succ (sourcePrefixCounts (fun a => t * counts a) labels) n
      (sourcePrefixCounts_compatible (fun a => t * counts a) labels n)]
    have hcoarse_pos : 0 < Nat.multinomial Finset.univ
        (sourcePrefixCounts (fun a => t * counts a) labels n) := Nat.multinomial_pos _ _
    have hrefinement_pos : 0 <
        refinementCount (sourcePrefixCounts (fun a => t * counts a) labels) n :=
      stageRefinementCount_pos counts labels n t
    rw [Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcoarse_pos))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrefinement_pos)), add_div]
    rfl
  have hchain := (FiniteLabelHierarchy.ofLawLabels p labels depth).prefixLaw_entropy_succ
    n (Nat.succ_le_of_lt hn)
  rw [FiniteLabelHierarchy.ofLawLabels_prefixLaw_mass,
    FiniteLabelHierarchy.ofLawLabels_prefixLaw_mass] at hchain
  linarith

theorem stageEntropyRate_div_eq_normalizedCountLaw_refinementEntropy
    (counts : A → ℕ) (hD : 0 < ∑ a, counts a)
    (labels : ∀ n, A → Label n) (depth n : ℕ) (hn : n < depth) :
    stageEntropyRate counts labels n / (∑ a, counts a : ℕ) =
      (FiniteLabelHierarchy.ofLawLabels (normalizedCountLaw counts hD)
        labels depth).refinementEntropy n :=
  stageEntropyRate_div_eq_refinementEntropy counts hD (normalizedCountLaw counts hD)
    (fun _ => rfl) labels depth n hn

end MatrixMultiplication.ConditionalLabels

end

end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Terminals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The terminal law of a folded pair of differences -/

namespace OAI.Computability.MultitapeWeakETH

open scoped BigOperators

theorem foldedTerminal_val {q N b : ℕ} [NeZero N] [NeZero b] (s : ℕ) (j : Fin (q*(N*b))) :
    (foldedTerminal s j).val = (s+j.val)/b % N := by
  change ((j.val%(N*b) + s%(N*b)) % (N*b)) / b = _
  rw [← Nat.add_mod,Nat.mod_mul_left_div_self,Nat.add_comm]

private theorem expect_product {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← Finset.expect_product']; simp

theorem foldedTerminal_uniform {q N b : ℕ} [NeZero N] [NeZero b] [NeZero q]
    (s : ℕ) (f : Fin N → ℝ) : (𝔼 j : Fin (q*(N*b)), f (foldedTerminal s j)) = 𝔼 i, f i := by
  let get (r : Fin (N*b)) := f (finProdFinEquiv.symm r).1
  have periods := Fintype.expect_equiv (finProdFinEquiv : Fin q × Fin (N*b) ≃ _)
    (fun p => get (p.2+Fin.ofNat (N*b) s)) (fun j => f (foldedTerminal s j))
    (fun p => by simp only [foldedTerminal,Equiv.symm_apply_apply]; rfl)
  rw [← periods,expect_product]
  simp only [Fintype.expect_const]
  have rotation := Fintype.expect_equiv (Equiv.addRight (Fin.ofNat (N*b) s))
    (fun r => get (r+Fin.ofNat (N*b) s)) get
    (fun _ => rfl)
  rw [rotation]
  have blocks := Fintype.expect_equiv (finProdFinEquiv : Fin N × Fin b ≃ _)
    (fun p => f p.1) get (fun p => by simp only [get,Equiv.symm_apply_apply])
  rw [← blocks,expect_product]
  simp only [Fintype.expect_const]

/-- The law is uniform on independent ordered terminals even when the
offset and the positive number of periods depend on the selected shift. -/
theorem terminal_pair_law {N b : ℕ} [NeZero N] [NeZero b] (q s : Fin N → ℕ)
    (positive : ∀ t, 0 < q t) (cost : Fin N → Fin N → ℝ) :
    (𝔼 t, 𝔼 j : Fin (q t*(N*b)), cost (foldedTerminal (s t) j) (foldedTerminal (s t) j + t)) =
      𝔼 i, 𝔼 j, cost i j := by
  have each (t : Fin N) :
      (𝔼 j : Fin (q t*(N*b)), cost (foldedTerminal (s t) j) (foldedTerminal (s t) j+t)) =
        𝔼 i, cost i (i+t) := by
    let : NeZero (q t) := ⟨(positive t).ne'⟩
    exact foldedTerminal_uniform (s t) (fun i => cost i (i+t))
  simp_rw [each]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun i _ =>
    Fintype.expect_equiv (Equiv.addLeft i) (fun t => cost i (i+t)) (cost i) (fun _ => rfl))

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Balance
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Averaging the paired-terminal demand over all shifts -/

namespace OAI.Computability.MultitapeWeakETH

open Finset
open scoped BigOperators

/-- Transfer the paired entropy inequality to the common supply. The lengths
depend on the shift, and the distance error is charged against the independent
uniform terminal-pair law only after averaging. -/
theorem supply_from_entropy {N b n : ℕ} [NeZero N] [NeZero b] (periods offset : Fin N → ℕ)
    (positive : ∀ t, 0 < periods t) (length : ∀ t, periods t*(N*b) ≤ n)
    (d : Fin N → Fin N → ℝ) (rates : (t : Fin N) → Fin (periods t*(N*b)) → ℝ)
    (range : ∀ t j, 0 ≤ rates t j ∧ rates t j ≤ 1)
    (logDensity advice : Fin N → ℝ) (S margin : ℝ)
    (source : ∀ t, (periods t*(N*b):ℕ)+logDensity t ≤ ∑ j, rates t j)
    (retention : ∀ t, margin ≤ (periods t*(N*b):ℕ)+logDensity t-advice t)
    (paired : ∀ t, (∑ j, rates t j * d (foldedTerminal (offset t) j)
      (foldedTerminal (offset t) j+t)) ≤ S+advice t) :
    margin - (n:ℝ)*(𝔼 i, 𝔼 j, |d i j-1|) ≤ S := by
  let len (t) := periods t*(N*b)
  let cost (t : Fin N) (j : Fin (len t)) :=
    d (foldedTerminal (offset t) j) (foldedTerminal (offset t) j+t)
  have perShift (t : Fin N) : margin-S ≤ (n:ℝ)*(𝔼 j : Fin (len t), |cost t j-1|) := by
    have demand : (∑ j, rates t j) - (∑ j, rates t j * cost t j) ≤ ∑ j, |cost t j-1| := by
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (neg_le_abs (cost t j-1)) (range t j).1
      have hh := mul_le_mul_of_nonneg_right (range t j).2 (abs_nonneg (cost t j-1))
      linarith only [h,hh]
    have lpos : 0 < len t := Nat.mul_pos (positive t) (Nat.mul_pos (NeZero.pos N) (NeZero.pos b))
    have scale : (∑ j, |cost t j-1|) = (len t:ℝ)*(𝔼 j, |cost t j-1|) := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr lpos.ne')]
    have hlen := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (length t))
      (expect_nonneg (s := univ) (fun j _ => abs_nonneg (cost t j-1)))
    have price : (∑ j, rates t j*cost t j) ≤ S+advice t := paired t
    rw [scale] at demand
    linarith only [demand,price,source t,retention t,hlen]
  have avg := expect_le_expect (s := univ) (fun t _ => perShift t)
  rw [Fintype.expect_const,← mul_expect] at avg
  have law := terminal_pair_law (b := b) periods offset positive (fun i j => |d i j-1|)
  change (𝔼 t, 𝔼 j, |cost t j-1|) = _ at law
  rw [law] at avg
  linarith

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Relations
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous support realization (Lemma 2.1)

For one external setting, evaluation at the indicator tables of one witness
isolates its contribution. The product of the resulting nonzero polynomials
then admits a single specialization over any infinite field.
-/

namespace OAI.Computability.MultitapeWeakETH

theorem realize_relations {K V S E : Type*} [Field K] [Infinite K]
    [Fintype V] [Fintype S] [Fintype E] {Local : V → Type*}
    (view : E → S → (v : V) → Local v) (separates : ∀ e, Function.Injective (view e))
    (allow : (v : V) → Local v → Prop) :
    ∃ table : (v : V) → Local v → K,
      ∀ e, (∑ s, ∏ v, table v (view e s v)) ≠ 0 ↔ ∃ s, ∀ v, allow v (view e s v) := by
  classical
  let P := MvPolynomial (Sigma Local) K
  let entry (v : V) (u : Local v) : P := if allow v u then MvPolynomial.X ⟨v,u⟩ else 0
  let coeff (e : E) : P := ∑ s, ∏ v, entry v (view e s v)
  let good := Finset.univ.filter (fun e => ∃ s, ∀ v, allow v (view e s v))
  have vanish (e : E) (h : e ∉ good) : coeff e = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have : ¬ ∀ v, allow v (view e s v) := fun hs =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs⟩)
    obtain ⟨v,hv⟩ := not_forall.mp this
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [entry,hv])
  have nonzero (e : E) (he : e ∈ good) : coeff e ≠ 0 := by
    obtain ⟨witness,hw⟩ := (Finset.mem_filter.mp he).2
    let pin (u : Sigma Local) : K := if u.2 = view e witness u.1 then 1 else 0
    have isolates : MvPolynomial.eval pin (coeff e) = 1 := by
      simp only [coeff,map_sum,map_prod]
      rw [Finset.sum_eq_single witness]
      · apply Finset.prod_eq_one
        intro v _
        simp [entry,hw,pin]
      · intro other _ different
        have mismatch : ¬ ∀ v, view e other v = view e witness v :=
          fun same => different (separates e (funext same))
        obtain ⟨v,hv⟩ := not_forall.mp mismatch
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        by_cases allowed : allow v (view e other v) <;> simp [entry,allowed,pin,hv]
      · simp
    intro zero
    simp [zero] at isolates
  have prodNZ := Finset.prod_ne_zero_iff.mpr nonzero
  have existsEval : ∃ f : Sigma Local → K, MvPolynomial.eval f (∏ e ∈ good, coeff e) ≠ 0 := by
    by_contra! allZero
    exact prodNZ (MvPolynomial.funext fun f => by simpa using allZero f)
  obtain ⟨f,hf⟩ := existsEval
  rw [map_prod,Finset.prod_ne_zero_iff] at hf
  refine ⟨fun v u => MvPolynomial.eval f (entry v u), fun e => ?_⟩
  change (∑ s, ∏ v, MvPolynomial.eval f (entry v (view e s v))) ≠ 0 ↔ _
  simp_rw [← map_prod, ← map_sum]
  change MvPolynomial.eval f (coeff e) ≠ 0 ↔ _
  by_cases he : e ∈ good
  · exact iff_of_true (hf e he) (Finset.mem_filter.mp he).2
  · rw [vanish e he, map_zero]
    simp_all [good]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Machine
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Timely approximate multiplication on a fixed multitape machine -/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication

attribute [instance] Machine.choiceFintype Machine.choiceNonempty

theorem fix_private_coins (M : Machine) (n T : ℕ) (law : CoinLaw M T) :
    ∃ seed, success M n T law ≤ accurateDensity M n T seed := by
  classical
  obtain ⟨seed, _, hmax⟩ := Finset.exists_max_image Finset.univ (accurateDensity M n T)
    Finset.univ_nonempty
  refine ⟨seed, ?_⟩
  calc
    _ ≤ ∑ s, law.mass s * accurateDensity M n T seed :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hmax s (Finset.mem_univ _))
        (law.nonneg s)
    _ = _ := by rw [← Finset.sum_mul, law.total, one_mul]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Tables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite programmable relations and the outstanding table and trace bounds -/

namespace OAI.Computability.MultitapeWeakETH

/-- Slack for the loss of good rows when a coarse trace is chosen. -/
theorem trace_density_margin :
    11 / 1000 + entropyBits (1/100) / Real.sqrt 2 < (1 - 1 / Real.sqrt 2) / 4 := by
  have log100 : Real.log 100 ≤ 7 * Real.log 2 := by
    convert Real.log_le_log (by norm_num : (0 : ℝ) < 100)
      (by norm_num : (100 : ℝ) ≤ 2^7) using 1
    all_goals try with_reducible_and_instances rfl
    rw [Real.log_pow]; norm_num
  have small := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100/99)
  have ent : entropyBits (1/100) ≤ 17/200 := by
    unfold entropyBits Real.binEntropy
    norm_num only [show (1-(1/100:ℝ)) = 99/100 by norm_num,
      show ((1/100:ℝ))⁻¹ = 100 by norm_num, show ((99/100:ℝ))⁻¹ = 100/99 by norm_num]
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    linarith [Real.log_two_gt_d9]
  have hroot : (141 : ℝ)/100 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  nlinarith

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FieldTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Computability.MultitapeWeakETH.Network

variable {n b : ℕ} (G : Network n b)

theorem view_injective (ext : Word n × Word n) : Function.Injective (G.view ext) := by
  intro a b same
  funext e
  exact congrArg (fun views => (views (G.src e)).1 ⟨e,Or.inl rfl⟩) same

theorem exists_field_tables {K : Type*} [Field K] [Infinite K] (relation : G.Relation) :
    ∃ table : (v : Fin G.vertices) → G.View v → K, ∀ x z,
      G.contract table x z ≠ 0 ↔ G.Attains relation x z := by
  obtain ⟨table,ht⟩ := realize_relations (K := K) G.view G.view_injective
    (fun v localView => relation v localView.1 localView.2.1 localView.2.2)
  exact ⟨table, fun x z => ht (x,z)⟩

/-- Every singleton attainable support becomes a nonzero multiple of the
same basis vector, simultaneously over all inputs on the fixed graph. -/
theorem returns_of_unique {K : Type*} [Field K] [Infinite K] (relation : G.Relation) :
    ∃ table : (v : Fin G.vertices) → G.View v → K, ∀ x z, G.Attains relation x z →
      (∀ other, G.Attains relation x other → other = z) →
      ∃ c : K, c ≠ 0 ∧ ∀ out, G.contract table x out = if out = z then c else 0 := by
  obtain ⟨table,ht⟩ := G.exists_field_tables (K := K) relation
  refine ⟨table, fun x z hz unique => ⟨_,(ht x z).mpr hz,fun out => ?_⟩⟩
  by_cases eq : out = z
  · simp [eq]
  · simp only [eq, ↓reduceIte]
    by_contra nonzero
    exact eq (unique out ((ht x out).mp nonzero))

end OAI.Computability.MultitapeWeakETH.Network

namespace OAI.Computability.MultitapeWeakETH

theorem partialTableBound_of_field {K : Type*} [Field K] [Infinite K]
    (fieldBound : FieldTableBound K) : PartialTableBound := by
  classical
  intro D
  obtain ⟨c,hc,m₀,lower⟩ := fieldBound D
  refine ⟨c,hc,m₀,?_⟩
  intro n b hb hm G bounded relations densityBound
  choose tables repr using fun y => G.returns_of_unique (K := K) (relations y)
  apply lower n b hb hm G bounded tables
  apply densityBound.trans
  unfold density
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨out,att,unique,err⟩ := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,out,repr p.2 p.1 out att unique,err⟩

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common supply graph for the shifted four-column tables

The four original table factors at the same vertex are grouped at one site.
Their internal wires are independent. Each low-end block has a processor for
two subtractions. The borrow wire out of the last block returns to block zero
where its value is discarded and the input borrows are set to zero. This keeps a uniform pair of borrow ports even for a
one-block word. A folded edge carries two difference blocks to one terminal.
-/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open Finset
open scoped Classical
noncomputable section

variable {n b N : ℕ} (G : Network n b)

theorem site_count (hN : N ≤ n ⌈/⌉ b) : Fintype.card (Site G N) ≤ 3*G.vertices := by
  have hm := Fintype.card_le_of_embedding G.input
  simp only [Fintype.card_fin] at hm
  simp only [Site,Fintype.card_sum,Fintype.card_fin]
  omega

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FourCopyTensor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contraction of the independently weighted copies on one set of sites -/

namespace OAI.Computability.MultitapeWeakETH.Network

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section

variable {n b : ℕ} (G : Network n b)

variable {K R : Type} [Field K] [Fintype R]

theorem parallel_contraction (tables : R → (v : Fin G.vertices) → G.View v → K)
    (x : Word n) (out : R → Word n) :
    applyLocal (fun v => G.parallelMap tables v (fun i => x i.val)) (parallelSupply G K R).coeff
        (fun _ r i => out r i.val) = ∏ r, G.contract (tables r) x (out r) := by
  let _ : DecidableEq (R × Fin G.edges) := Classical.decEq _
  rw [applyLocal_wireNetwork]
  simp only [contract,Fintype.prod_sum]
  apply Fintype.sum_equiv (assignmentEquiv G)
  intro s
  unfold parallelMap
  rw [prod_comm]
  apply prod_congr rfl
  intro r _
  apply prod_congr rfl
  intro v _
  apply congrArg (tables r v)
  apply Prod.ext
  · funext edge
    dsimp only [view,edgeAssignment,assignmentEquiv]
    split <;> rfl
  · rfl

/-- Tensoring the four singleton good slices preserves their nonzero
scalar. The result holds for any finite set of copies, including repeats of
the same column and different good outputs in each copy. -/
theorem parallel_returns (hb : 0 < b)
    (tables : R → (v : Fin G.vertices) → G.View v → K) (x : Word n)
    (z : R → Word n) (c : R → K)
    (display : ∀ r w, G.contract (tables r) x w = if w = z r then c r else 0) :
    applyLocal (fun v => G.parallelMap tables v (fun i => x i.val)) (parallelSupply G K R).coeff =
      fun ext => if ext = (fun _ r i => z r i.val) then ∏ r, c r else 0 := by
  funext ext
  let w (r : R) := (G.terminalWords hb G.output).symm (fun v => ext v r)
  have parts (r : R) : (fun (v : Fin G.vertices) (i : G.localBits G.output v) => w r i.val) =
      fun v => ext v r := (G.terminalWords hb G.output).apply_symm_apply (fun v => ext v r)
  have recover : (fun (v : Fin G.vertices) r (i : G.localBits G.output v) => w r i.val) = ext :=
    funext fun v => funext fun r => congrFun (parts r) v
  rw [← recover,G.parallel_contraction]
  simp_rw [display]
  by_cases eq : w = z
  · simp [eq]
  · obtain ⟨r,ne⟩ := Function.ne_iff.mp eq
    rw [prod_eq_zero (mem_univ r) (ite_eq_right ne)]
    apply (ite_eq_right _).symm
    intro equal
    apply ne
    apply (G.terminalWords hb G.output).injective
    exact funext fun v => congrArg (fun f : (v : Fin G.vertices) → R → G.localBits G.output v → Bool =>
      f v r) equal

end
end OAI.Computability.MultitapeWeakETH.Network
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BlockSubtraction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.TapeWord.value_zeros _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Low-end block arithmetic for the folded difference processors

The verified VPVNP word-RAM subtraction scan emits the modular difference
least significant bit first. Splitting that scan at arbitrary block boundaries
passes just one Boolean borrow. The final partial block needs no padding.
-/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication VPVNP

theorem residueWord_reverse {n : ℕ} (a : Fin (2^n)) :
    (List.ofFn (residueWord n a)).reverse = BurstRAM.wordBits a := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse,List.length_ofFn,List.getElem_ofFn,BurstRAM.wordBits]
    apply congrArg (RAMSerialization.wordBits n a)
    apply Fin.ext
    simp only [Fin.revPerm_symm,Fin.revPerm_apply,Fin.val_rev]
    simp only [BurstRAM.length_wordBits] at hj
    omega

private theorem reverse_value (x : List Bool) : bitValue x.reverse = TapeWord.value x := by
  induction x with
  | nil => rfl
  | cons bit rest ih =>
    rw [List.reverse_cons]
    simp only [bitValue,List.foldl_append,List.foldl_cons,List.foldl_nil,TapeWord.value]
    unfold bitValue at ih
    omega

theorem residueWord_value {n : ℕ} (a : Fin (2^n)) : bitValue (List.ofFn (residueWord n a)) = a.val := by
  have h := reverse_value (List.ofFn (residueWord n a)).reverse
  rw [List.reverse_reverse,residueWord_reverse,TapeWord.value_wordBits] at h
  exact h

private theorem testBit_value (xs : List Bool) (i : ℕ) (h : i < xs.length) :
    (TapeWord.value xs).testBit i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    have hx : x.toNat < 2^1 := by cases x <;> decide
    rw [TapeWord.value,Nat.add_comm,← pow_one (2:ℕ),Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => cases x <;> rfl
    | succ i => simpa using ih i (by simpa using h)

theorem residueWord_digit {n : ℕ} (a : Fin (2^n)) (i : Fin n) :
    residueWord n a i = a.val.testBit (n-1-i.val) := by
  let w := List.ofFn (residueWord n a)
  have h : n-1-i.val < w.reverse.length := by simp [w]; omega
  have digit := testBit_value _ _ h
  have val : TapeWord.value w.reverse = a.val := by
    rw [show w.reverse = BurstRAM.wordBits a from residueWord_reverse a,TapeWord.value_wordBits]
  rw [val,List.getElem_reverse] at digit
  apply Eq.trans _ digit.symm
  simp only [w,List.length_ofFn,List.getElem_ofFn]
  apply congrArg (residueWord n a)
  apply Fin.ext
  simp only
  omega

theorem lowProduct_residueWord {n : ℕ} (x y : Fin (2^n)) :
    lowProduct (residueWord n x) (residueWord n y) = residueWord n (x*y) := by
  funext i
  have h : n-1-i.val < n := by omega
  simp [lowProduct,residueWord_digit,residueWord_value,Fin.val_mul,Nat.testBit_mod_two_pow,h]

namespace Difference
open TapeWord

theorem scan_append (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y a b : List Bool) (len : x.length = y.length) :
    scan step c (x++a) (y++b) =
      let p := scan step c x y
      let q := scan step p.2 a b
      (p.1++q.1,q.2) := by
  induction x generalizing y c with
  | nil => cases y with
    | nil => rfl
    | cons d ds => simp at len
  | cons x xs ih =>
    cases y with
    | nil => simp at len
    | cons y ys =>
      simp only [List.cons_append,scan]
      rw [ih _ _ (Nat.succ.inj len)]

private theorem scan_take (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    {x y : List Bool} (len : x.length = y.length) (k : ℕ) :
    (scan step c (x.take k) (y.take k)).1 = (scan step c x y).1.take k := by
  have same : (x.take k).length = (y.take k).length := by simp [len]
  have h := scan_append step c (x.take k) (y.take k) (x.drop k) (y.drop k) same
  simp only [List.take_append_drop] at h
  by_cases hk : k ≤ x.length
  · have length : (scan step c (x.take k) (y.take k)).1.length = k := by
      rw [length_scan _ _ _ _ same,List.length_take,min_eq_left hk]
    rw [h]
    exact (List.take_left' length).symm
  · simp [List.take_of_length_le (by omega : x.length ≤ k),List.take_of_length_le (by omega : y.length ≤ k),
      List.take_of_length_le (show (scan step c x y).1.length ≤ k by rw [length_scan _ _ _ _ len]; omega)]

/-- A processor sees the two input blocks and the lower-block borrow. It
computes both its own block of the global difference and the next borrow. -/
theorem subtract_chunk {x y : List Bool} (len : x.length = y.length) (start size : ℕ) :
    subScan (borrow x y start) (chunk start size x) (chunk start size y) =
      (chunk start size (subScan false x y).1,borrow x y (start+size)) := by
  have same : (x.take start).length = (y.take start).length := by simp [len]
  have h := scan_append subBit false (x.take start) (y.take start) (chunk start size x)
    (chunk start size y) same
  change subScan false _ _ = _ at h
  simp only [chunk,← List.take_add] at h
  apply Prod.ext
  · have whole := congrArg Prod.fst h
    change (subScan false (x.take (start+size)) (y.take (start+size))).1 =
      (subScan false (x.take start) (y.take start)).1 ++
      (subScan (borrow x y start) (chunk start size x) (chunk start size y)).1 at whole
    rw [scan_take subBit false len,scan_take subBit false len] at whole
    rw [List.take_add] at whole
    exact (List.append_cancel_left whole).symm
  · exact (congrArg Prod.snd h).symm

/-- The scan implements subtraction modulo 2ⁿ, including when it borrows
past the most significant bit. -/
theorem subtract_residues {n : ℕ} (x y : Fin (2^n)) (start size : ℕ) :
    let a := BurstRAM.wordBits x
    let b := BurstRAM.wordBits y
    subScan (borrow a b start) (chunk start size a) (chunk start size b) =
      (chunk start size (BurstRAM.wordBits (x-y)),borrow a b (start+size)) := by
  have full : (subScan false (BurstRAM.wordBits x) (BurstRAM.wordBits y)).1 = BurstRAM.wordBits (x-y) :=
    ScanOp.result_wordBits .sub x y
  simpa only [full] using subtract_chunk (x:=BurstRAM.wordBits x) (y:=BurstRAM.wordBits y) (by simp) start size

end Difference
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FourColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Four good columns with prescribed shifted differences -/

namespace OAI.Computability.MultitapeWeakETH

open scoped BigOperators

private theorem mean_square {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1:ℝ))

private theorem fourth_moment {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (𝔼 i, f i)^4 ≤ 𝔼 i, (f i)^4 := by
  calc
    _ = ((𝔼 i, f i)^2)^2 := by ring
    _ ≤ (𝔼 i, (f i)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) (mean_square f) 2
    _ ≤ 𝔼 i, ((f i)^2)^2 := mean_square _
    _ = _ := Finset.expect_congr rfl (fun _ _ => by ring)

/-- For row indicators, the square of the mean over a fiber counts ordered
collisions. A collision has columns y,z,h(y)-t,h(z)-t, giving the desired
shift when h is multiplication by a power of two in ZMod (2^n). -/
theorem four_columns_mean {R G : Type*} [Fintype R] [Nonempty R] [Fintype G] [AddCommGroup G]
    (good : R → G → ℝ) (h : G → G) :
    (𝔼 x, 𝔼 y, good x y)^4 ≤
      𝔼 t, 𝔼 y, 𝔼 z, 𝔼 x, (good x y * good x (h y - t)) * (good x z * good x (h z - t)) := by
  let f (x : R) (t y : G) := good x y * good x (h y - t)
  have fiber (x : R) : (𝔼 t, 𝔼 y, f x t y) = (𝔼 y, good x y)^2 := by
    rw [Finset.expect_comm, sq, Fintype.expect_mul_expect]
    apply Finset.expect_congr rfl
    intro y _
    simp only [f, ← Finset.mul_expect]
    congr 1
    simp only [Fintype.expect_eq_sum_div_card]
    congr 1
    exact (Equiv.subLeft (h y)).sum_comp (good x)
  calc
    _ ≤ 𝔼 x, (𝔼 y, good x y)^4 := fourth_moment _
    _ ≤ 𝔼 x, 𝔼 t, (𝔼 y, f x t y)^2 := by
      apply Finset.expect_le_expect
      intro x _
      convert mean_square (fun t => 𝔼 y, f x t y) using 1
      all_goals try with_reducible_and_instances rfl
      rw [fiber]; ring
    _ = _ := by
      simp_rw [sq, Fintype.expect_mul_expect]
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro t _
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro y _
      rw [Finset.expect_comm]

/-- The maximum argument used with the trailing-zero moment in Lemma 4.1. -/
theorem exists_four_columns_weighted {I : Type*} [Fintype I] [Nonempty I] (q w : I → ℝ)
    {δ K : ℝ} (mass : δ^4 ≤ 𝔼 i, q i) (budget : (𝔼 i, w i) ≤ K)
    (pos : ∀ i, 0 < w i) (hq : ∀ i, 0 ≤ q i) :
    ∃ i, δ^4 * w i ≤ K * q i := by
  classical
  obtain ⟨best, _, maximum⟩ := Finset.exists_max_image Finset.univ (fun i => q i / w i)
    Finset.univ_nonempty
  have rate := div_nonneg (hq best) (pos best).le
  have bound : δ^4 ≤ q best / w best * K := calc
    _ ≤ _ := mass
    _ ≤ 𝔼 i, (q best / w best) * w i := Finset.expect_le_expect fun i _ =>
      (div_le_iff₀ (pos i)).mp (maximum i (Finset.mem_univ _))
    _ ≤ _ := by rw [← Finset.mul_expect]; exact mul_le_mul_of_nonneg_left budget rate
  refine ⟨best, ?_⟩
  rw [div_mul_eq_mul_div] at bound
  simpa only [mul_comm K] using (le_div_iff₀ (pos best)).mp bound

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Valuation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The valuation penalty in the four-column argument -/

namespace OAI.Computability.MultitapeWeakETH

open scoped BigOperators

private theorem sum_pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ x ∈ Finset.range (2*m), f x =
      ∑ i ∈ Finset.range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

private theorem sum_trailing (n : ℕ) (a : ℝ) :
    ∑ x ∈ Finset.range (2^(n+1)), a^(trailing (n+1) x) =
      a * (∑ i ∈ Finset.range (2^n), a^(trailing n i)) + (2:ℝ)^n := by
  rw [pow_succ',sum_pairs]
  simp [trailing,pow_succ,Finset.sum_add_distrib,Finset.mul_sum,mul_comm]

/-- The moment is uniformly bounded in the width, including the all-zero residue.
The bound is the manuscript's K when a = 2^λ. -/
theorem trailing_moment (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (h₂ : a < 2) :
    (𝔼 x : Fin (2^n), a^(trailing n x.val)) ≤ 1 + 1/(2-a) := by
  rw [Fintype.expect_eq_sum_div_card,Fin.sum_univ_eq_sum_range (fun x => a^trailing n x),
    Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  induction n with
  | zero =>
    have pos : 0 ≤ 1/(2-a) := by positivity
    simpa [trailing,sub_nonneg] using pos
  | succ n ih =>
    rw [sum_trailing,pow_succ]
    have inv := div_mul_cancel₀ (1:ℝ) (show 2-a ≠ 0 by linarith)
    have p : a * (1+1/(2-a)) + 1 ≤ 2 * (1+1/(2-a)) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left ih ha,
      mul_le_mul_of_nonneg_right p (show 0 ≤ (2:ℝ)^n by positivity)]

private theorem expect_pair {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← Finset.expect_product']
  simp

/-- Lemma 4.1 in multiplicative form. The four indicators in the expectation
count exactly the rows in the intersection. The ring of indices is modulo 2^n. -/
theorem exists_shifted_columns (n u : ℕ) {R : Type*} [Fintype R] [Nonempty R]
    (good : R → Fin (2^n) → Bool) {rate : ℝ} (hr : rate < 1) :
    let f (x : R) (y : Fin (2^n)) : ℝ := if good x y then 1 else 0
    let δ := 𝔼 x, 𝔼 y, f x y
    ∃ y z y' z' : Fin (2^n), y'-z' = 2^u*(y-z) ∧
      δ^4 * ((2:ℝ)^rate)^(trailing n (y-z).val) ≤
        (1 + 1/(2-(2:ℝ)^rate)) * (𝔼 x, (f x y * f x y') * (f x z * f x z')) := by
  intro f δ
  let G := Fin (2^n)
  let h (y : G) := (2^u : Fin (2^n))*y
  let a := (2:ℝ)^rate
  let w (v : G) := a^(trailing n v.val)
  let weight (p : G × G × G) := w (p.2.1-p.2.2)
  let q (p : G × G × G) := 𝔼 x,
    (f x p.2.1 * f x (h p.2.1-p.1)) * (f x p.2.2 * f x (h p.2.2-p.1))
  have mass : δ^4 ≤ 𝔼 p, q p := by
    simpa only [expect_pair,q,δ] using four_columns_mean f h
  have wp : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have weakMoment := trailing_moment n wp.le
    (show a < 2 by simpa [a] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hr)
  have budget : (𝔼 p, weight p) ≤ 1+1/(2-a) := by
    have shift (y : G) : (𝔼 z : G, w (y-z)) = 𝔼 v : G, w v :=
      Fintype.expect_equiv (Equiv.subLeft y) _ w (fun _ => rfl)
    simpa only [expect_pair,weight,shift,Fintype.expect_const] using weakMoment
  obtain ⟨⟨t,y,z⟩,bound⟩ := exists_four_columns_weighted q weight mass budget
    (fun p => pow_pos wp _) (fun p => Finset.expect_nonneg fun x _ => by dsimp [f] <;> positivity)
  exact ⟨y,z,h y-t,h z-t,by rw [sub_sub_sub_cancel_right,mul_sub],bound⟩

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Payload
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the two shifted copies of the common payload -/

namespace OAI.Computability.MultitapeWeakETH

open scoped BigOperators Fin.NatCast Fin.CommRing

/-- Before the cap is reached the number of trailing zeros gives an exact
power of two times an odd residue. -/
theorem trailing_odd_factor (n x : ℕ) (uncapped : trailing n x < n) :
    ∃ d, Odd d ∧ x = 2^(trailing n x)*d := by
  induction n generalizing x with
  | zero => simp [trailing] at uncapped
  | succ n ih =>
    by_cases even : x%2 = 0
    · simp only [trailing,even,ite_true, if_true,Nat.add_lt_add_iff_right] at uncapped
      obtain ⟨d,odd,eq⟩ := ih (x/2) uncapped
      refine ⟨d,odd,?_⟩
      simp only [trailing,even,ite_true, if_true,pow_succ]
      calc
        x = 2*(x/2) := by omega
        _ = 2*(2^(trailing n (x/2))*d) := congrArg (2*·) eq
        _ = _ := by ring
    · refine ⟨x,⟨x/2,by omega⟩,?_⟩
      simp [trailing,even]

/-- A bit interval lying entirely below n can be read directly before
truncation to n bits. -/
theorem payload_interval (m s L n : ℕ) (fits : s+L ≤ n) :
    (m % (2^n) / 2^s) % (2^L) = (m/2^s) % (2^L) := by
  have split : 2^n = 2^(n-s)*2^s := by rw [← pow_add]; congr 1; omega
  rw [split,Nat.mod_mul_left_div_self,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

/-- The corrected column differences yield the same word in their two
possibly unaligned bit intervals. Multiplying the retained low input bits
by the odd part of the difference is a bijection. -/
theorem shifted_payload {n s u L d : ℕ} (odd : Odd d) (fits : s+u+L ≤ n)
    (x delta delta' : Fin (2^n)) (factor : delta.val = 2^s*d)
    (shifted : delta' = 2^u*delta) :
    let low : Fin (2^L) := ⟨x.val % (2^L),Nat.mod_lt _ (by positivity)⟩
    let w := oddMultiplier L d odd low
    ((x*delta).val / 2^s) % (2^L) = w.val ∧
      ((x*delta').val / 2^(s+u)) % (2^L) = w.val := by
  intro low w
  have output : w.val = (x.val*d)%(2^L) := by
    change (d*(x.val % (2^L))) % (2^L) = _
    rw [Nat.mul_mod_mod,Nat.mul_comm]
  have repr : x*delta = ((2^s*(x.val*d) : ℕ) : Fin (2^n)) := by
    apply Fin.ext
    rw [Fin.val_mul,Fin.val_natCast,factor]
    congr 1; ring
  have shiftedRepr : x*delta' = ((2^(s+u)*(x.val*d) : ℕ) : Fin (2^n)) := by
    rw [shifted,show x*(2^u*delta) = 2^u*(x*delta) by ring,repr]
    push_cast <;> ring
  constructor
  · rw [repr,Fin.val_natCast,payload_interval _ _ _ _ (by omega),
      Nat.mul_div_cancel_left _ (by positivity),output]
  · rw [shiftedRepr,Fin.val_natCast,payload_interval _ _ _ _ fits,
      Nat.mul_div_cancel_left _ (by positivity),output]

/-- Fixing one high part preserves the density of good rows. Their odd
multiples form a payload set of cardinality at least q times 2^L. -/
theorem fix_high_payload {n L d : ℕ} (fits : L ≤ n) (odd : Odd d)
    (good : Fin (2^n) → Bool) {q : ℝ}
    (density : q ≤ 𝔼 x, if good x then (1:ℝ) else 0) :
    ∃ high : Fin (2^(n-L)),
      let lows := Finset.univ.filter (fun low => good (joinPayload n L fits (high,low)))
      q*(2:ℝ)^L ≤ ((lows.image (oddMultiplier L d odd)).card:ℝ) := by
  classical
  let weight (x : Fin (2^n)) : ℝ := if good x then 1 else 0
  let split := joinPayload n L fits
  have law := Fintype.expect_equiv split (fun p => weight (split p)) weight (fun _ => rfl)
  have nested : (𝔼 p, weight (split p)) = 𝔼 h, 𝔼 l, weight (split (h,l)) := by
    rw [← Finset.expect_product']; simp
  obtain ⟨h,_,best⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty
    (density.trans (law.symm.trans nested).le)
  refine ⟨h,?_⟩
  dsimp only
  rw [Finset.card_image_of_injective _ (oddMultiplier L d odd).injective]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at best
  have amount := (le_div_iff₀ (show (0:ℝ) < 2^L by positivity)).mp best
  simpa [weight,split,Finset.sum_boole] using amount

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Processor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local correction, borrow propagation and folded payload coordinates -/

namespace OAI.Computability.MultitapeWeakETH.Difference

open VPVNP
open scoped Classical
noncomputable section

private theorem get_chunk {xs : List Bool} {s k r : ℕ} (hr : r < k) :
    (chunk s k xs)[r]? = xs[s+r]? := by simp [chunk,hr]

theorem unpack_message {n : ℕ} (b j : ℕ) (xs : List Bool) (size : xs.length = n) :
    unpack n j (message b j xs) = chunk (j*b) b xs := by
  apply List.ext_getElem
  · simp [unpack,chunk,size,min_comm]
  · intro r hl hr
    have rb : r < b := by simpa [chunk,List.length_take] using (lt_of_lt_of_le hr (by simp [chunk]))
    have ix : j*b+r < xs.length := by simp [chunk] at hr; omega
    simp [unpack,message,chunk,List.getElem?_eq_getElem ix]

theorem process_residues {n : ℕ} (b j : ℕ) (x y : Fin (2^n)) (rawL rawR : Word b) :
    let X := BurstRAM.wordBits x
    let Y := BurstRAM.wordBits y
    process n j rawL rawR (maskFor rawL (message b j X)) (maskFor rawR (message b j Y))
        (borrow X Y (j*b)) =
      (message b j (BurstRAM.wordBits (x-y)),borrow X Y ((j+1)*b)) := by
  dsimp only
  simp only [process,correction_mask,unpack_message _ _ _ (BurstRAM.length_wordBits _),
    subtract_residues,Nat.succ_mul]
  apply Prod.ext
  · funext r
    simp only [message,zero_mul,zero_add,get_chunk r.isLt]
  · rfl

/-- One payload bit is read from its own position in the folded difference block. -/
theorem payload_bit {n s L : ℕ} (value : Fin (2^n)) (word : Fin (2^L))
    (interval : (value.val/2^s)%(2^L) = word.val) (j : Fin L) :
    value.val.testBit (s+j.val) = word.val.testBit j.val := by
  rw [← interval,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [j.isLt,add_comm]

theorem message_bit {n b : ℕ} (hb : 0 < b) (x : Fin (2^n)) (i : ℕ) (hi : i < n) :
    message b (i/b) (BurstRAM.wordBits x) ⟨i%b,Nat.mod_lt _ hb⟩ = x.val.testBit i := by
  have idx : i/b*b+i%b = i := Nat.div_add_mod' i b
  have bound : i < (List.ofFn (residueWord n x)).reverse.length := by simpa using hi
  rw [message,idx,← residueWord_reverse,List.getElem?_eq_getElem bound,Option.getD_some,
    List.getElem_reverse,List.getElem_ofFn,residueWord_digit]
  simp only [List.length_ofFn]
  congr 1
  omega

/-- The two processors send the displayed bit to terminals separated by exactly
the shift, including payloads with a nonaligned starting offset. -/
theorem shifted_terminal {N b q : ℕ} [NeZero N] [NeZero b] (t : Fin N) (s : ℕ)
    (j : Fin (q*(N*b))) :
    Fin.ofNat N ((s+t.val*b+j.val)/b) = foldedTerminal s j + t := by
  apply Fin.ext
  simp only [Fin.val_ofNat,Fin.val_add,foldedTerminal_val]
  rw [show s+t.val*b+j.val = (s+j.val)+b*t.val by ring,Nat.add_mul_div_left _ _ (NeZero.pos b)]
  rw [Nat.mod_add_mod]

end
end OAI.Computability.MultitapeWeakETH.Difference
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TablePipeline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composing field tables with auxiliary processor wires

The old graph and its additional wires share sites. Summing the intermediate
output indices at each site gives a single table on the union of the wires.
This allows the known singleton slices to be substituted before summing
the borrow and folded-output labels.
-/

namespace OAI.Computability.MultitapeWeakETH.TablePipeline

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section

variable {K J E H : Type} [Field K] [Fintype J] [Fintype E] [Fintype H]
    (a b : E → J) (c d : H → J) (U : E → Type) (W : H → Type)
    [∀ e, Fintype (U e)] [∀ h, Fintype (W h)]

variable {X Z : J → Type} [∀ j, Fintype (X j)]
    (first : ∀ j, X j → (wireNetwork (k:=K) a b U).Basis j → K)
    (next : ∀ j, Z j → X j → (wireNetwork (k:=K) c d W).Basis j → K)

theorem contract (z : ∀ j, Z j) :
    applyLocal (localMap a b c d U W first next) (combined a b c d U W).coeff z =
      ∑ h : (i : H) → W i, applyLocal
        (fun j y x => next j y x (edgeAssignment c d h j))
        (applyLocal first (wireNetwork a b U).coeff) z := by
  simp_rw [applyLocal_comp]
  rw [applyLocal_wireNetwork]
  simp_rw [applyLocal_wireNetwork]
  rw [← Fintype.sum_prod_type']
  let _ : DecidableEq (E ⊕ H) := Classical.decEq _
  apply Fintype.sum_equiv (splitLabels U W)
  intro s
  rfl

/-- On a singleton slice, the field scalar factors out, leaving exactly
the sum over the auxiliary processor labels evaluated on that slice. -/
theorem contract_singleton (out : ∀ j, X j) (scalar : K)
    (support : applyLocal first (wireNetwork a b U).coeff =
      fun x => if x = out then scalar else 0) (z : ∀ j, Z j) :
    applyLocal (localMap a b c d U W first next) (combined a b c d U W).coeff z =
      (∑ h : (i : H) → W i, ∏ j, next j (z j) (out j) (edgeAssignment c d h j)) * scalar := by
  rw [contract,support]
  simp only [applyLocal,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true, if_true,sum_mul]

/-- A deterministic set of local processor tests on a singleton input
slice contributes its scalar once. This also permits many zero coefficients
inside the original field-valued network. -/
theorem unique_processor (out : ∀ j, X j) (scalar : K)
    (support : applyLocal first (wireNetwork a b U).coeff =
      fun x => if x = out then scalar else 0)
    (legal : ∀ j, X j → (wireNetwork (k:=K) c d W).Basis j → Prop)
    (read : ∀ j, X j → (wireNetwork (k:=K) c d W).Basis j → Z j)
    (chosen : (h : H) → W h)
    (unique : ∀ labels, (∀ j, legal j (out j) (edgeAssignment c d labels j)) ↔ labels = chosen) :
    applyLocal (localMap a b c d U W first (fun j z x wire =>
      if legal j x wire ∧ z = read j x wire then 1 else 0)) (combined a b c d U W).coeff =
      fun z => if z = (fun j => read j (out j) (edgeAssignment c d chosen j)) then scalar else 0 := by
  funext z
  rw [contract_singleton _ _ _ _ _ _ _ _ _ _ support]
  simp only [Fintype.prod_boole,forall_and,unique,← funext_iff]
  rw [sum_eq_single chosen]
  · simp
  · intro labels _ ne
    simp [ne]
  · simp

end
end OAI.Computability.MultitapeWeakETH.TablePipeline
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ProcessorWires
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Determinism of the folded network's auxiliary processor wires -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP.WireTensor
open scoped Classical
noncomputable section

variable {n b N : ℕ} [NeZero N] (G : Network n b)

variable {K : Type} [Field K]

theorem unique_assignment (emit : Fin 4 → Block n b → Word b) (step : ProcessorRule (n:=n) (b:=b))
    (carry : Block n b → Bool → Bool) (diff : Block n b → Bool → Word b)
    (spec : ∀ j, step j (fun r => emit r j)
        (if j.val = 0 then fun _ => false else carry ((finRotate _).symm j)) = (diff j,carry j))
    (labels : (e : Aux n b) → Message e) :
    (∀ v : Site G N, checks (K:=K) G emit step v (edgeAssignment (auxSrc G) (auxDst G) labels v)) ↔
      labels = assignment emit carry diff := by
  constructor
  · intro legal
    have raw (r j) : labels (.inl (r,j)) = emit r j := legal (original G (G.output j)) r j rfl
    have actual (j : Block n b) := legal (processor G j)
    change ∀ j : Block n b,
      let expected := step j (fun r => labels (.inl (r,j)))
        (if j.val = 0 then fun _ => false else labels (.inr (.inl ((finRotate _).symm j))))
      labels (.inr (.inr j)) = expected.1 ∧ labels (.inr (.inl j)) = expected.2 at actual
    have blockValues (j : Block n b) :
        labels (.inr (.inr j)) = diff j ∧ labels (.inr (.inl j)) = carry j := by
      induction j using (wellFounded_lt (α:=Block n b)).induction with
      | h j ih =>
        have h := actual j
        simp only [raw] at h
        have prev : (if j.val=0 then (fun _ : Bool => false) else labels (.inr (.inl ((finRotate _).symm j)))) =
            (if j.val=0 then (fun _ : Bool => false) else carry ((finRotate _).symm j)) := by
          by_cases nz : j.val = 0
          · simp [nz]
          · simp only [nz,ite_false, if_false]
            let _ : NeZero (n ⌈/⌉ b) := ⟨by have := j.isLt; omega⟩
            exact (ih _ ((finRotate_symm_lt_iff_ne_zero j).mpr (fun eq => nz (congrArg Fin.val eq)))).2
        simpa only [prev,spec] using h
    funext e
    rcases e with ⟨r,j⟩ | j | j
    · exact raw r j
    · exact (blockValues j).2
    · exact (blockValues j).1
  · rintro rfl v
    rcases v with v | j | t
    · exact fun _ _ _ => rfl
    · change diff j = _ ∧ carry j = _
      simpa only [edgeAssignment,assignment,spec] using (show diff j = diff j ∧ carry j = carry j from ⟨rfl,rfl⟩)
    · trivial

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Original column tensors inside the common folded graph -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section

variable {n b N : ℕ} (G : Network n b) {K : Type} [Field K]

theorem copies_on_sites (hb : 0 < b) (tables : Fin 4 → (v : Fin G.vertices) → G.View v → K)
    (x : Word n) (masks : Fin 4 → Block n b → Word b) (z : Fin 4 → Word n) (c : Fin 4 → K)
    (returns : ∀ r w, G.contract (tables r) x w = if w = z r then c r else 0) :
    applyLocal (fun v => copyMaps G tables v (pinFor G x masks v)) (coreSupply G K (N:=N)).coeff =
      fun ext => if ext = rawFor G z then ∏ r, c r else 0 := by
  funext ext
  let old (v : Fin G.vertices) : Fin 4 → G.localBits G.output v → Bool := ext (original G v)
  have slice := congrFun (G.parallel_returns hb tables x z c returns) old
  have equiv : (old = fun _ r i => z r i.val) ↔ ext = rawFor G z := by
    refine ⟨fun h => funext (fun v => ?_),fun h => by subst ext; rfl⟩
    cases v with
    | inl v => exact congrFun h v
    | inr v => exact Subsingleton.elim (α:=Unit) _ _
  simp only [← equiv]
  trans applyLocal (fun v => G.parallelMap tables v (fun i => x i.val)) (Network.parallelSupply G K (Fin 4)).coeff old
  · erw [applyLocal_wireNetwork,applyLocal_wireNetwork]
    apply sum_congr rfl
    intro s _
    rw [Fintype.prod_sum_type]
    simp only [copyMaps,prod_const_one,mul_one,pinFor]
    rfl
  · exact slice

theorem send_message (hb : 0 < b) (z : Fin 4 → Word n) (r : Fin 4) (j : Block n b) :
    send G hb (G.output j) (fun c i => z c i.val) r j =
      Difference.message b j (List.ofFn (z r)).reverse := by
  funext i
  by_cases occurs : j.val*b+i.val < n
  · have bd : j.val*b+i.val < (List.ofFn (z r)).reverse.length := by simpa
    simp only [send,occurs,and_self,dite_true,Difference.message,List.getElem?_eq_getElem bd,
      Option.getD_some,List.getElem_reverse,List.getElem_ofFn,List.length_ofFn]
    apply congrArg (z r)
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · simp [send,occurs,Difference.message]

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedDisplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A pinned four-column tensor with two folded copies of its payload -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section
variable {n b N L : ℕ} [NeZero N] {K : Type} [Field K] (G : Network n b)

theorem display (hb : 0 < b) (l r : Fin L → Fin n)
    (tables : Fin 4 → (v : Fin G.vertices) → G.View v → K)
    (x : Word n) (masks : Fin 4 → Block n b → Word b) (z : Fin 4 → Word n) (scalar : Fin 4 → K)
    (returns : ∀ i w, G.contract (tables i) x w = if w = z i then scalar i else 0)
    (carry : Block n b → Bool → Bool) (diff : Block n b → Bool → Word b)
    (spec : ∀ j, pairedStep j (fun i => masks i j) (fun i => Difference.message b j.val (List.ofFn (z i)).reverse)
      (if j.val = 0 then fun _ => false else carry ((finRotate _).symm j)) = (diff j,carry j))
    (payload : Fin L → Bool)
    (leftBits : ∀ j, diff (indexOf hb (l j)) false ⟨(l j).val%b,Nat.mod_lt _ hb⟩ = payload j)
    (rightBits : ∀ j, diff (indexOf hb (r j)) true ⟨(r j).val%b,Nat.mod_lt _ hb⟩ = payload j) :
    applyLocal (fun v => maps G hb l r tables v (pinFor G x masks v)) (typedSupply G K (N:=N)).coeff =
      fun y => if y = edgeAssignment (destination G hb ∘ l) (destination G hb ∘ r) payload
        then ∏ i, scalar i else 0 := by
  let emit i (j : Block n b) := Difference.message b j.val (List.ofFn (z i)).reverse
  let step (j : Block n b) := pairedStep j (fun i => masks i j)
  let chosen := assignment emit carry diff
  have unique (labels) : (∀ v : Site G N, tests (K:=K) G hb v (pinFor G x masks v) (rawFor G z v)
      (edgeAssignment (auxSrc G) (auxDst G) labels v)) ↔ labels = chosen := by
    rw [← unique_assignment (K:=K) (N:=N) G emit step carry diff spec]
    apply forall_congr'
    intro v
    rcases v with v | j | t
    · change (∀ i j (h : v = G.output j), labels (.inl (i,j)) = send G hb v (fun u k => z u k.val) i j) ↔
        ∀ i j (h : v = G.output j), labels (.inl (i,j)) = emit i j
      apply forall_congr'; intro i
      apply forall_congr'; intro j
      apply forall_congr'; rintro rfl
      rw [send_message]
    · rfl
    · rfl
  have result := TablePipeline.unique_processor (coreSrc G) (coreDst G) (auxSrc G) (auxDst G)
    (CoreMessage G) Message (fun v => copyMaps G tables v (pinFor G x masks v))
    (rawFor G z) _ (copies_on_sites (N:=N) G hb tables x masks z scalar returns)
    (fun v => tests G hb v (pinFor G x masks v)) (fun v _ => read G hb l r v) chosen unique
  apply result.trans
  have correct : (fun v : Site G N => read (K:=K) G hb l r v (edgeAssignment (auxSrc G) (auxDst G) chosen v)) =
      edgeAssignment (destination G hb ∘ l) (destination G hb ∘ r) payload := by
    funext v
    apply Prod.ext
    · funext j h
      exact leftBits j
    · funext j h
      exact rightBits j
  simp only [correct]
  funext y
  split <;> split <;> first | rfl | (rename_i h₁ h₂; exact (h₁ h₂).elim) | (rename_i h₁ h₂; exact (h₂ h₁).elim)

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CorrectedDisplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Corrected singleton slices display the shifted payload at both endpoints -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP VPVNP.WireTensor
open scoped Classical
noncomputable section

variable {n b N L : ℕ} [NeZero N] (G : Network n b) {K : Type} [Field K]

theorem corrected_step (z : Fin 4 → Word n) (target : Fin 4 → Fin (2^n)) (j : Block n b) :
    pairedStep j (fun i => errorMasks b z target i j)
      (fun i => Difference.message b j.val (List.ofFn (z i)).reverse)
      (if j.val=0 then fun _ => false else carryAfter target ((finRotate _).symm j)) =
      (diffBlock target j,carryAfter target j) := by
  have carry (lane : Bool) :
      (if j.val=0 then (fun _ : Bool => false) else carryAfter target ((finRotate _).symm j)) lane =
        Difference.borrow (BurstRAM.wordBits (target (column lane false)))
          (BurstRAM.wordBits (target (column lane true))) (j.val*b) := by
    by_cases zero : j.val = 0
    · simp [zero,Difference.borrow,TapeWord.scan]
    · let _ : NeZero (n ⌈/⌉ b) := ⟨by have := j.isLt; omega⟩
      have prev := coe_finRotate_symm_of_ne_zero (i:=j) (fun eq => zero (congrArg Fin.val eq))
      simp only [zero,ite_false, if_false,carryAfter,prev,show j.val-1+1=j.val by omega]
  have run (lane : Bool) := Difference.process_residues b j.val (target (column lane false))
    (target (column lane true)) (Difference.message b j.val (List.ofFn (z (column lane false))).reverse)
      (Difference.message b j.val (List.ofFn (z (column lane true))).reverse)
  apply Prod.ext
  · funext lane
    simp only [pairedStep,carry,errorMasks,diffBlock,difference]
    exact congrArg Prod.fst (run lane)
  · funext lane
    simp only [pairedStep,carry,errorMasks,carryAfter]
    exact congrArg Prod.snd (run lane)

/-- A shift uses its own four columns, masks and bit intervals on the common
supply. The local matrices depend only on the tables, positions and site pin,
so the same matrices serve every good row in the fixed four-column slice. -/
theorem corrected_display (hb : 0 < b) (s u : ℕ) (fits : s+u+L ≤ n)
    (tables : Fin 4 → (v : Fin G.vertices) → G.View v → K)
    (x : Word n) (z : Fin 4 → Word n) (scalar : Fin 4 → K)
    (returns : ∀ i w, G.contract (tables i) x w = if w = z i then scalar i else 0)
    (target : Fin 4 → Fin (2^n)) (w : Fin (2^L))
    (first : (difference target false).val / 2^s % 2^L = w.val)
    (second : (difference target true).val / 2^(s+u) % 2^L = w.val) :
    let l := position s (show s+L ≤ n by omega)
    let r := position (s+u) fits
    applyLocal (fun v => maps G hb l r tables v (pinFor G x (errorMasks b z target) v))
        (typedSupply G K (N:=N)).coeff =
      fun ext => if ext = edgeAssignment (destination G hb ∘ l) (destination G hb ∘ r)
        (fun j : Fin L => w.val.testBit j.val) then ∏ i, scalar i else 0 := by
  intro l r
  apply display G hb l r tables x _ z scalar returns (carryAfter target) (diffBlock target)
    (corrected_step z target)
  · intro j
    exact (Difference.message_bit hb (difference target false) (l j).val (l j).isLt).trans
      (Difference.payload_bit _ _ first j)
  · intro j
    exact (Difference.message_bit hb (difference target true) (r j).val (r j).isLt).trans
      (Difference.payload_bit _ _ second j)

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BinaryDisplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing the corrected display into its common binary supply -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section
variable {n b N : ℕ} [NeZero N] (G : Network n b) {K : Type} [Field K]

theorem binary_contraction {L : ℕ} (hb : 0 < b) (l r : Fin L → Fin n)
    (tables : Fin 4 → (v : Fin G.vertices) → G.View v → K) (p : ∀ v : Site G N, Pin G v) :
    applyLocal (fun v => binaryMaps G hb l r tables v (p v)) (binarySupply G K).coeff =
      applyLocal (fun v => maps G hb l r tables v (p v)) (typedSupply G K).coeff := by
  have h := Classical.choose_spec (decode_restriction G (K:=K) (N:=N))
  change applyLocal (decode G) (binarySupply G K).coeff = (typedSupply G K).coeff at h
  rw [← h,applyLocal_comp]
  rfl

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Pins
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coherent pin choices and coefficient extraction -/

namespace OAI.Computability.MultitapeWeakETH

open Finset Polynomial
open scoped BigOperators Polynomial

/-- Contracting a root table that sends one pin to each vertex gives the
prescribed sum of the pinned contractions. Repeated pin tuples are allowed. -/
theorem contract_root_pins {K I V : Type*} [CommSemiring K] [Fintype I] [Fintype V] [DecidableEq V]
    {Pin : V → Type*} [∀ v, Fintype (Pin v)] [∀ v, DecidableEq (Pin v)]
    (pins : I → (v : V) → Pin v) (weight : I → K) (value : ((v : V) → Pin v) → K) :
    ∑ q, (∑ i, if pins i = q then weight i else 0) * value q =
      ∑ i, weight i * value (pins i) := by
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

/-- One root table displays the sum of all the specified basis vectors once
the pinned outputs have singleton support. The root cancels the nonzero
scalar for each selected stream. -/
theorem coherent_display {K I V B : Type*} [Field K] [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq B]
    {Pin : V → Type*} [∀ v, Fintype (Pin v)] [∀ v, DecidableEq (Pin v)]
    (pins : I → (v : V) → Pin v) (display : I → B)
    (output : ((v : V) → Pin v) → B → K) (scalar : I → K) (nz : ∀ i, scalar i ≠ 0)
    (basis : ∀ i b, output (pins i) b = if display i = b then scalar i else 0) :
    ∃ root : ((v : V) → Pin v) → K, ∀ b,
      ∑ q, root q * output q b = ∑ i, if display i = b then (1:K) else 0 := by
  refine ⟨fun q => ∑ i, if pins i = q then (scalar i)⁻¹ else 0,fun b => ?_⟩
  rw [contract_root_pins pins (fun i => (scalar i)⁻¹) (fun q => output q b)]
  exact sum_congr rfl fun i _ => by by_cases equal : display i = b <;> simp [basis,equal,nz]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.VPVNP_WireSpectrum
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_unit _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral points on finite multipartite tensors

A spectral point of Section 2 of *VP and VNP differ over every field* is a
nonnegative, normalized, additive and multiplicative function that is monotone
under local linear restriction. This presentation uses coefficient arrays and
derives invariance under mutual restrictions from monotonicity.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor


variable {k : Type u} {J : Type v} [Field k] [Fintype J]

namespace SpectralPoint

variable (F : SpectralPoint k J)

private theorem value_finProduct (n : ℕ) (T : Fin n → Tensor.{u,v,0} k J) :
    F.value (tensorFamilyProduct T) = ∏ i, F.value (T i) := by
  classical
  induction n with
  | zero =>
    have h : Restricts unit (tensorFamilyProduct T) ∧ Restricts (tensorFamilyProduct T) unit := by
      apply restricts_of_reindex (fun j ↦ Equiv.equivPUnit ((i : Fin 0) → (T i).Basis j))
      intro c
      simp [tensorFamilyProduct, unit]
    simpa using (F.value_eq_of_mutual h).symm.trans F.value_unit
  | succ n ih =>
    let rest := tensorFamilyProduct (fun i : Fin n ↦ T i.succ)
    have h : Restricts (tensorProduct (T 0) rest) (tensorFamilyProduct T) ∧
        Restricts (tensorFamilyProduct T) (tensorProduct (T 0) rest) := by
      apply restricts_of_reindex (fun j ↦ (Fin.consEquiv (fun i ↦ (T i).Basis j)).symm)
      intro c
      change (∏ e, (T e).coeff (fun j ↦ c j e)) = _
      rw [Fin.prod_univ_succ]
      rfl
    rw [← F.value_eq_of_mutual h, F.value_tensorProduct, Fin.prod_univ_succ]
    exact congrArg (F.value (T 0) * ·) (ih _)

/-- Finite multiplicativity, including the empty product. -/
theorem value_tensorFamilyProduct {E : Type} [Fintype E] (T : E → Tensor.{u,v,0} k J) :
    F.value (tensorFamilyProduct T) = ∏ e, F.value (T e) := by
  classical
  let e := (Fintype.equivFin E).symm
  let Ts (i : Fin (Fintype.card E)) := T (e i)
  have h : Restricts (tensorFamilyProduct Ts) (tensorFamilyProduct T) ∧
      Restricts (tensorFamilyProduct T) (tensorFamilyProduct Ts) := by
    apply restricts_of_reindex (fun j ↦ (Equiv.piCongrLeft (fun i ↦ (T i).Basis j) e).symm)
    intro c
    change (∏ i, (T i).coeff (fun j ↦ c j i)) = _
    rw [← e.prod_comp (fun i ↦ (T i).coeff (fun j ↦ c j i))]
    rfl
  rw [← F.value_eq_of_mutual h, value_finProduct]
  exact e.prod_comp (fun i ↦ F.value (T i))

/-- The value of an equality-wire network is the product of the values of its individual
edges, even if endpoints repeat or different wires have different index types. -/
theorem value_wireNetwork {E : Type} [Fintype E] (a b : E → J) (I : E → Type)
    [∀ e, Fintype (I e)] : F.value (wireNetwork a b I) =
      ∏ e, F.value (wire (a e) (b e) (I e)) := by
  classical
  let T (e : E) : Tensor k J := wire (a e) (b e) (I e)
  have h : Restricts (wireNetwork a b I) (tensorFamilyProduct T) ∧
      Restricts (tensorFamilyProduct T) (wireNetwork a b I) := by
    apply restricts_of_reindex (fun j ↦ Equiv.arrowProdEquivProdArrow E
      (fun e ↦ j = a e → I e) (fun e ↦ j = b e → I e))
    intro c
    rfl
  exact (F.value_eq_of_mutual h).trans (F.value_tensorFamilyProduct T)

end SpectralPoint

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)


/-- Each edge contributes its index cardinality raised to the distance between
its endpoints. This includes parallel edges and loops. -/
theorem value_wireNetwork_eq_prod_rpow {E : Type} [Fintype E] (a b : E → J) (I : E → Type)
    [∀ e, Fintype (I e)] (hI : ∀ e, 0 < Fintype.card (I e)) :
    (F.value (wireNetwork a b I) : ℝ) =
      ∏ e, (Fintype.card (I e) : ℝ) ^ F.wireDistance (a e) (b e) := by
  rw [F.value_wireNetwork, NNReal.coe_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [F.value_wire_equiv _ _ (Fintype.equivFin (I e))]
  exact F.value_wire_eq_rpow _ _ (hI e)

/-- The value of binary wires with varying bit widths, as used in Section 6. -/
theorem value_binary_wireNetwork {E : Type} [Fintype E] (a b : E → J) (width : E → ℕ) :
    (F.value (wireNetwork a b (fun e ↦ Fin (2 ^ width e))) : ℝ) =
      (2 : ℝ) ^ ∑ e, (width e : ℝ) * F.wireDistance (a e) (b e) := by
  rw [F.value_wireNetwork_eq_prod_rpow _ _ _ (fun e ↦ by simp)]
  rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]

end SpectralPoint

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PinStar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Implementing the pin stream source as a star of equality wires -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset
open scoped BigOperators Classical

variable {K J : Type} [Field K] [Fintype J]

/-- A common root sends a possibly different pin index down each spoke.
The maps at every party depend only on its incoming pin and its own tensor
index. The root is allowed to carry an ordinary tensor factor as well. -/
theorem pin_star_restriction (T : Tensor K J) (root : J) (Pin B : J → Type)
    [∀ j, Fintype (Pin j)] [∀ j, Fintype (B j)]
    (weight : ((j : J) → Pin j) → K) (maps : ∀ j, Pin j → B j → T.Basis j → K) :
    Restricts (tensorProduct T (wireNetwork (fun _ : J => root) id Pin))
      (⟨B,inferInstance,fun x => ∑ p, weight p * applyLocal (fun j => maps j (p j)) T.coeff x⟩ :
        Tensor K J) := by
  classical
  let a (_ : J) := root
  let b : J → J := id
  let star := wireNetwork (k := K) a b Pin
  let select (j : J) (x : B j) (s : T.Basis j) (wire : star.Basis j) :=
    (if h : j = root then weight (fun i => wire.1 i h) else 1) * maps j (wire.2 j rfl) x s
  refine ⟨fun j x sw => select j x sw.1 sw.2,?_⟩
  funext x
  let term (s : ∀ j, T.Basis j) (w : ∀ j, star.Basis j) :=
    ((∏ j, select j (x j) (s j) (w j))*star.coeff w)*T.coeff s
  change (∑ sw : (j : J) → T.Basis j × star.Basis j,
    (∏ j, select j (x j) (sw j).1 (sw j).2) *
      (T.coeff (fun j => (sw j).1)*star.coeff (fun j => (sw j).2))) = _
  calc
    _ = ∑ sw : ((j : J) → T.Basis j) × ((j : J) → star.Basis j), term sw.1 sw.2 := by
      apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J T.Basis star.Basis)
      intro sw
      dsimp only [term,Equiv.arrowProdEquivProdArrow,Equiv.coe_fn_mk]
      ring
    _ = ∑ s, (∑ p : (j : J) → Pin j, weight p * ∏ j, maps j (p j) (x j) (s j)) * T.coeff s := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro s _
      simp only [term,← sum_mul]
      congr 1
      change applyLocal (fun j z w => select j z (s j) w) star.coeff x = _
      rw [applyLocal_wireNetwork a b Pin]
      apply sum_congr rfl
      intro p _
      simp only [select,edgeAssignment,prod_mul_distrib]
      congr 1
      rw [prod_eq_single root] <;> simp_all
    _ = _ := by
      change _ = ∑ p, weight p*(∑ s, (∏ j, maps j (p j) (x j) (s j))*T.coeff s)
      simp only [sum_mul,mul_sum,mul_assoc]
      exact sum_comm

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TensorCoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local tensor maps for endpoint coding over repeated uses -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset
open scoped BigOperators Classical

variable {K J R : Type} [Field K] [Fintype J] [Fintype R]

/-- Applying a product of local maps to independent copies of a tensor
has the product of the one-copy coefficients, after regrouping by party. -/
theorem apply_copies (T : Tensor K J) {B : J → Type} (m : R → ∀ j, B j → T.Basis j → K)
    (x : (j : J) → R → B j) :
    applyLocal (fun j (c : R → B j) (s : R → T.Basis j) => ∏ r, m r j (c r) (s r))
      (tensorFamilyProduct (fun _ : R => T)).coeff x =
        ∏ r, applyLocal (m r) T.coeff (fun j => x j r) := by
  classical
  change (∑ s : (j : J) → R → T.Basis j,
    (∏ j, ∏ r, m r j (x j r) (s j r))*(∏ r, T.coeff (fun j => s j r))) =
      ∏ r, ∑ u, (∏ j, m r j (x j r) (u j))*T.coeff u
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun j (_ : R) => T.Basis j))
  intro s
  rw [prod_comm,← prod_mul_distrib]
  rfl

omit [Fintype J] in
/-- The root sums the diagonal assignments for independent equality wires.
This coefficient identity also applies when both endpoints lie at one party. -/
theorem sum_wire_basis {E : Type} [Fintype E] (a b : E → J) (B : E → Type)
    [∀ e, Fintype (B e)] (y : (j : J) → (wireNetwork (k := K) a b B).Basis j) :
    (∑ s : (e : E) → B e, if edgeAssignment a b s = y then (1:K) else 0) =
      (wireNetwork a b B).coeff y := by
  classical
  let s (e : E) := (y (a e)).1 e rfl
  have unique (v : (e : E) → B e) (h : edgeAssignment a b v = y) : v = s := by
    funext e
    exact congrArg (fun u => (u (a e)).1 e rfl) h
  have diag : (edgeAssignment a b s = y) ↔ ∀ e, (y (a e)).1 e rfl = (y (b e)).2 e rfl := by
    constructor
    · intro eq e
      exact congrArg (fun u => (u (b e)).2 e rfl) eq
    · intro h
      funext j
      apply Prod.ext
      · funext e hje
        subst j; rfl
      · funext e hje
        subst j; exact h e
  rw [sum_eq_single s]
  · simp only [wireNetwork,Fintype.prod_boole,diag]
  · intro v _ ne
    rw [ite_eq_right (fun eq => ne (unique v eq))]
  · simp

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CodedRestriction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite restriction from repeated pinned outputs to independent equality wires -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset
open scoped BigOperators Classical

/-- Coherent implementation of the chosen arrays. At each party a single
stream index selects a product of local maps. The same party then reads its
terminal columns, including multiple endpoints when they are colocated. -/
theorem coded_wire_restriction {K J R E A : Type} [Field K] [Fintype J] [Fintype R] [Fintype E]
    (T : Tensor K J) (root : J) (B Pin Stream : J → Type)
    [∀ j, Fintype (B j)] [∀ j, Fintype (Stream j)]
    (pin : ∀ j, A → Pin j) (maps : ∀ j, Pin j → B j → T.Basis j → K)
    (out : A → (j : J) → B j) (scalar : A → K) (nz : ∀ a, scalar a ≠ 0)
    (display : ∀ a, applyLocal (fun j => maps j (pin j a)) T.coeff =
      fun b => if b = out a then scalar a else 0)
    (u v : E → J) (Label : E → Type) [∀ e, Fintype (Label e)]
    (choose : ((e : E) → Label e) → R → A)
    (index : ∀ j, ((e : E) → Label e) → Stream j) (decode : ∀ j, Stream j → R → Pin j)
    (pins : ∀ j s r, decode j (index j s) r = pin j (choose s r))
    (read : ∀ j, (R → B j) → (wireNetwork (k := K) u v Label).Basis j)
    (correct : ∀ s j, read j (fun r => out (choose s r) j) = edgeAssignment u v s j) :
    Restricts (tensorProduct (tensorFamilyProduct (fun _ : R => T))
      (wireNetwork (fun _ : J => root) id Stream)) (wireNetwork u v Label) := by
  classical
  let copies := tensorFamilyProduct (fun _ : R => T)
  let D := wireNetwork (k := K) u v Label
  let parallel (j : J) (q : Stream j) (x : R → B j) (s : copies.Basis j) :=
    ∏ r, maps j (decode j q r) (x r) (s r)
  let reader (j : J) (b : D.Basis j) (x : R → B j) : K := if read j x = b then 1 else 0
  let joint (j : J) (q : Stream j) (b : D.Basis j) (s : copies.Basis j) :=
    ∑ x, reader j b x * parallel j q x s
  let outputs (q : (j : J) → Stream j) := applyLocal (fun j => joint j (q j)) copies.coeff
  let c (s : (e : E) → Label e) := ∏ r, scalar (choose s r)
  let chosen (s : (e : E) → Label e) := fun j => index j s
  have pinned (s : (e : E) → Label e) (b) :
      outputs (chosen s) b = if edgeAssignment u v s = b then c s else 0 := by
    let x (j : J) (r : R) := out (choose s r) j
    have before : applyLocal (fun j => parallel j (index j s)) copies.coeff =
        fun z => if z = x then c s else 0 := by
      funext z
      change applyLocal (fun j y a => ∏ r, maps j (decode j (index j s) r) (y r) (a r))
        copies.coeff z = _
      simp_rw [pins]
      erw [apply_copies T (fun r j => maps j (pin j (choose s r))) z]
      simp_rw [display]
      by_cases eq : z = x
      · subst z; simp [x,c]
      · have mismatch : ∃ r, (fun j => z j r) ≠ out (choose s r) := by
          by_contra! all
          exact eq (funext fun j => funext fun r => congrFun (all r) j)
        obtain ⟨r,ne⟩ := mismatch
        rw [ite_eq_right eq,prod_eq_zero (mem_univ r) (ite_eq_right ne)]
    change applyLocal (fun j b a => ∑ x, reader j b x * parallel j (index j s) x a) copies.coeff b = _
    rw [← applyLocal_comp,before]
    change applyLocal (fun j b x => if read j x = b then (1:K) else 0)
      (fun z => if z = x then c s else 0) b = _
    simp only [applyLocal,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true, if_true,Fintype.prod_boole,
      ← funext_iff,ite_mul,one_mul,zero_mul,show (fun j => read j (x j)) = edgeAssignment u v s from funext (correct s)]
    split <;> split <;> first | rfl | (rename_i h₁ h₂; exact False.elim (h₁ h₂)) | (rename_i h₁ h₂; exact False.elim (h₂ h₁))
  obtain ⟨weight,h⟩ := coherent_display (K := K) chosen (edgeAssignment u v)
    outputs c (fun s => prod_ne_zero_iff.mpr fun r _ => nz (choose s r)) (fun s b => by
      by_cases h : edgeAssignment u v s = b <;> simpa only [h,ite_true, if_true,ite_false, if_false] using pinned s b)
  have available := pin_star_restriction copies root Stream D.Basis weight joint
  obtain ⟨m,eq⟩ := available
  refine ⟨m,?_⟩
  funext b
  apply (congrFun eq b).trans ((h b).trans ?_)
  rw [← sum_wire_basis u v Label b]
  apply sum_congr rfl
  intro s _
  by_cases eq : edgeAssignment u v s = b <;> simp [eq]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Coloring
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Column coloring for the paired-terminal entropy bound -/

namespace OAI.Computability.MultitapeWeakETH

/-- One coloring of columns works for every prefix. The hypothesis is the
exact finite union bound for missing a color on a set of M extensions. -/
theorem exists_column_coloring {A P C : Type*} [Fintype A] [Fintype P] [Fintype C]
    (extensions : P → Finset A) {M : ℕ} (size : ∀ p, (extensions p).card = M)
    (budget : (Fintype.card P * Fintype.card C) *
      ((Fintype.card C - 1)^M * (Fintype.card C)^(Fintype.card A - M)) <
        (Fintype.card C)^(Fintype.card A)) :
    ∃ color : A → C, ∀ p c, ∃ a ∈ extensions p, color a = c := by
  classical
  let bad (pc : P × C) := Fintype.piFinset (fun a : A =>
    if a ∈ extensions pc.1 then Finset.univ.erase pc.2 else Finset.univ)
  have count (pc : P × C) : (bad pc).card =
      (Fintype.card C-1)^M * (Fintype.card C)^(Fintype.card A-M) := by
    simp only [bad,Fintype.card_piFinset,apply_ite Finset.card,Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ]
    rw [Finset.prod_ite]
    have complement : (Finset.univ.filter fun a => a ∉ extensions pc.1) = (extensions pc.1)ᶜ := by
      ext; simp
    simp [complement,Finset.card_compl,size]
  have bound : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (A → C)).card := by
    apply Finset.card_biUnion_le.trans_lt
    simpa [count] using budget
  obtain ⟨color,_,avoids⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  refine ⟨color,fun p c => ?_⟩
  by_contra! misses
  apply avoids (Finset.mem_biUnion.mpr ⟨(p,c),Finset.mem_univ _,?_⟩)
  apply Fintype.mem_piFinset.mpr
  intro a
  by_cases ha : a ∈ extensions p <;> simp [ha,misses]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ColorBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A quantitative union bound for the column coloring -/

namespace OAI.Computability.MultitapeWeakETH

/-- A fixed color misses all M candidates with probability at most
exp(-M/k). This criterion discharges the finite cardinality comparison. -/
theorem coloring_budget_of_exp {p k M N : ℕ} (hk : 0 < k) (size : M ≤ N)
    (budget : (p:ℝ)*k < Real.exp ((M:ℝ)/k)) :
    (p*k)*((k-1)^M*k^(N-M)) < k^N := by
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have avoid : ((k:ℝ)-1)/k ≤ Real.exp (-(k:ℝ)⁻¹) := by
    calc
      _ = -(k:ℝ)⁻¹+1 := by field_simp <;> ring
      _ ≤ _ := Real.add_one_le_exp _
  have power := pow_le_pow_left₀ (div_nonneg (by linarith) pos.le) avoid M
  rw [div_pow,← Real.exp_nat_mul] at power
  have mass : (p:ℝ)*k * (((k:ℝ)-1)^M/(k:ℝ)^M) < 1 := by
    calc
      _ ≤ (p:ℝ)*k * Real.exp ((M:ℝ) * -(k:ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left power (mul_nonneg (Nat.cast_nonneg _) pos.le)
      _ < Real.exp ((M:ℝ)/k) * Real.exp ((M:ℝ) * -(k:ℝ)⁻¹) :=
        mul_lt_mul_of_pos_right budget (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add,div_eq_mul_inv,← mul_add,add_neg_cancel,mul_zero,Real.exp_zero]
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos pos M),one_mul] at mass
  have strict := mul_lt_mul_of_pos_right mass (pow_pos pos (N-M))
  rw [← pow_add, Nat.add_sub_of_le size] at strict
  have casted : ((p*k)*((k-1)^M*k^(N-M)) : ℕ) < (k^N : ℝ) := by
    push_cast [Nat.cast_sub (show 1 ≤ k from hk)]
    simpa only [mul_assoc] using strict
  exact_mod_cast casted

/-- For r repetitions and j previous binary coordinates, there are at most
2^(r*j) prefixes. Any k at most 2^r with k*r² ≤ M meets the union bound as
soon as r exceeds j+1. -/
theorem coloring_budget_for_columns {p k M r j : ℕ} (hk : 0 < k)
    (prefixes : p ≤ 2^(r*j)) (colors : k ≤ 2^r) (size : M ≤ 2^r)
    (room : k*r^2 ≤ M) (large : j+1 < r) :
    (p*k)*((k-1)^M*k^(2^r-M)) < k^(2^r) := by
  apply coloring_budget_of_exp hk size
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have prod : p*k ≤ 2^(r*(j+1)) := by
    simpa only [Nat.mul_add,Nat.mul_one,pow_add] using Nat.mul_le_mul prefixes colors
  have e : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    (p:ℝ)*k ≤ (2:ℝ)^(r*(j+1)) := by exact_mod_cast prod
    _ ≤ (Real.exp 1)^(r*(j+1)) := pow_le_pow_left₀ (by norm_num) e _
    _ = Real.exp (r*(j+1:ℝ)) := by rw [← Real.exp_nat_mul]; push_cast <;> ring_nf
    _ < Real.exp ((M:ℝ)/k) := by
      apply Real.exp_lt_exp.mpr
      apply (lt_div_iff₀ pos).mpr
      have lt : r*(j+1)*k < M := by
        calc
          _ < r*r*k := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left large (by omega)) hk
          _ ≤ M := by simpa only [sq,Nat.mul_comm k] using room
      exact_mod_cast lt

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TypeCoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent colors extracted from prescribed joint types -/

namespace OAI.Computability.MultitapeWeakETH

open MatrixMultiplication MatrixMultiplication.Foundation
open ConditionalPrefixWords StageHierarchyResources LabelHierarchyCounts HierarchySeparationRates
open Filter
open scoped BigOperators Topology Classical

private theorem prefixBit_source {A : Type*} (labels : ℕ → A → Bool) (x : A)
    (n : ℕ) (i : Fin n) : prefixBit n (labelRecordOf labels n x) i = labels i x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [prefixBit,labelRecordOf]
    · simpa [prefixBit,labelRecordOf] using ih j

/-- An independent endpoint reads only its binary column. Every tuple of
colors admits a single joint array with exactly the prescribed multiplicity
of each source word. The budget is the finite coloring union bound. -/
theorem exact_type_colors {A : Type} [Fintype A] (counts : A → ℕ) (labels : ℕ → A → Bool)
    (depth t : ℕ) (separate : Function.Injective (labelRecordOf labels depth))
    (C : Fin depth → Type) [∀ j, Fintype (C j)]
    (budget : ∀ j : Fin depth,
      let R := Fin (t * ∑ x, counts x)
      let M := stageRefinementCount counts labels j t
      let k := Fintype.card (C j)
      (Fintype.card (ExactPrefix counts labels j t R)*k) *
        ((k-1)^M*k^(Fintype.card (R → Bool)-M)) < k^Fintype.card (R → Bool)) :
    let R := Fin (t * ∑ x, counts x)
    ∃ color : (j : Fin depth) → (R → Bool) → C j, ∀ target : (j : Fin depth) → C j,
      ∃ word : PopulationWords R (fun a => t*counts a), ∀ j : Fin depth,
        color j (fun i => labels j (word.val i)) = target j := by
  intro R
  have one (j : Fin depth) := exists_column_coloring
    (P := ExactPrefix counts labels j t R) (C := C j) conditionalFinset
    (conditionalFinset_card (counts := counts) (labels := labels)) (budget j)
  choose color hits using one
  refine ⟨color,fun target => ?_⟩
  have partialWord (n : ℕ) (hn : n ≤ depth) : ∃ pre : ExactPrefix counts labels n t R,
      ∀ j : Fin n, color (j.castLE hn) (fun i => prefixBit n (pre.val i) j) = target (j.castLE hn) := by
    induction n with
    | zero =>
      refine ⟨rootPrefixWord counts labels t R (by simp [R,Finset.mul_sum]),fun j => Fin.elim0 j⟩
    | succ n ih =>
      obtain ⟨old,correct⟩ := ih (by omega)
      let last : Fin depth := ⟨n,hn⟩
      obtain ⟨column,valid,chosen⟩ := hits last old (target last)
      let fine : conditionalPool old := ⟨column,(mem_conditionalFinset old column).mp valid⟩
      refine ⟨appendPrefix old fine, fun j => Fin.lastCases ?_ (fun l => ?_) j⟩
      · simp only [appendPrefix_val,prefixBit,Fin.lastCases_last]
        rw [show (Fin.last n).castLE hn = last from Fin.ext rfl]
        exact chosen
      · simp only [appendPrefix_val,prefixBit,Fin.lastCases_castSucc]
        rw [show l.castSucc.castLE hn = l.castLE (by omega : n ≤ depth) from Fin.ext rfl]
        exact correct l
  obtain ⟨pre,correct⟩ := partialWord depth le_rfl
  refine ⟨decodeSourceWord separate pre,fun j => ?_⟩
  have column (i : R) : labels j ((decodeSourceWord separate pre).val i) =
      prefixBit depth (pre.val i) j := by
    change labels j (sourceSymbol pre i) = _
    rw [← sourceSymbol_record pre i,prefixBit_source]
  have hit := correct j
  rw [show j.castLE (le_refl depth) = j from Fin.ext rfl] at hit
  simpa only [column] using hit

/-- The log-base-two growth rate of the compatible extension count is the
conditional entropy, in bits, of the next coordinate given its prefix. -/
theorem extension_entropy_limit {A : Type} [Fintype A] (counts : A → ℕ)
    (positive : 0 < ∑ a, counts a) (labels : ℕ → A → Bool) (depth : ℕ) (j : Fin depth) :
    Tendsto (fun t : ℕ => Real.logb 2 (stageRefinementCount counts labels j t) /
      ((t : ℝ)*(∑ a, counts a : ℕ))) atTop
      (𝓝 ((FiniteLabelHierarchy.ofLawLabels (ConditionalLabels.normalizedCountLaw counts positive)
        labels depth).refinementEntropy j / Real.log 2)) := by
  rw [← ConditionalLabels.stageEntropyRate_div_eq_normalizedCountLaw_refinementEntropy
    counts positive labels depth j j.isLt]
  have conv := ((tendsto_log_stageRefinementCount_div counts labels j).div_const
    ((∑ a, counts a : ℕ) : ℝ)).div_const (Real.log 2)
  apply conv.congr
  intro t
  rw [Real.logb]
  ring

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ColorRate
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent binary label rates for a source of prescribed type -/

namespace OAI.Computability.MultitapeWeakETH

open MatrixMultiplication MatrixMultiplication.Foundation
open ConditionalPrefixWords StageHierarchyResources LabelHierarchyCounts
open Filter
open scoped BigOperators Topology Classical

private theorem color_room {M r : ℕ} (pos : 0 < colorBits M r) :
    2^(colorBits M r)*r^2 ≤ M := by
  have h : 2*(Nat.log 2 r+1) ≤ Nat.log 2 M := by unfold colorBits at pos; omega
  have nz : M ≠ 0 := by rintro rfl; simp [colorBits] at pos
  calc
    _ ≤ 2^(colorBits M r)*(2^(Nat.log 2 r+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) r).le 2)
    _ = 2^(Nat.log 2 M) := by
      rw [← pow_mul,← pow_add]; congr 1
      unfold colorBits; omega
    _ ≤ _ := Nat.pow_log_le_self 2 nz

private theorem binary_record_card (n : ℕ) :
    Fintype.card (LabelRecord (fun _ => Bool) n) = 2^n := by
  induction n with
  | zero => exact Fintype.card_punit
  | succ n ih => rw [pow_succ,← ih]; exact Fintype.card_prod _ _

/-- For sufficiently many repetitions the binary labels have the calculated
width on every coordinate. One fixed column-only coloring at each stage
realizes every tuple on a full source word of the prescribed type. -/
theorem exact_type_binary_labels {A : Type} [Fintype A] (counts : A → ℕ) (labels : ℕ → A → Bool)
    (depth t : ℕ) (separate : Function.Injective (labelRecordOf labels depth))
    (large : depth+1 < t*(∑ x, counts x)) :
    let r := t*(∑ x, counts x)
    let C := fun j : Fin depth => Fin (2^(colorBits (stageRefinementCount counts labels j t) r))
    ∃ color : (j : Fin depth) → (Fin r → Bool) → C j, ∀ target : (j : Fin depth) → C j,
      ∃ word : PopulationWords (Fin r) (fun x => t*counts x), ∀ j : Fin depth,
        color j (fun i => labels j (word.val i)) = target j := by
  intro r C
  apply exact_type_colors counts labels depth t separate C
  intro j
  let M := stageRefinementCount counts labels j t
  have pos : 0 < M := stageRefinementCount_pos counts labels j t
  have inhabitedPrefix (n : ℕ) : Nonempty (ExactPrefix counts labels n t (Fin r)) := by
    induction n with
    | zero => exact ⟨rootPrefixWord counts labels t (Fin r) (by simp [r,Finset.mul_sum])⟩
    | succ n ih =>
      obtain ⟨pre⟩ := ih
      exact ⟨appendCode pre ⟨0,stageRefinementCount_pos counts labels n t⟩⟩
  obtain ⟨pre⟩ := inhabitedPrefix j
  have cardWords : Fintype.card (Fin r → Bool) = 2^r := by simp
  have size : M ≤ 2^r := by
    rw [show M = stageRefinementCount counts labels j t from rfl,← conditionalFinset_card pre,← cardWords]
    exact Finset.card_le_univ _
  change (Fintype.card (ExactPrefix counts labels j t (Fin r))*Fintype.card (C j)) *
    ((Fintype.card (C j)-1)^M*(Fintype.card (C j))^(Fintype.card (Fin r → Bool)-M)) <
      (Fintype.card (C j))^Fintype.card (Fin r → Bool)
  simp only [C,Fintype.card_fin,cardWords]
  by_cases zero : colorBits M r = 0
  · dsimp only [M] at zero
    simp [zero,pos.ne']
  · apply coloring_budget_for_columns (j := j.val) (by positivity) _ _ size
      (color_room (Nat.pos_of_ne_zero zero)) (by dsimp [r]; omega)
    · apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      simp [binary_record_card,← pow_mul,Nat.mul_comm]
    · exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans
        ((Nat.pow_log_le_self 2 pos.ne').trans size)

theorem colorBits_rate {M r : ℕ → ℕ} {H : ℝ} (grow : Tendsto r atTop atTop)
    (rate : Tendsto (fun t => Real.logb 2 (M t) / (r t : ℝ)) atTop (𝓝 H)) :
    Tendsto (fun t => (colorBits (M t) (r t) : ℝ)/(r t : ℝ)) atTop (𝓝 H) := by
  have times := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp grow
  have vanishes : Tendsto (fun t => (2*Real.logb 2 (r t)+3)/(r t:ℝ)) atTop (𝓝 0) := by
    have logarithm := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp times
    have constant : Tendsto (fun t => (3:ℝ)/(r t:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop times
    have h := (((logarithm.div_const (Real.log 2)).const_mul 2).add constant)
    simp only [zero_div,mul_zero,add_zero] at h
    apply h.congr
    intro t
    simp only [Function.comp_apply,id_eq,Real.logb]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using rate.sub vanishes) rate
  · filter_upwards with t
    have h₁ := Nat.lt_floor_add_one (Real.logb 2 (M t))
    rw [← show ((2:ℕ):ℝ) = 2 by norm_num,Real.natFloor_logb_natCast] at h₁
    have h₂ := Real.natLog_le_logb (r t) 2
    have sub : Nat.log 2 (M t) ≤ colorBits (M t) (r t)+2*(Nat.log 2 (r t)+1) := by
      unfold colorBits; omega
    have realSub := Nat.cast_le (α := ℝ) |>.mpr sub
    push_cast at realSub h₁ h₂
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h₁,h₂,realSub]) (Nat.cast_nonneg _)
  · filter_upwards with t
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Real.natLog_le_logb (M t) 2)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EntropyRestriction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact-type realization of the finite entropy comparison -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset MatrixMultiplication.Foundation
open LabelHierarchyCounts StageHierarchyResources
open scoped BigOperators Classical

private theorem population_map {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (w : R → A) (f : A → B) (b : B) :
    wordPopulation (f ∘ w) b = pushforwardCounts (wordPopulation w) f b := by
  classical
  have count := sum_card_fiberwise_eq_card_filter (univ : Finset R) (univ.filter fun a => f a = b) w
  simpa only [pushforwardCounts,wordPopulation,Fintype.card_subtype,mem_filter,mem_univ,true_and,
    sum_filter,Function.comp_apply] using count.symm

/-- The pin alphabet on each spoke consists only of streams of its prescribed
marginal type. The demand wires have the independent binary widths obtained
from the conditional extension pools. All endpoint coincidences are allowed. -/
theorem exact_type_wire_restriction {K J A : Type} [Field K] [Fintype J] [Fintype A]
    (T : Tensor K J) (root : J) (Pin : J → Type) [∀ j, Fintype (Pin j)] (pin : ∀ j, A → Pin j)
    (counts : A → ℕ) (labels : ℕ → A → Bool) (depth t : ℕ)
    (separate : Function.Injective (labelRecordOf labels depth))
    (large : depth+1 < t*(∑ x, counts x)) (u v : Fin depth → J)
    (maps : ∀ j, Pin j → (wireNetwork (k := K) u v (fun _ => Bool)).Basis j → T.Basis j → K)
    (scalar : A → K) (nz : ∀ a, scalar a ≠ 0)
    (display : ∀ a, applyLocal (fun j => maps j (pin j a)) T.coeff =
      fun b => if b = edgeAssignment u v (fun j => labels j a) then scalar a else 0) :
    let r := t*∑ a, counts a
    let Stream := fun j => PopulationWords (Fin r) (fun q => t*pushforwardCounts counts (pin j) q)
    Restricts (tensorProduct (tensorFamilyProduct (fun _ : Fin r => T))
      (wireNetwork (fun _ : J => root) id Stream)) (wireNetwork u v
        (fun j => Fin (2^colorBits (stageRefinementCount counts labels j t) r))) := by
  intro r Stream
  let L (j : Fin depth) := Fin (2^colorBits (stageRefinementCount counts labels j t) r)
  let B := (wireNetwork (k := K) u v (fun _ => Bool)).Basis
  obtain ⟨color,allColors⟩ := exact_type_binary_labels counts labels depth t separate large
  choose words hits using allColors
  let chosen (s : (j : Fin depth) → L j) := (words s).val
  let index (j : J) (s : (e : Fin depth) → L e) : Stream j := by
    refine ⟨(pin j) ∘ chosen s,fun q => ?_⟩
    rw [population_map]
    unfold pushforwardCounts
    simp only [mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases h : pin j a = q <;> simp only [h,ite_true, if_true,ite_false, if_false,mul_zero]
    exact (words s).property a
  let read (j : J) (chunks : Fin r → B j) : (wireNetwork (k := K) u v L).Basis j :=
    ⟨fun e h => color e (fun i => (chunks i).1 e h), fun e h => color e (fun i => (chunks i).2 e h)⟩
  refine coded_wire_restriction T root B Pin Stream pin maps
    (fun a => edgeAssignment u v (fun j => labels j a)) scalar nz ?_ u v L chosen index
    (fun _ stream => stream.val) (fun _ _ _ => rfl) read ?_
  · intro a
    rw [display]
    funext z
    split <;> split <;> first | rfl | (rename_i h₁ h₂; exact False.elim (h₁ h₂)) | (rename_i h₁ h₂; exact False.elim (h₂ h₁))
  intro s j
  apply Prod.ext
  · funext e h
    exact hits s e
  · funext e h
    exact hits s e

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Grouping
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Regrouping a restriction along an arbitrary placement of its parties -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset
open scoped Classical BigOperators

variable {K V J : Type} [Field K] [Fintype V] [Fintype J]

/-- Grouping factors at the same site preserves every local restriction. -/
theorem group_restricts (f : V → J) {T U : Tensor K V} (h : Restricts T U) :
    Restricts (groupAt f T) (groupAt f U) := by
  classical
  obtain ⟨L,eq⟩ := h
  let m (j : J) (c : (groupAt f U).Basis j) (b : (groupAt f T).Basis j) :=
    ∏ v, if e : j = f v then L v (c v e) (b v e) else 1
  refine ⟨m,?_⟩
  funext c
  change (∑ b, (∏ j, m j (c j) (b j))*(groupAt f T).coeff b) = _
  change _ = U.coeff (fun v => c (f v) v rfl)
  rw [← eq]
  apply Fintype.sum_equiv (groupBasisEquiv f T.Basis)
  intro b
  change (∏ j, ∏ v, if e : j = f v then L v (c j v e) (b j v e) else 1)*_ = _*_
  congr 1
  rw [prod_comm]
  apply prod_congr rfl
  intro v _
  rw [prod_eq_single (f v)]
  · simp [groupBasisEquiv]
  · intro j _ hj
    simp [hj]
  · simp

theorem value_group_product (F : SpectralPoint K J) (f : V → J) (T U : Tensor K V) :
    F.value (groupAt f (tensorProduct T U)) = F.value (groupAt f T)*F.value (groupAt f U) :=
  (F.value_eq_of_mutual (restricts_of_reindex (groupProductEquiv f T U) (fun _ => rfl))).trans
    (F.value_tensorProduct _ _)

theorem value_group_family {R : Type} [Fintype R] (F : SpectralPoint K J) (f : V → J)
    (T : R → Tensor K V) :
    F.value (groupAt f (tensorFamilyProduct T)) = ∏ r, F.value (groupAt f (T r)) :=
  (F.value_eq_of_mutual (restricts_of_reindex (groupFamilyEquiv f T) (fun _ => rfl))).trans
    (F.value_tensorFamilyProduct _)

theorem value_group_wires {E : Type} [Fintype E] (F : SpectralPoint K J) (f : V → J)
    (a b : E → V) (B : E → Type) [∀ e, Fintype (B e)] :
    F.value (groupAt f (wireNetwork a b B)) = F.value (wireNetwork (f ∘ a) (f ∘ b) B) :=
  F.value_eq_of_mutual (restricts_of_reindex (groupWireEquiv (K := K) f a b B) (fun _ => rfl))

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EntropyPrice
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Paired-terminal entropy comparison at spectral wire distances -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset MatrixMultiplication MatrixMultiplication.Foundation
open LabelHierarchyCounts StageHierarchyResources ConditionalLabels Filter
open scoped BigOperators Topology Classical

private theorem stream_cost {K J P E L : Type} [Field K] [Fintype J] [Fintype P] [Nontrivial P]
    [Fintype E] [Fintype L] (F : SpectralPoint K P) (place : J → P) (root : J)
    (a b : E → J) (w : E → ℕ) (u v : L → J) (bits : L → ℕ) (r : ℕ)
    (Stream : J → Type) [∀ j, Fintype (Stream j)] (pos : ∀ j, 0 < Fintype.card (Stream j))
    (h : Restricts (tensorProduct (tensorFamilyProduct (fun _ : Fin r =>
        wireNetwork (k := K) a b (fun e => Fin (2^w e)))) (wireNetwork (fun _ : J => root) id Stream))
      (wireNetwork u v (fun j => Fin (2^bits j)))) :
    ∑ l, (bits l : ℝ)*F.wireDistance (place (u l)) (place (v l)) ≤
      r*(∑ e, (w e : ℝ)*F.wireDistance (place (a e)) (place (b e))) +
        ∑ j, Real.logb 2 (Fintype.card (Stream j))*F.wireDistance (place root) (place j) := by
  let S := ∑ e, (w e : ℝ)*F.wireDistance (place (a e)) (place (b e))
  have mono := NNReal.coe_le_coe.mpr (F.monotone (group_restricts place h))
  rw [value_group_product,value_group_family,prod_const,card_univ,Fintype.card_fin,
    value_group_wires,value_group_wires,value_group_wires,
    NNReal.coe_mul,NNReal.coe_pow,F.value_binary_wireNetwork,F.value_binary_wireNetwork,
    F.value_wireNetwork_eq_prod_rpow _ _ _ pos] at mono
  have spoke (j : J) : (Fintype.card (Stream j):ℝ)^F.wireDistance (place root) (place (id j)) =
      (2:ℝ)^(Real.logb 2 (Fintype.card (Stream j))*F.wireDistance (place root) (place j)) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num)
      (Nat.cast_pos.mpr (pos j))]
    rfl
  simp only [Function.comp_apply] at mono
  simp_rw [spoke] at mono
  rw [← Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at mono
  rw [mul_comm _ (r:ℝ)] at mono
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp mono

private theorem pin_rate {A B : Type} [Fintype A] [Fintype B] (counts : A → ℕ)
    (pos : 0 < ∑ a, counts a) (f : A → B) :
    let D := ∑ a, counts a
    let q := pushforwardCounts counts f
    Tendsto (fun t : ℕ => Real.logb 2 (Fintype.card
        (PopulationWords (Fin (t*D)) (fun b => t*q b))) / (t*D:ℕ)) atTop
      (𝓝 (finiteEntropy (((normalizedCountLaw counts pos).map f).mass) / Real.log 2)) := by
  intro D q
  have total : ∑ b, q b = D := pushforwardCounts_sum counts f
  have rate := (tendsto_log_multinomial_mul q (total ▸ pos)).div_const (Real.log 2)
  have prob (b) : ((normalizedCountLaw counts pos).map f).mass b = (q b:ℝ)/D := by
    simp only [FiniteLaw.map_mass,normalizedCountLaw_mass,q,pushforwardCounts,Nat.cast_sum,Finset.sum_div]
    apply sum_congr rfl
    intro x _
    by_cases h : f x = b <;> simp [h,D]
  rw [total,show (fun b => (q b:ℝ)/D) = _ from (funext prob).symm] at rate
  apply rate.congr
  intro t
  rw [populationWords_card,Real.logb,Nat.cast_mul]
  · ring
  · simp only [Fintype.card_fin,← mul_sum,total]



variable {K J P E A : Type} [Field K] [Fintype J] [Fintype P] [Nontrivial P] [Fintype E] [Fintype A]

/-- The spectral price of an exact-type source in terms of the actual
conditional information exposed by its successive binary coordinates. -/
theorem paired_entropy_counts (F : SpectralPoint K P) (place : J → P) (root : J) (a b : E → J) (w : E → ℕ)
    (Pin : J → Type) [∀ j, Fintype (Pin j)] (pin : ∀ j, A → Pin j)
    (counts : A → ℕ) (positive : 0 < ∑ x, counts x) (labels : ℕ → A → Bool) (depth : ℕ)
    (separate : Function.Injective (labelRecordOf labels depth)) (u v : Fin depth → J)
    (maps : ∀ j, Pin j → (wireNetwork (k := K) u v (fun _ => Bool)).Basis j →
      (wireNetwork (k := K) a b (fun e => Fin (2^w e))).Basis j → K)
    (scalar : A → K) (nz : ∀ x, scalar x ≠ 0)
    (display : ∀ x, applyLocal (fun j => maps j (pin j x))
      (wireNetwork a b (fun e => Fin (2^w e))).coeff =
      fun z => if z = edgeAssignment u v (fun j => labels j x) then scalar x else 0) :
    let p := normalizedCountLaw counts positive
    (∑ l : Fin depth, (FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy l /
      Real.log 2 * F.wireDistance (place (u l)) (place (v l))) ≤
      ∑ e, (w e:ℝ)*F.wireDistance (place (a e)) (place (b e)) +
        ∑ j, finiteEntropy ((p.map (pin j)).mass)/Real.log 2 * F.wireDistance (place root) (place j) := by
  intro p
  let D := ∑ x, counts x
  let r (t : ℕ) := t*D
  let T := wireNetwork (k := K) a b (fun e => Fin (2^w e))
  let bits (t : ℕ) (l : Fin depth) := colorBits (stageRefinementCount counts labels l t) (r t)
  let Stream (t : ℕ) (j : J) :=
    PopulationWords (Fin (r t)) (fun q => t*pushforwardCounts counts (pin j) q)
  have grow : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun t => Nat.le_mul_of_pos_right t positive) tendsto_id
  have given (l : Fin depth) : Tendsto (fun t => (bits t l:ℝ)/(r t:ℝ)) atTop
      (𝓝 ((FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy l / Real.log 2)) := by
    apply colorBits_rate grow
    simpa only [r,D,Nat.cast_mul] using extension_entropy_limit counts positive labels depth l
  have paid (j : J) := pin_rate counts positive (pin j)
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum univ fun l _ => (given l).mul_const (F.wireDistance (place (u l)) (place (v l))))
    (tendsto_const_nhds.add (tendsto_finsetSum univ fun j _ =>
      (paid j).mul_const (F.wireDistance (place root) (place j))))
  filter_upwards [grow.eventually_gt_atTop (depth+1)] with t ht
  have card (j : J) : Fintype.card (Stream t j) =
      Nat.multinomial univ (fun q => t*pushforwardCounts counts (pin j) q) :=
    populationWords_card _ (by simp [r,D,← mul_sum,pushforwardCounts_sum])
  have restriction := exact_type_wire_restriction T root Pin pin counts labels depth t separate ht u v
    maps scalar nz display
  have h := stream_cost F place root a b w u v (bits t) (r t) (Stream t)
    (fun j => (card j) ▸ Nat.multinomial_pos _ _) restriction
  have pos : (0:ℝ) < r t := Nat.cast_pos.mpr (by omega)
  have hdiv := div_le_div_of_nonneg_right h pos.le
  rw [add_div,mul_div_cancel_left₀ _ pos.ne',sum_div,sum_div] at hdiv
  convert hdiv using 1 <;> first | (with_reducible_and_instances rfl) | (apply_rules [congrArg₂ (· + ·), sum_congr rfl, Eq.refl] <;> intros <;> dsimp only [D,r,Stream] <;> ring)

private theorem law_eq_of_mass (p q : FiniteLaw A) (h : p.mass = q.mass) : p = q := by
  cases p
  cases q
  congr

/-- The paired-terminal entropy inequality for every finite source law on
its possible payloads. Bit labels may be exposed in any separating order.
The distances are those of one common spectral point. -/
theorem paired_entropy (F : SpectralPoint K P) (place : J → P) (root : J) (a b : E → J) (w : E → ℕ)
    (Pin : J → Type) [∀ j, Fintype (Pin j)] (pin : ∀ j, A → Pin j)
    (p : FiniteLaw A) (labels : ℕ → A → Bool) (depth : ℕ)
    (separate : Function.Injective (labelRecordOf labels depth)) (u v : Fin depth → J)
    (maps : ∀ j, Pin j → (wireNetwork (k := K) u v (fun _ => Bool)).Basis j →
      (wireNetwork (k := K) a b (fun e => Fin (2^w e))).Basis j → K)
    (scalar : A → K) (nz : ∀ x, scalar x ≠ 0)
    (display : ∀ x, applyLocal (fun j => maps j (pin j x))
      (wireNetwork a b (fun e => Fin (2^w e))).coeff =
      fun z => if z = edgeAssignment u v (fun j => labels j x) then scalar x else 0) :
    (∑ l : Fin depth, (FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy l /
      Real.log 2 * F.wireDistance (place (u l)) (place (v l))) ≤
      ∑ e, (w e:ℝ)*F.wireDistance (place (a e)) (place (b e)) +
        ∑ j, finiteEntropy ((p.map (pin j)).mass)/Real.log 2 * F.wireDistance (place root) (place j) := by
  classical
  obtain ⟨q,close⟩ := exists_rational_law_sequence p
  have cond (l : Fin depth) :
      Tendsto (fun t => (FiniteLabelHierarchy.ofLawLabels (q t).toFiniteLaw labels depth).refinementEntropy l)
        atTop (𝓝 ((FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy l)) := by
    simp only [refinementEntropy_eq_prefix_difference _ labels depth l l.isLt]
    exact (tendsto_map_entropy close (labelRecordOf labels (l.val+1))).sub
      (tendsto_map_entropy close (labelRecordOf labels l.val))
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum univ fun l _ => ((cond l).div_const (Real.log 2)).mul_const (F.wireDistance (place (u l)) (place (v l))))
    (tendsto_const_nhds.add (tendsto_finsetSum univ fun j _ =>
      ((tendsto_map_entropy close (pin j)).div_const (Real.log 2)).mul_const (F.wireDistance (place root) (place j))))
  filter_upwards with t
  obtain ⟨counts,pos,mass,_⟩ := (q t).exists_exactWords_entropy_limit
  have equal : normalizedCountLaw counts pos = (q t).toFiniteLaw :=
    law_eq_of_mass _ _ (funext mass)
  have bound := paired_entropy_counts F place root a b w Pin pin counts pos labels depth separate u v
    maps scalar nz display
  dsimp only at bound
  rw [equal] at bound
  exact bound

/-- Lemma 3.2 on a finite network with a distinguished root site. Its
placement includes the root, which may be an isolated vertex. Marginal
entropies are charged per vertex, even for coinciding placed vertices. -/
theorem paired_entropy_at_placement {X : Type} [PseudoMetricSpace X]
    (realizable : VPVNP.WireGeometry.RealizableConfigurations K X) (place : J → X) (root : J) (a b : E → J) (w : E → ℕ)
    (Pin : J → Type) [∀ j, Fintype (Pin j)] (pin : ∀ j, A → Pin j)
    (p : FiniteLaw A) (labels : ℕ → A → Bool) (depth : ℕ)
    (separate : Function.Injective (labelRecordOf labels depth)) (u v : Fin depth → J)
    (maps : ∀ j, Pin j → (wireNetwork (k := K) u v (fun _ => Bool)).Basis j →
      (wireNetwork (k := K) a b (fun e => Fin (2^w e))).Basis j → K)
    (scalar : A → K) (nz : ∀ x, scalar x ≠ 0)
    (display : ∀ x, applyLocal (fun j => maps j (pin j x))
      (wireNetwork a b (fun e => Fin (2^w e))).coeff =
      fun z => if z = edgeAssignment u v (fun j => labels j x) then scalar x else 0) :
    (∑ l : Fin depth, (FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy l /
      Real.log 2 * dist (place (u l)) (place (v l))) ≤
      ∑ e, (w e:ℝ)*dist (place (a e)) (place (b e)) +
        ∑ j, finiteEntropy ((p.map (pin j)).mass)/Real.log 2 * dist (place root) (place j) := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨W⟩ := realizable (Fintype.card J) (place ∘ e.symm)
  let loc (j : J) := W.label (e j)
  have distance (i j : J) : dist (place i) (place j) = W.scale * W.spectrum.wireDistance (loc i) (loc j) := by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,loc] using W.distances (e i) (e j)
  have h := paired_entropy W.spectrum loc root a b w Pin pin p labels depth separate u v maps scalar nz display
  have scaled := mul_le_mul_of_nonneg_left h W.scale_pos.le
  simp_rw [distance,mul_left_comm _ W.scale _,← mul_sum,← mul_add]
  exact scaled

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BitRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The individual and total rates of the retained payload bits -/

namespace OAI.Computability.MultitapeWeakETH

open Finset MatrixMultiplication.Foundation
open scoped BigOperators Classical
noncomputable section

variable {A : Type} [Fintype A] {L : ℕ}

omit [Fintype A] in
private theorem bit_eq_of_record (labels : ℕ → A → Bool) (depth : ℕ) (a b : A)
    (equal : labelRecordOf labels depth a = labelRecordOf labels depth b) :
    ∀ i < depth, labels i a = labels i b := by
  induction depth with
  | zero => simp
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact ih (congrArg Prod.fst equal) i h
    · exact congrArg Prod.snd equal

omit [Fintype A] in
theorem payload_separates (word : A → Fin (2^L)) (inj : Function.Injective word) :
    Function.Injective (labelRecordOf (payloadLabels word) L) := by
  intro a b h
  apply inj
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · exact bit_eq_of_record _ _ _ _ h i hi
  · have bound : 2^L ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((word a).isLt.trans_le bound),
      Nat.testBit_eq_false_of_lt ((word b).isLt.trans_le bound)]

theorem bitRate_range (p : FiniteLaw A) (labels : ℕ → A → Bool) (depth : ℕ) (i : Fin depth) :
    0 ≤ bitRate p labels depth i ∧ bitRate p labels depth i ≤ 1 := by
  unfold bitRate
  rw [FiniteLabelHierarchy.ofLawLabels_refinementEntropy_eq _ _ _ _ i.isLt]
  let pre := p.map (labelRecordOf labels i)
  let q r := (p.conditional (labelRecordOf labels i) r).map (labels i)
  have hi (r) : finiteEntropy (q r).mass ≤ Real.log 2 := by
    simpa using (q r).entropy_le_log_card
  constructor
  · exact div_nonneg (sum_nonneg fun r _ => mul_nonneg (pre.nonneg r) (q r).entropy_nonneg) (by positivity)
  · apply (div_le_one (by positivity : 0 < Real.log 2)).mpr
    calc
      _ ≤ ∑ r, pre.mass r * Real.log 2 := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hi r) (pre.nonneg r)
      _ = _ := by rw [← sum_mul,pre.total,one_mul]

theorem sum_bitRate [Nonempty A] (word : A → Fin (2^L)) (inj : Function.Injective word) :
    ∑ i, bitRate (FiniteLaw.uniform A) (payloadLabels word) L i = Real.logb 2 (Fintype.card A) := by
  simp only [bitRate,← sum_div,Real.logb]
  rw [Fin.sum_univ_eq_sum_range,FiniteLabelHierarchy.ofLawLabels_refinementEntropy_sum _ _ _ (payload_separates word inj),
    FiniteLaw.uniform_entropy]

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Capacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantitative upper estimate for a small folded graph -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork
noncomputable section

/-- If P / √log P is at most x² m, the three placement costs together
are at most a constant times x n. The constants use only the fixed fold
ratio, degree, width factor and entropy budget. -/
theorem small_graph_cost {W D K R F x n b m N P H : ℝ}
    (hW : 0 ≤ W) (hD : 0 ≤ D) (hK : 0 ≤ K) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hx : 0 ≤ x) (xle : x ≤ 1) (hn : 0 ≤ n) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hN : 0 < N) (hP : 0 ≤ P) (hH : 0 ≤ H) (hlog : 1 ≤ Real.log P)
    (graph : P/Real.sqrt (Real.log P) ≤ x^2*m)
    (fold : m ≤ R*N) (pad : m*b ≤ 2*n) (mask : H ≤ F*n) :
    let E := K*P/Real.log P
    W*b*Real.sqrt (D*P)*Real.sqrt E + Real.sqrt (4*b*(n+H))*Real.sqrt E +
      n*Real.sqrt (12*E/N) ≤ costCoefficient W D K R F*x*n := by
  intro E
  have logpos : 0 < Real.log P := by linarith
  have den : 0 < Real.sqrt (Real.log P) := Real.sqrt_pos.mpr logpos
  have Epos : 0 ≤ E := by dsimp [E] <;> positivity
  have sq : x^2 ≤ x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr xle)]
  have cap : E ≤ K*x^2*m := by
    rw [mul_assoc]
    apply (show E = K*(P/Real.log P) by dsimp [E] <;> ring).le.trans
    apply mul_le_mul_of_nonneg_left _ hK
    apply le_trans _ graph
    exact div_le_div_of_nonneg_left hP den (Real.sqrt_le_self_iff.mpr (Or.inr hlog))
  have supply : W*b*Real.sqrt (D*P)*Real.sqrt E ≤ (2*W*Real.sqrt D*Real.sqrt K)*x*n := by
    have identity : Real.sqrt (D*P)*Real.sqrt E =
        Real.sqrt D*Real.sqrt K*(P/Real.sqrt (Real.log P)) := by
      rw [Real.sqrt_mul hD,show E = K*P/Real.log P by rfl,Real.sqrt_div (mul_nonneg hK hP),Real.sqrt_mul hK]
      field_simp
      rw [Real.sq_sqrt hP]
      ring
    calc
      _ = (W*Real.sqrt D*Real.sqrt K)*b*(P/Real.sqrt (Real.log P)) := by
        rw [mul_assoc (W*b),identity]; ring
      _ ≤ (W*Real.sqrt D*Real.sqrt K)*b*(x^2*m) := by gcongr
      _ = (W*Real.sqrt D*Real.sqrt K)*x^2*(m*b) := by ring
      _ ≤ (W*Real.sqrt D*Real.sqrt K)*x*(2*n) := by gcongr
      _ = _ := by ring
  have center : Real.sqrt (4*b*(n+H))*Real.sqrt E ≤ Real.sqrt (8*(1+F)*K)*x*n := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ ≤ Real.sqrt ((4*b*(n+F*n))*(K*x^2*m)) := by gcongr
      _ = Real.sqrt ((4*(1+F)*K*x^2*n)*(m*b)) := by congr 1; ring
      _ ≤ Real.sqrt ((4*(1+F)*K*x^2*n)*(2*n)) := by gcongr
      _ = Real.sqrt ((8*(1+F)*K)*(x*n)^2) := by congr 1; ring
      _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]; ring
  have terminals : Real.sqrt (12*E/N) ≤ Real.sqrt (12*K*R)*x := by
    have top : 12*E ≤ (12*K*R*x^2)*N := by
      calc
        _ ≤ 12*(K*x^2*m) := by gcongr
        _ ≤ 12*(K*x^2*(R*N)) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ Real.sqrt ((12*K*R)*x^2) := Real.sqrt_le_sqrt ((div_le_iff₀ hN).mpr top)
      _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hx]
  have last := mul_le_mul_of_nonneg_left terminals hn
  unfold costCoefficient
  linarith only [supply,center,last]

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Trace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The head-motion and pigeonhole parts of the coarse trace lemma -/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication

theorem recordBlocks_decode {heads epochs b : ℕ} (hb : 0 < b)
    (pos : Fin heads → ℕ → ℤ) (step : ∀ i t, |pos i (t+1) - pos i t| ≤ 1)
    (j : Fin epochs) (i : Fin heads) :
    ((recordBlocks epochs b hb pos step j i).val : ℤ) - 1 =
      pos i ((j.val+1)*b)/(b:ℤ) - pos i (j.val*b)/(b:ℤ) := by
  have hd := abs_le.mp (epoch_blocks hb (pos i) (step i) (j.val*b) b le_rfl)
  simp only [recordBlocks, Nat.succ_mul]
  omega

/-- A single recorded trace retains the asserted fraction of all selected inputs. -/
theorem most_frequent_trace {I : Type*} {heads epochs : ℕ} (inputs : Finset I)
    (record : I → TraceCode heads epochs) :
    ∃ code, inputs.card ≤ 3^(heads*epochs) * (inputs.filter (fun i => record i = code)).card := by
  classical
  let count (code : TraceCode heads epochs) := (inputs.filter fun i => record i = code).card
  obtain ⟨best,_,maximal⟩ := Finset.exists_max_image Finset.univ count Finset.univ_nonempty
  refine ⟨best,?_⟩
  calc
    inputs.card = ∑ code, count code := Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : TraceCode heads epochs, count best :=
      Finset.sum_le_sum fun i _ => maximal i (Finset.mem_univ _)
    _ = _ := by simp [pow_mul,count,TraceCode]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Epoch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Locality of a witness for an epoch

An epoch can be replayed on any tapes with the specified contents on its
participating blocks. The other absolute cells keep their original symbols.
-/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication

variable {A Q I : Type}

theorem AgreesOn.same_reads {cells : I → Set ℤ} {a b : TM.Config A Q I}
    (matchAB : AgreesOn cells a b) (inside : ∀ i, (a.tape i).pos ∈ cells i) :
    (fun i => (a.tape i).view 0) = fun i => (b.tape i).view 0 := by
  funext i
  have eq := matchAB.contents i _ (inside i)
  simpa [TM.Tape.absolute, matchAB.heads i] using eq

theorem replay_step (rule : TM.Rule A Q I) {cells : I → Set ℤ} {a b a' : TM.Config A Q I}
    (matchAB : AgreesOn cells a b) (inside : ∀ i, (a.tape i).pos ∈ cells i)
    (step : TM.advance rule a = some a') :
    ∃ b', TM.advance rule b = some b' ∧ AgreesOn cells a' b' ∧
      ∀ i z, z ∉ cells i → (b'.tape i).absolute z = (b.tape i).absolute z := by
  obtain ⟨q,ops,h,ha⟩ : ∃ q ops, rule a.pc (fun i => (a.tape i).view 0) = some (q,ops) ∧
      a' = ⟨q,fun i => (a.tape i).apply (ops i)⟩ := by
    cases e : rule a.pc (fun i => (a.tape i).view 0) with
    | none => simp [TM.advance,e] at step
    | some qo =>
      obtain ⟨q,ops⟩ := qo
      exact ⟨q,ops,rfl,by simpa [TM.advance,e] using step.symm⟩
  have hb := h
  rw [matchAB.state,matchAB.same_reads inside] at hb
  subst a'
  refine ⟨⟨q,fun i => (b.tape i).apply (ops i)⟩,by simp [TM.advance,hb],⟨rfl,?_,?_⟩,?_⟩
  · intro i
    simp [TM.Tape.apply, matchAB.heads i]
  · intro i z hz
    simp only [TM.Tape.absolute_apply,matchAB.heads i,matchAB.contents i z hz]
  · intro i z hz
    have ne : z ≠ (b.tape i).pos := fun eq => hz (eq ▸ (matchAB.heads i ▸ inside i))
    simp [TM.Tape.absolute_apply,ne]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Deadline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Freezing complete machine configurations at the physical deadline -/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication

/-- A controller that has not yet observed a halt follows precisely the
unfrozen sequence of tape transitions. -/
theorem frozen_running_iff (M : Machine) (coins : ℕ → M.Choice) (init : Config M)
    (t : ℕ) (cfg : Config M) :
    frozenRun M coins init t = .running cfg ↔ run M coins init t = some cfg := by
  induction t generalizing cfg with
  | zero => simp [frozenRun,run]
  | succ t ih =>
    cases h : frozenRun M coins init t with
    | running p =>
      have hp := (ih p).mp h
      cases e : TM.advance (M.rule (coins t)) p <;> simp [run,frozenRun,h,freezeStep,hp,e]
    | halted p =>
      have hp : run M coins init t = none := by
        cases e : run M coins init t with
        | none => rfl
        | some v => have contra := (ih v).mpr e; simp [h] at contra
      simp [run,frozenRun,h,freezeStep,hp]

/-- The frozen configuration first observes the halt test at some u
strictly before its number of tests. All later steps preserve that exact
configuration, including tape contents and head positions. -/
theorem frozen_halted_iff (M : Machine) (coins : ℕ → M.Choice) (init : Config M)
    (t : ℕ) (cfg : Config M) :
    frozenRun M coins init t = .halted cfg ↔ ∃ u < t, run M coins init u = some cfg ∧
      TM.advance (M.rule (coins u)) cfg = none := by
  induction t with
  | zero => simp [frozenRun]
  | succ t ih =>
    have split : (∃ u < t+1, run M coins init u = some cfg ∧ TM.advance (M.rule (coins u)) cfg = none) ↔
        frozenRun M coins init t = .halted cfg ∨
        (frozenRun M coins init t = .running cfg ∧ TM.advance (M.rule (coins t)) cfg = none) := by
      rw [ih,frozen_running_iff]
      constructor
      · rintro ⟨u,hu,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with lt | rfl
        · exact Or.inl ⟨u,lt,h⟩
        · exact Or.inr h
      · rintro (⟨u,lt,h⟩ | h)
        · exact ⟨u,by omega,h⟩
        · exact ⟨t,by omega,h⟩
    rw [split]
    cases h : frozenRun M coins init t with
    | halted p => simp [frozenRun,h,freezeStep]
    | running p =>
      cases e : TM.advance (M.rule (coins t)) p with
      | none =>
        simp only [frozenRun,h,freezeStep,e,Phase.halted.injEq,reduceCtorEq,false_or,Phase.running.injEq]
        exact ⟨fun eq => ⟨eq,eq ▸ e⟩,And.left⟩
      | some next =>
        simp only [frozenRun,h,freezeStep,e,reduceCtorEq,false_or,Phase.running.injEq,false_iff,not_and]
        rintro rfl
        simp [e]

/-- Testing through T, including time zero, takes T+1 halt tests. The
machine pays for at most T moves. The final test supplies the output state. -/
theorem timely_frozen_iff (M : Machine) {n T : ℕ} (seed : Fin (T+1) → M.Choice)
    (x y out : Word n) :
    timely M T seed x y out ↔ ∃ cfg, frozenRun M
      (fun j => seed ⟨min j T,Nat.lt_succ_of_le (min_le_right ..)⟩) (initial M x y) (T+1) =
        .halted cfg ∧ M.accepts cfg.pc = true ∧ writes M cfg out := by
  simp only [frozen_halted_iff]
  constructor
  · rintro ⟨t,ht,cfg,runAt,stop,good⟩
    exact ⟨cfg,⟨t,Nat.lt_succ_of_le ht,runAt,by simpa only [min_eq_left ht] using stop⟩,good⟩
  · rintro ⟨cfg,⟨t,ht,runAt,stop⟩,good⟩
    have le := Nat.le_of_lt_succ ht
    exact ⟨t,le,cfg,runAt,by simpa only [min_eq_left le] using stop,good⟩

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Gluing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing a tape block between consecutive uses in a fixed trace -/

namespace OAI.Computability.MultitapeWeakETH

namespace BlockHistory

variable {I B Q : Type*} (uses : ℕ → I → Prop) [∀ t i, Decidable (uses t i)]

/-- At most one later epoch can consume a given block from the same producer. -/
theorem unique_consumer {j t u : ℕ} {i : I} (ht : uses t i) (hu : uses u i)
    (a : previous uses t i = some j) (b : previous uses u i = some j) : t = u := by
  obtain ⟨jt,_,endT⟩ := (previous_eq_some uses).mp a
  obtain ⟨ju,_,endU⟩ := (previous_eq_some uses).mp b
  rcases lt_trichotomy t u with h | h | h
  · exact (endU t jt h ht).elim
  · exact h
  · exact (endT u ju h hu).elim

end BlockHistory
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TraceNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The network of consecutive block uses in a fixed schedule

A key can denote a tape block or the boundary controller. Each stage lists
the keys it touches. One wire goes from a key's producer to its next
consumer. Initial values enter the first use through the local relation.
The ambient address space can be infinite.
-/

namespace OAI.Computability.MultitapeWeakETH.TraceNetwork

open scoped Classical
noncomputable section

variable {I : Type} {V n b : ℕ} (touch : Fin V → Finset I)

namespace Edge
variable {touch}

theorem ext_dst {e f : Edge touch} (hd : e.dst = f.dst) (hk : e.key = f.key) : e = f := by
  apply Subtype.ext
  apply Sigma.ext hd
  cases e with | mk p _ =>
    cases f with | mk q _ =>
      cases p with | mk t i =>
        cases q with | mk u j =>
          change t = u at hd
          subst u
          exact heq_of_eq (Subtype.ext hk)

theorem ext_src {e f : Edge touch} (hs : e.src = f.src) (hk : e.key = f.key) : e = f := by
  apply ext_dst _ hk
  apply Fin.ext
  have last := e.previous
  rw [hs,hk] at last
  exact BlockHistory.unique_consumer _ ((uses_time ..).mpr (hk ▸ e.at_dst))
    ((uses_time ..).mpr f.at_dst) last f.previous
end Edge

variable (width : I → ℕ) (input output : Fin (n ⌈/⌉ b) ↪ Fin V)

theorem degree_le (v : Fin V) :
    (network touch width input output).degree v ≤ 2*(touch v).card := by
  classical
  let G := network touch width input output
  let E := (edgeEquiv touch).symm
  have srcMem (e : Fin G.edges) (h : G.src e = v) : (E e).key ∈ touch v :=
    h ▸ (E e).at_src
  have dstMem (e : Fin G.edges) (h : G.dst e = v) : (E e).key ∈ touch v :=
    h ▸ (E e).at_dst
  let S (i : {e : Fin G.edges // G.src e = v}) : ↥(touch v) := ⟨(E i.val).key,srcMem i.val i.property⟩
  let D (i : {e : Fin G.edges // G.dst e = v}) : ↥(touch v) := ⟨(E i.val).key,dstMem i.val i.property⟩
  have s : Function.Injective S := fun i j eq => Subtype.ext (E.injective (Edge.ext_src
    (i.property.trans j.property.symm) (congrArg Subtype.val eq)))
  have d : Function.Injective D := fun i j eq => Subtype.ext (E.injective (Edge.ext_dst
    (i.property.trans j.property.symm) (congrArg Subtype.val eq)))
  have h := Nat.add_le_add (Fintype.card_le_of_injective S s) (Fintype.card_le_of_injective D d)
  change G.degree v ≤ _
  simp only [Fintype.card_subtype,Fintype.card_coe] at h
  simp only [two_mul,Network.degree]
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  congr 2 <;> ext <;> simp

/-- Increasing the number of stages never increases the degree at a given stage. -/
theorem bounded (D : ℕ) (arity : ∀ v, 2*(touch v).card ≤ D)
    (sizes : ∀ i, width i ≤ D*b) : (network touch width input output).Bounded D :=
  ⟨fun v => (degree_le touch width input output v).trans (arity v),fun _ => sizes _⟩

local notation "G" => network touch width input output
local notation "E" => Equiv.symm (edgeEquiv touch)

variable (init : (i : I) → Word (width i)) (legal : Stage touch width input output)

/-- A local witness at each stage glues precisely when each consumer reads the last
write and first uses read the initialized value. -/
theorem attains_iff_compatible (x out : Word n) :
    (G).Attains (tables touch width input output init legal) x out ↔
    ∃ before after : Values touch width,
      (∀ v, legal v (before v) (after v) (fun i => x i.val) (fun i => out i.val)) ∧
      (∀ v (k : ↥(touch v)), prev touch v.val k.val = none → before v k = init k.val) ∧
      ∀ e : Edge touch, before e.dst ⟨e.key,e.at_dst⟩ = after e.src ⟨e.key,e.at_src⟩ := by
  constructor
  · rintro ⟨labels,atVertex⟩
    choose before after rule first inc sent using atVertex
    refine ⟨before,after,rule,first,?_⟩
    intro e
    obtain ⟨j,rfl⟩ := (E).surjective e
    exact (inc ((G).dst j) j rfl).symm.trans (sent ((G).src j) j rfl)
  · rintro ⟨before,after,rule,first,agree⟩
    refine ⟨fun j => after (E j).src ⟨(E j).key,(E j).at_src⟩,fun v =>
      ⟨before v,after v,rule v,first v,?_,?_⟩⟩
    · rintro j rfl
      exact (agree (E j)).symm
    · rintro j rfl
      rfl

variable {touch width init}

private theorem memory_some (after : Values touch width) {t : ℕ} {u : Fin V} {i : I}
    (h : prev touch t i = some u.val) (hi : i ∈ touch u) :
    memory touch width init after t i = after u ⟨i,hi⟩ := by
  have ex : ∃ z : Fin V, prev touch t i = some z.val := ⟨u,h⟩
  rw [memory,dite_eq_left ex]
  have eu : ex.choose = u := Fin.ext (Option.some.inj (ex.choose_spec.symm.trans h))
  cases eu
  rfl

private theorem memory_none (after : Values touch width) {t : ℕ} {i : I}
    (h : prev touch t i = none) : memory touch width init after t i = init i := by
  simp [memory,h]

private theorem memory_update (after : Values touch width) (v : Fin V) (k : ↥(touch v)) :
    memory touch width init after (v.val+1) k.val = after v k :=
  memory_some after (by simp [prev,BlockHistory.previous,(uses_time ..).mpr k.property]) k.property

private theorem memory_skip (after : Values touch width) (v : Fin V) (i : I) (hi : i ∉ touch v) :
    memory touch width init after (v.val+1) i = memory touch width init after v.val i := by
  have same : prev touch (v.val+1) i = prev touch v.val i := by
    simp [prev,BlockHistory.previous,hi]
  unfold memory
  split <;> split
  · rename_i a b
    have eq : a.choose = b.choose :=
      Fin.ext (Option.some.inj (a.choose_spec.symm.trans (same.trans b.choose_spec)))
    have matchVal (u w : Fin V) (h : u = w) (hu : i ∈ touch u) (hw : i ∈ touch w) :
        after u ⟨i,hu⟩ = after w ⟨i,hw⟩ := by subst w; rfl
    exact matchVal _ _ eq _ _
  · rename_i a b
    exact (b ⟨a.choose,same ▸ a.choose_spec⟩).elim
  · rename_i a b
    exact (a ⟨b.choose,same.symm ▸ b.choose_spec⟩).elim
  · rfl

variable (touch width init)

/-- The wire labels of the finite network describe exactly the sequential
histories of the initialized memory, with every unaccessed key preserved. -/
theorem attains_iff_history (x out : Word n) :
    (G).Attains (tables touch width input output init legal) x out ↔
    ∃ mem : ℕ → (i : I) → Word (width i), mem 0 = init ∧
      ∀ v : Fin V, legal v (fun k => mem v.val k.val) (fun k => mem (v.val+1) k.val)
          (fun i => x i.val) (fun i => out i.val) ∧
        ∀ i, i ∉ touch v → mem (v.val+1) i = mem v.val i := by
  rw [attains_iff_compatible]
  constructor
  · rintro ⟨before,after,rule,first,agree⟩
    let mem := memory touch width init after
    refine ⟨mem,funext (fun _ => memory_none _ rfl),fun v => ⟨?_, memory_skip after v⟩⟩
    have inEq (k : ↥(touch v)) : mem v.val k.val = before v k := by
      cases h : prev touch v.val k.val with
      | none => exact (memory_none after h).trans (first v k h).symm
      | some j =>
        obtain ⟨hj,hk⟩ := ((BlockHistory.previous_eq_some _).mp h).2.1
        let e : Edge touch := ⟨⟨v,k⟩,⟨⟨j,hj⟩,h⟩⟩
        exact (memory_some after e.previous e.at_src).trans (agree e).symm
    rw [show (fun k : ↥(touch v) => mem v.val k.val) = before v from funext inEq,
      show (fun k : ↥(touch v) => mem (v.val+1) k.val) = after v from funext (memory_update after v)]
    exact rule v
  · rintro ⟨mem,start,stages⟩
    let after : Values touch width := fun v k => mem (v.val+1) k.val
    have track (t : ℕ) (ht : t ≤ V) (i : I) : memory touch width init after t i = mem t i := by
      induction t with
      | zero => exact (memory_none after rfl).trans (congrFun start.symm i)
      | succ t ih =>
        let v : Fin V := ⟨t,by omega⟩
        by_cases active : i ∈ touch v
        · exact memory_update after v ⟨i,active⟩
        · exact (memory_skip after v i active).trans ((ih (by omega)).trans ((stages v).2 i active).symm)
    refine ⟨fun v k => mem v.val k.val,after,fun v => (stages v).1,?_,?_⟩
    · intro v k h
      exact (track _ v.isLt.le k.val).symm.trans (memory_none after h)
    · intro e
      exact (track _ e.dst.isLt.le e.key).symm.trans (memory_some after e.previous e.at_src)


/-- Typed registers can be packed independently into the binary wire alphabets.
Decoding the same word at both ends of a wire preserves agreement. -/
theorem exists_typed_tables (F : I → Type) (pack : (i : I) → F i ↪ Word (width i))
    (start : (i : I) → F i)
    (step : (v : Fin V) → ((i : ↥(touch v)) → F i.val) → ((i : ↥(touch v)) → F i.val) →
      ((G).localBits input v → Bool) → ((G).localBits output v → Bool) → Prop) :
    ∃ R : (G).Relation, ∀ x out, (G).Attains R x out ↔
      ∃ mem : ℕ → (i : I) → F i, mem 0 = start ∧ ∀ v : Fin V,
        step v (fun k => mem v.val k.val) (fun k => mem (v.val+1) k.val)
          (fun k => x k.val) (fun k => out k.val) ∧
        ∀ i, i ∉ touch v → mem (v.val+1) i = mem v.val i := by
  let (i : I) : Nonempty (F i) := ⟨start i⟩
  let unpack (i : I) := Function.invFun (pack i)
  have left (i : I) (z : F i) : unpack i (pack i z) = z := Function.leftInverse_invFun (pack i).injective _
  let encoded : Stage touch width input output := fun v a b =>
    step v (fun i => unpack i.val (a i)) (fun i => unpack i.val (b i))
  refine ⟨tables touch width input output (fun i => pack i (start i)) encoded,fun x out => ?_⟩
  rw [attains_iff_history]
  constructor
  · rintro ⟨mem,initial,stages⟩
    exact ⟨fun t i => unpack i (mem t i),funext (fun i => by simp [initial,left]),fun v =>
      ⟨(stages v).1,fun i hi => congrArg (unpack i) ((stages v).2 i hi)⟩⟩
  · rintro ⟨mem,initial,stages⟩
    exact ⟨fun t i => pack i (mem t i),by simp [initial],fun v =>
      ⟨by simpa only [encoded,left] using (stages v).1,
       fun i hi => congrArg (pack i) ((stages v).2 i hi)⟩⟩

end
end OAI.Computability.MultitapeWeakETH.TraceNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalBlocks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape-block alphabets and the participating blocks of each stage -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open IntegerMultiplication
open scoped Classical
noncomputable section

variable (M : Machine)

attribute [local instance] OAI.Computability.MultitapeWeakETH.PhysicalBlocks.instFintypeTapes
attribute [local instance] OAI.Computability.MultitapeWeakETH.PhysicalBlocks.instFintypeAlphabet
attribute [local instance] OAI.Computability.MultitapeWeakETH.PhysicalBlocks.instFintypeState
theorem epochKeys_card (base : M.Tapes → ℤ) :
    (epochKeys M base).card ≤ 3 * Fintype.card M.Tapes + 1 := by
  unfold epochKeys
  apply (Finset.card_insert_le ..).trans
  apply Nat.add_le_add_right
  apply (Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑ _ : M.Tapes, 3 := Finset.sum_le_sum fun _ _ => by
      exact (Finset.card_insert_le ..).trans
        (Nat.add_le_add_right ((Finset.card_insert_le ..).trans (by simp)) _)
    _ = _ := by simp [Nat.mul_comm]

theorem mem_epochKeys {base : M.Tapes → ℤ} {i : M.Tapes} {j : ℤ} (h : |j-base i| ≤ 1) :
    some (i,j) ∈ epochKeys M base := by
  have h' := abs_le.mp h
  have cases : j = base i-1 ∨ j = base i ∨ j = base i+1 := by omega
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  exact ⟨i,Finset.mem_univ _,by rcases cases with e|e|e <;> simp [e]⟩

theorem ioKeys_card (tape : M.Tapes) (start : ℤ) (n b j : ℕ) :
    (ioKeys M tape start n b j).card ≤ 2 :=
  (Finset.card_insert_le ..).trans (by simp)

theorem mem_ioKeys {n b : ℕ} (hb : 0 < b) (i : Fin n) (start : ℤ) (tape : M.Tapes) :
    some (tape,(start + i.val)/(b:ℤ)) ∈ ioKeys M tape start n b (block b i) := by
  let r := (n-1-i.val)%b
  have bound : r < b := Nat.mod_lt _ hb
  have div := Nat.mod_add_div (n-1-i.val) b
  have sub : (n-1-i.val : ℕ) + i.val + 1 = n := by omega
  have body : r + b * block b i + i.val + 1 = n := by
    change (n-1-i.val)%b + b*((n-1-i.val)/b) + i.val + 1 = n
    omega
  have castBody := congrArg (fun a : ℕ => (a:ℤ)) body
  push_cast at castBody
  have eq : start + n - 1 - (block b i:ℤ)*b = start + i.val + r := by linarith [mul_comm (block b i:ℤ) (b:ℤ)]
  have pos : 0 < (b:ℤ) := by exact_mod_cast hb
  have h₁ := Int.ediv_le_ediv pos (show start + i.val ≤ start + i.val + r by omega)
  have h₂ := Int.ediv_le_ediv pos (show start + i.val + r ≤ start + i.val + b by omega)
  rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self pos.ne'] at h₂
  have choices : (start+i.val)/(b:ℤ) = (start+i.val+r)/(b:ℤ) ∨
      (start+i.val)/(b:ℤ) = (start+i.val+r)/(b:ℤ)-1 := by omega
  simpa only [ioKeys,eq,Finset.mem_insert,Finset.mem_singleton,Option.some.injEq,Prod.mk.injEq,
    true_and] using choices

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalEpoch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting an epoch table on physical tape configurations -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open IntegerMultiplication
open scoped Classical
noncomputable section
variable {M : Machine}

theorem frozenRun_segment (coins : ℕ → M.Choice) (init : Config M) (start t : ℕ) :
    segment coins start (frozenRun M coins init start) t = frozenRun M coins init (start+t) := by
  induction t with
  | zero => simp [segment]
  | succ t ih => simp [segment,ih,frozenRun]

theorem inside_segment {b : ℕ} (hb : 0 < b) {base : M.Tapes → ℤ} {p : Phase M}
    (fits : Fits (b:=b) base p) (coins : ℕ → M.Choice) (start t : ℕ) (ht : t ≤ b) (i : M.Tapes) :
    ((config (segment coins start p t)).tape i).pos ∈ region b base i := by
  apply mem_epochKeys
  rw [← fits i]
  simpa only [Nat.zero_add,segment] using epoch_blocks hb (fun j => ((config (segment coins start p j)).tape i).pos)
    (fun _ => freeze_motion _ _ _) 0 t ht

private theorem replay_freeze {cells : M.Tapes → Set ℤ} {p q : Phase M} (choice : M.Choice)
    (agree : PhaseAgrees cells p q) (inside : ∀ i, ((config p).tape i).pos ∈ cells i) :
    PhaseAgrees cells (freezeStep M choice p) (freezeStep M choice q) ∧
      ∀ i z, z ∉ cells i → ((config (freezeStep M choice q)).tape i).absolute z =
        ((config q).tape i).absolute z := by
  cases p <;> cases q
  case running.running a b =>
    have ac : AgreesOn cells a b := agree.cfg
    cases h : TM.advance (M.rule choice) a with
    | none =>
      have ha : M.rule choice a.pc (fun i => (a.tape i).view 0) = none := by
        simpa [TM.advance] using h
      rw [ac.state,ac.same_reads inside] at ha
      have hb : TM.advance (M.rule choice) b = none := by simp [TM.advance,ha]
      exact ⟨by simpa [freezeStep,h,hb] using
        (show PhaseAgrees cells (.halted a) (.halted b) from ⟨rfl,agree.cfg⟩),
        by simp [freezeStep,hb,config]⟩
    | some a' =>
      obtain ⟨b',hb,agree',unchanged⟩ := replay_step _ ac inside h
      simp only [freezeStep,h,hb]
      exact ⟨⟨rfl,agree'⟩,unchanged⟩
  case halted.halted a b => exact ⟨agree,fun _ _ _ => rfl⟩
  all_goals have contra := agree.flag; simp [stopped] at contra

theorem replay_segment {b : ℕ} (hb : 0 < b) {base : M.Tapes → ℤ} {p q : Phase M}
    (fits : Fits (b:=b) base p) (coins : ℕ → M.Choice) (start length : ℕ) (length_le : length ≤ b)
    (agree : PhaseAgrees (region b base) p q) :
    PhaseAgrees (region b base) (segment coins start p length) (segment coins start q length) ∧
      ∀ i z, z ∉ region b base i → ((config (segment coins start q length)).tape i).absolute z =
        ((config q).tape i).absolute z := by
  induction length with
  | zero => exact ⟨agree,fun _ _ _ => rfl⟩
  | succ t ih =>
    have le : t ≤ b := by omega
    obtain ⟨atT,outside⟩ := ih le
    obtain ⟨step,same⟩ := replay_freeze (coins (start+t)) atT (inside_segment hb fits coins start t le)
    exact ⟨step,fun i z hz => (same i z hz).trans (outside i z hz)⟩

private theorem offset_eq {b : ℕ} (hb : 0 < b) (z : ℤ) :
    ((offset hb z).val:ℤ) = z % b :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem block_offset {b : ℕ} (hb : 0 < b) (z : ℤ) :
    z / b * b + ((offset hb z).val:ℤ) = z := by
  rw [offset_eq,add_comm,Int.emod_add_ediv_mul]

private theorem cell_block {b : ℕ} (hb : 0 < b) (j : ℤ) (r : Fin b) :
    (j*b+r.val)/(b:ℤ) = j := by
  have small : (r.val:ℤ) / b = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [add_comm,Int.add_mul_ediv_right _ _ (by omega),small,zero_add]

theorem phaseAgrees_of_store {b : ℕ} (hb : 0 < b) {base : M.Tapes → ℤ} {p q : Phase M}
    (hp : Fits (b:=b) base p) (hq : Fits (b:=b) base q)
    (same : ∀ k ∈ epochKeys M base, store hb p k = store hb q k) :
    PhaseAgrees (region b base) p q := by
  have ctrl := same none (Finset.mem_insert_self ..)
  change (stopped p,(config p).pc,fun i => offset hb ((config p).tape i).pos) =
         (stopped q,(config q).pc,fun i => offset hb ((config q).tape i).pos) at ctrl
  obtain ⟨flag,state,offs⟩ := Prod.mk.inj ctrl |>.imp_right Prod.mk.inj
  refine ⟨flag,state,?_,?_⟩
  · intro i
    have pos := congrArg (fun f : M.Tapes → Fin b => ((f i).val:ℤ)) offs
    have a := block_offset hb ((config p).tape i).pos
    have c := block_offset hb ((config q).tape i).pos
    rw [hp i] at a
    rw [hq i] at c
    omega
  · intro i z hz
    have e := congrFun (same (some (i,z/b)) hz) (offset hb z)
    simpa only [store,block_offset] using e

theorem store_of_phaseAgrees {b : ℕ} (hb : 0 < b) {base : M.Tapes → ℤ} {p q : Phase M}
    (agree : PhaseAgrees (region b base) p q) :
    ∀ k ∈ epochKeys M base, store hb p k = store hb q k := by
  rintro (_ | ⟨i,j⟩) hk
  · simp only [store,agree.flag,agree.cfg.state,agree.cfg.heads]; rfl
  · funext r
    apply agree.cfg.contents
    simpa only [region,Set.mem_ofPred_eq,cell_block hb] using hk

/-- Each local epoch table may quantify over a private witness for its run.
This witness can be replayed on the actual tapes, including on halted paths.
All blocks outside the recorded neighborhood are left unchanged. -/
theorem realize_epoch {b : ℕ} (hb : 0 < b) {base finish : M.Tapes → ℤ}
    {witness actual : Phase M} (hw : Fits (b:=b) base witness) (ha : Fits (b:=b) base actual)
    (same : ∀ k ∈ epochKeys M base, store hb witness k = store hb actual k)
    (coins : ℕ → M.Choice) (start len : ℕ) (hl : len ≤ b)
    (hf : Fits (b:=b) finish (segment coins start witness len)) :
    Fits (b:=b) finish (segment coins start actual len) ∧
    (∀ k ∈ epochKeys M base, store hb (segment coins start witness len) k =
      store hb (segment coins start actual len) k) ∧
    ∀ k ∉ epochKeys M base, store hb (segment coins start actual len) k = store hb actual k := by
  obtain ⟨agree,unchanged⟩ := replay_segment hb hw coins start len hl (phaseAgrees_of_store hb hw ha same)
  refine ⟨fun i => ?_,store_of_phaseAgrees hb agree,?_⟩
  · rw [← agree.cfg.heads i,hf i]
  · rintro (_ | ⟨i,j⟩) hk
    · exact (hk (Finset.mem_insert_self ..)).elim
    · funext r
      apply unchanged
      simpa only [region,Set.mem_ofPred_eq,cell_block hb] using hk

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InputBlocks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Loading the first operand from its external block terminals -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open IntegerMultiplication
open scoped Classical
noncomputable section

theorem inputIndex_some {M : Machine} {n : ℕ} {i : Fin n} {tape : M.Tapes} {z : ℤ}
    (h : inputIndex M n tape z = some i) : tape = leftTape M ∧ z = leftStart M n + i.val := by
  simp only [inputIndex] at h
  split at h
  · rename_i active
    cases h
    exact ⟨active.1,by dsimp; omega⟩
  · contradiction

/-- The control and all absolute head positions are independent of both operands. -/
theorem initial_controller (M : Machine) {n : ℕ} (x y x' y' : Word n) :
    (initial M x y).pc = (initial M x' y').pc ∧
    ∀ tape, ((initial M x y).tape tape).pos = ((initial M x' y').tape tape).pos := by
  cases h : M.layout <;> simp [initial,h,InputLayout.load,NearSquareRoot.initialConfig,TM.Tape.loaded]

/-- Outside the designated first-operand interval the initialized tape may
depend on the column. Inside it the symbol comes from exactly one row bit. -/
theorem initial_cell (M : Machine) {n : ℕ} (x x' y : Word n) (tape : M.Tapes) (z : ℤ) :
    ((initial M x y).tape tape).absolute z = (inputIndex M n tape z).elim
      (((initial M x' y).tape tape).absolute z) (fun i => M.bit (x i)) := by
  cases h : M.layout with
  | some layout =>
    simp only [initial,h,inputIndex,leftTape,leftStart,Option.elim_some,InputLayout.load,
      TM.Tape.absolute,add_sub_cancel]
    split <;> simp_all
  | none =>
    simp only [initial,h,NearSquareRoot.initialConfig,inputIndex,leftTape,leftStart,
      Option.elim_none,sub_zero,TM.Tape.loaded,TM.Tape.absolute]
    by_cases ht : tape = M.input
    · subst tape
      cases z with
      | negSucc a => simp
      | ofNat k =>
        by_cases hk : k < n
        · simp [hk,List.append_assoc,List.getElem?_append_left
            (show k < (List.ofFn (M.bit ∘ x)).length by simpa)]
        · simp [hk,List.append_assoc,List.getElem?_append_right
            (show (List.ofFn (M.bit ∘ x)).length ≤ k by simpa using Nat.le_of_not_gt hk),
            List.getElem?_append_right
            (show (List.ofFn (M.bit ∘ x')).length ≤ k by simpa using Nat.le_of_not_gt hk)]
    · simp [ht]

variable {M : Machine} {n b : ℕ}

theorem prefix_all (hb : 0 < b) (x : Word n) : loadedPrefix x b (n ⌈/⌉ b) = x := by
  funext i
  have small : n-1-i.val < b*(n ⌈/⌉ b) :=
    lt_of_lt_of_le (by omega : n-1-i.val < n) ((ceilDiv_le_iff_le_mul hb).mp le_rfl)
  have lt : block b i < n ⌈/⌉ b := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using small)
  simp [loadedPrefix,lt]

theorem prefix_succ (hb : 0 < b) (j : ℕ) (x y : Word n) (key : Key M) :
    store hb (.running (initial M (loadedPrefix x b (j+1)) y)) key =
      insertBits hb j x key (store hb (.running (initial M (loadedPrefix x b j) y)) key) := by
  cases key with
  | none =>
    have ctrl := initial_controller M (loadedPrefix x b (j+1)) y (loadedPrefix x b j) y
    simp only [store,insertBits,config,stopped,ctrl.1,ctrl.2]
    rfl
  | some p =>
    obtain ⟨tape,id⟩ := p
    funext r
    change ((initial M (loadedPrefix x b (j+1)) y).tape tape).absolute (id*b+r.val) = _
    rw [initial_cell M _ (loadedPrefix x b j)]
    cases h : inputIndex M n tape (id*b+r.val) with
    | none => simp [insertBits,h,store,config]
    | some k =>
      by_cases equal : block b k = j
      · simp [insertBits,h,loadedPrefix,equal]
      · have old := initial_cell M (loadedPrefix x b j) (loadedPrefix x b j) y tape (id*b+r.val)
        simp only [h,Option.elim_some] at old
        simp only [h,Option.elim_some,insertBits,equal,ite_false, if_false,store,config,old,loadedPrefix]
        have eq : block b k < j+1 ↔ block b k < j := by omega
        simp only [eq]

theorem insertBits_outside (hb : 0 < b) (j : ℕ) (x : Word n) (key : Key M)
    (outside : key ∉ ioKeys M (leftTape M) (leftStart M n) n b j) (old : Value M b key) :
    insertBits hb j x key old = old := by
  cases key with
  | none => rfl
  | some p =>
    obtain ⟨tape,id⟩ := p
    funext r
    simp only [insertBits]
    split
    · rfl
    · rename_i k present
      split
      · rename_i eq
        obtain ⟨rfl,cell⟩ := inputIndex_some present
        have hk := mem_ioKeys M hb k (leftStart M n) (leftTape M)
        rw [← cell,eq] at hk
        have blockEq : (id*b+r.val)/(b:ℤ) = id := by
          rw [add_comm,Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
        exact (outside (blockEq ▸ hk)).elim
      · rfl


theorem insertBits_congr (hb : 0 < b) {j : ℕ} {x x' : Word n}
    (agree : ∀ i, block b i = j → x i = x' i) (key : Key M) (old : Value M b key) :
    insertBits hb j x key old = insertBits hb j x' key old := by
  cases key with
  | none => rfl
  | some p =>
    obtain ⟨tape,id⟩ := p
    funext r
    simp only [insertBits]
    split
    · rfl
    · split
      · exact congrArg M.bit (agree _ ‹_›)
      · rfl

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TraceSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed trace schedule, its clock and its network bounds -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

theorem cut_succ (T b j : ℕ) :
    cut T b j ≤ cut T b (j+1) ∧ cut T b (j+1) ≤ cut T b j + b := by
  simp only [cut,Nat.succ_mul]
  omega

theorem cut_final (T : ℕ) {b : ℕ} (hb : 0 < b) : cut T b (epochs T b) = T+1 := by
  have h := Nat.mod_add_div T b
  have r := Nat.mod_lt T hb
  simp only [cut,epochs,Nat.succ_mul,mul_comm (T/b) b]
  omega

variable (M : Machine)

attribute [local instance] OAI.Computability.MultitapeWeakETH.PhysicalBlocks.instFintypeTapes_1
theorem traceOf_fits {b : ℕ} (hb : 0 < b) (T : ℕ) (coins : ℕ → M.Choice) (initial : Config M)
    {j : ℕ} (hj : j ≤ epochs T b) :
    Fits (b:=b) (bases M (fun i => (initial.tape i).pos) (traceOf M hb T coins initial) j)
      (frozenRun M coins initial (cut T b j)) := by
  intro i
  induction j with
  | zero => simp [cut,bases,config,frozenRun]
  | succ j ih =>
    have lt : j < epochs T b := by omega
    obtain eq := recordBlocks_decode (epochs:=epochs T b) hb
      (fun k t => boundaryPos M coins initial T ((headIndex M).symm k) t)
      (fun k => boundary_motion M coins initial T _) ⟨j,lt⟩ (headIndex M i)
    simp only [Equiv.symm_apply_apply,boundaryPos] at eq
    change ((traceOf M hb T coins initial ⟨j,lt⟩ (headIndex M i)).val:ℤ)-1 =
      ((config (frozenRun M coins initial (cut T b (j+1)))).tape i).pos / b -
        ((config (frozenRun M coins initial (cut T b j))).tape i).pos / b at eq
    simp only [bases,dite_eq_left lt]
    rw [← ih lt.le]
    omega

variable (n b T : ℕ)

theorem traceNetwork_bounded (base : ℕ → M.Tapes → ℤ) :
    (traceNetwork M n b T base).Bounded (degreeFactor M) := by
  apply TraceNetwork.bounded
  · intro v
    apply le_trans _ (le_max_right ..)
    apply Nat.mul_le_mul_left
    unfold schedule
    split
    · exact (ioKeys_card ..).trans (by omega)
    · split
      · exact (epochKeys_card ..).trans (by omega)
      · exact (ioKeys_card ..).trans (by omega)
  · intro _
    exact Nat.mul_le_mul_right _ (le_max_left ..)

theorem traceNetwork_size (base : ℕ → M.Tapes → ℤ) :
    (traceNetwork M n b T base).vertices * b ≤ 3*(b+T+n) := by
  have bound := Nat.div_mul_le_self (n+b-1) b
  have time := Nat.div_mul_le_self T b
  change (n ⌈/⌉ b + (T/b+1) + n ⌈/⌉ b)*b ≤ _
  simp only [Nat.ceilDiv_eq_add_pred_div,add_mul,one_mul]
  omega

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TraceTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tables testing the input, frozen epoch and output stages of a common trace -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

variable {M : Machine} {n b T : ℕ}

@[simp] theorem readCell_store (hb : 0 < b) (p : Phase M) (i : M.Tapes) (z : ℤ) :
    readCell hb (store hb p) i z = ((config p).tape i).absolute z := by
  exact congrArg ((config p).tape i).absolute (block_offset hb z)

theorem accept_of_controller {p q : Phase M} (hb : 0 < b)
    (same : store hb p none = store hb q none) : Accept p → Accept q := by
  have h : (stopped p,(config p).pc,fun i => offset hb ((config p).tape i).pos) =
           (stopped q,(config q).pc,fun i => offset hb ((config q).tape i).pos) := same
  obtain ⟨flag,state,_⟩ := (Prod.mk.inj h).imp_right Prod.mk.inj
  simp only [Accept,flag,state,imp_self]

private theorem local_test (hb : 0 < b) (base : ℕ → M.Tapes → ℤ) (allowed : ℕ → M.Choice → Prop)
    (v : Fin (vertices n b T)) {a d a' d' : Memory M b} {x out x' out' : Word n}
    (ha : ∀ k ∈ schedule M n b T base v, a k = a' k)
    (hd : ∀ k ∈ schedule M n b T base v, d k = d' k)
    (hx : ∀ i : (traceNetwork M n b T base).localBits (inVertex n b T) v, x i.val = x' i.val)
    (ho : ∀ i : (traceNetwork M n b T base).localBits (outVertex n b T) v, out i.val = out' i.val)
    (test : testStage hb T base allowed v a d x out) : testStage hb T base allowed v a' d' x' out' := by
  by_cases input : v.val < n ⌈/⌉ b
  · simp only [testStage,input,ite_true, if_true,InputStep] at test ⊢
    simp only [schedule,input,ite_true, if_true] at ha hd
    intro k hk
    rw [← hd k hk,test k hk,ha k hk]
    apply insertBits_congr
    intro i hi
    exact hx ⟨i,⟨⟨v.val,input⟩,hi.symm,Fin.ext rfl⟩⟩
  · by_cases mid : v.val < n ⌈/⌉ b + epochs T b
    · simp only [testStage,input,mid,ite_false, if_false,ite_true, if_true,EpochStep] at test ⊢
      simp only [schedule,input,mid,ite_false, if_false,ite_true, if_true] at ha hd
      obtain ⟨p,coins,ok,fits,ends,accept,agree⟩ := test
      exact ⟨p,coins,ok,fits,ends,accept,fun k hk =>
        ⟨((agree k hk).1).trans (ha k hk),((agree k hk).2).trans (hd k hk)⟩⟩
    · simp only [testStage,input,mid,ite_false, if_false,OutputStep] at test ⊢
      simp only [schedule,input,mid,ite_false, if_false] at ha hd
      refine ⟨fun k hk => (ha k hk).symm.trans ((test.1 k hk).trans (hd k hk)),?_⟩
      intro i hi
      have hk := mem_ioKeys M hb i (M.offset n) M.output
      rw [hi] at hk
      have eq : readCell hb a M.output (M.offset n+i.val) = readCell hb a' M.output (M.offset n+i.val) :=
        congrFun (ha _ hk) _
      have atOutput : ∃ j : Fin (n ⌈/⌉ b), j.val = block b i ∧ outVertex n b T j = v := by
        have hv := v.isLt
        unfold vertices at hv
        refine ⟨⟨_,by omega⟩,hi.symm,Fin.ext ?_⟩
        change n ⌈/⌉ b + epochs T b + (v.val-(n ⌈/⌉ b + epochs T b)) = v.val
        omega
      exact eq.symm.trans ((test.2 i hi).trans (congrArg M.bit (ho ⟨i,atOutput⟩)))

/-- A column chooses the initial background memory. Every other parameter
of the graph is shared by all columns, including the complete wiring. -/
theorem exists_trace_tables (hb : 0 < b) (T : ℕ) (base : ℕ → M.Tapes → ℤ)
    (allowed : ℕ → M.Choice → Prop) :
    ∃ tables : Word n → (traceNetwork M n b T base).Relation, ∀ x y out,
      (traceNetwork M n b T base).Attains (tables y) x out ↔ History hb T base allowed x y out := by
  let keys := schedule M n b T base
  let input := inVertex n b T
  let output := outVertex n b T
  let G := traceNetwork M n b T base
  let stage (v : Fin (vertices n b T)) (before after : (k : ↥(keys v)) → Value M b k.val)
      (ins : G.localBits input v → Bool) (outs : G.localBits output v → Bool) : Prop :=
    ∃ (a d : Memory M b) (x out : Word n), testStage hb T base allowed v a d x out ∧
      (∀ k, a k.val = before k) ∧ (∀ k, d k.val = after k) ∧
      (∀ i, x i.val = ins i) ∧ (∀ i, out i.val = outs i)
  have existence (y : Word n) := TraceNetwork.exists_typed_tables keys (fun _ => widthFactor M*b)
    input output (Value M b) (pack M hb) (store hb (.running (initial M (fun _ => false) y))) stage
  choose R spec using existence
  refine ⟨R,fun x y out => (spec y x out).trans ?_⟩
  constructor
  · rintro ⟨mem,start,stages⟩
    refine ⟨mem,start,fun v => ⟨?_,(stages v).2⟩⟩
    obtain ⟨a,d,row,word,valid,hA,hD,hX,hO⟩ := (stages v).1
    exact local_test hb base allowed v (fun k hk => hA ⟨k,hk⟩) (fun k hk => hD ⟨k,hk⟩) hX hO valid
  · rintro ⟨mem,start,stages⟩
    exact ⟨mem,start,fun v => ⟨⟨mem v.val,mem (v.val+1),x,out,(stages v).1,fun _ => rfl,
      fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,(stages v).2⟩⟩

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gluing the three parts of a physical trace history -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

variable {M : Machine} {n b T : ℕ}

theorem history_iff_stages (hb : 0 < b) (T : ℕ) (base : ℕ → M.Tapes → ℤ)
    (allowed : ℕ → M.Choice → Prop) (x y out : Word n) :
    History hb T base allowed x y out ↔ ∃ mem, Stages hb T base allowed x y out mem := by
  let m := n ⌈/⌉ b
  let e := epochs T b
  have hm : n ⌈/⌉ b = m := rfl
  have he : epochs T b = e := rfl
  constructor
  · rintro ⟨mem,start,h⟩
    refine ⟨mem,start,?_,?_,?_⟩
    · intro j hj k
      let v := inVertex n b T ⟨j,hj⟩
      have test := h v
      change testStage hb T base allowed v (mem j) (mem (j+1)) x out ∧ _ at test
      have eq : v.val = j := rfl
      simp only [testStage,schedule,eq,hj,ite_true, if_true,InputStep] at test
      by_cases hk : k ∈ ioKeys M (leftTape M) (leftStart M n) n b j
      · exact test.1 k hk
      · exact (test.2 k hk).trans (insertBits_outside hb j x k hk _).symm
    · intro j hj
      let v : Fin (vertices n b T) := ⟨m+j,by change m+j < m+e+m; dsimp [e] at *; omega⟩
      have test := h v
      have eq : v.val = m+j := rfl
      have m₁ : ¬ m+j < m := by omega
      have m₂ : m+j < m+e := by dsimp [e]; omega
      simpa only [testStage,schedule,eq,hm,he,
        m₁,m₂,ite_false, if_false,ite_true, if_true,Nat.add_sub_cancel_left] using test
    · intro j hj
      let v := outVertex n b T ⟨j,hj⟩
      have test := h v
      have eq : v.val = m+e+j := rfl
      have m₁ : ¬ m+e+j < m := by omega
      have m₂ : ¬ m+e+j < m+e := by omega
      change (if v.val < m then _ else if v.val < m+e then _ else _) ∧ _ at test
      simp only [schedule,eq,m₁,m₂,ite_false, if_false,Nat.add_sub_cancel_left,OutputStep,
        hm,he] at test
      refine ⟨funext (fun k => ?_),test.1.2⟩
      by_cases hk : k ∈ ioKeys M M.output (M.offset n) n b j
      · exact (test.1.1 k hk).symm
      · exact test.2 k hk
  · rintro ⟨mem,st⟩
    refine ⟨mem,st.startMem,fun v => ?_⟩
    change (if v.val < m then _ else if v.val < m+e then _ else _) ∧ _
    by_cases iv : v.val < m
    · simp only [iv,ite_true, if_true,schedule,hm]
      refine ⟨fun k _ => st.load v.val iv k,fun k hk => ?_⟩
      exact (st.load v.val iv k).trans (insertBits_outside hb _ x k hk _)
    · by_cases ev : v.val < m+e
      · have hj : v.val - m < e := by omega
        have add : m+(v.val-m) = v.val := by omega
        simpa only [testStage,schedule,hm,he,
          iv,ev,ite_true, if_true,ite_false, if_false,add] using st.epoch (v.val-m) hj
      · have hv : v.val < m+e+m := v.isLt
        have hj : v.val - (m+e) < m := by omega
        have add : m+e+(v.val-(m+e)) = v.val := by omega
        obtain ⟨eq,reads⟩ := st.output (v.val-(m+e)) hj
        change mem (m+e+(v.val-(m+e))+1) = mem (m+e+(v.val-(m+e))) at eq
        rw [add] at eq
        simp only [schedule,hm,he,
          iv,ev,ite_false, if_false,OutputStep]
        exact ⟨⟨fun k _ => congrFun eq.symm k,by simpa only [hm,
          he,add] using reads⟩,fun k _ => congrFun eq k⟩

theorem Stages.loaded {hb : 0 < b} {base : ℕ → M.Tapes → ℤ} {allowed : ℕ → M.Choice → Prop}
    {x y out : Word n} {mem : ℕ → Memory M b} (st : Stages hb T base allowed x y out mem) :
    mem (n ⌈/⌉ b) = store hb (.running (initial M x y)) := by
  have track (j : ℕ) (hj : j ≤ n ⌈/⌉ b) :
      mem j = store hb (.running (initial M (loadedPrefix x b j) y)) := by
    induction j with
    | zero => simpa only [prefix_zero] using st.startMem
    | succ j ih =>
      funext k
      rw [st.load j (by omega),ih (by omega),prefix_succ]
  simpa [prefix_all hb] using track (n ⌈/⌉ b) le_rfl

theorem Stages.written {hb : 0 < b} {base : ℕ → M.Tapes → ℤ} {allowed : ℕ → M.Choice → Prop}
    {x y out : Word n} {mem : ℕ → Memory M b} (st : Stages hb T base allowed x y out mem)
    (i : Fin n) : readCell hb (mem (n ⌈/⌉ b + epochs T b)) M.output (M.offset n+i.val) = M.bit (out i) := by
  let endTime := n ⌈/⌉ b + epochs T b
  have same (j : ℕ) (hj : j ≤ n ⌈/⌉ b) : mem (endTime+j) = mem endTime := by
    induction j with
    | zero => rfl
    | succ j ih => exact ((st.output j (by omega)).1).trans (ih (by omega))
  have small : n-1-i.val < b*(n ⌈/⌉ b) :=
    lt_of_lt_of_le (by omega : n-1-i.val < n) ((ceilDiv_le_iff_le_mul hb).mp le_rfl)
  have hj : block b i < n ⌈/⌉ b := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using small)
  exact (congrArg (fun a => readCell hb a M.output (M.offset n+i.val)) (same _ hj.le).symm).trans
    ((st.output _ hj).2 i rfl)

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TracePaths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concatenating local witnesses into a single timely path -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

variable {M : Machine} {n b T : ℕ}

theorem prefix_coins {f g : ℕ → M.Choice} (p : Config M) (t : ℕ)
    (same : ∀ i < t, f i = g i) : frozenRun M f p t = frozenRun M g p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [frozenRun,same t (by omega),ih (fun i hi => same i (by omega))]

private theorem segment_coins {f g : ℕ → M.Choice} (p : Phase M) (start len : ℕ)
    (same : ∀ i ≥ start, f i = g i) : segment f start p len = segment g start p len := by
  induction len with
  | zero => rfl
  | succ t ih => simp [segment,ih,same (start+t) (by omega)]

theorem splice_epoch (f g : ℕ → M.Choice) (p : Config M) {a d : ℕ} (h : a ≤ d) :
    frozenRun M (fun t => if t < a then f t else g t) p d =
      segment g a (frozenRun M f p a) (d-a) := by
  let joined t := if t < a then f t else g t
  have atA : frozenRun M joined p a = frozenRun M f p a :=
    prefix_coins _ _ (fun i hi => by simp [joined,hi])
  have resume := frozenRun_segment joined p a (d-a)
  rw [Nat.add_sub_of_le h,atA] at resume
  exact resume.symm.trans (segment_coins _ _ _ (fun i hi => by simp [joined,Nat.not_lt.mpr hi]))

theorem history_of_path (hb : 0 < b) (base : ℕ → M.Tapes → ℤ) (allowed : ℕ → M.Choice → Prop)
    (x y out : Word n) (coins : ℕ → M.Choice) (ok : ∀ t, allowed t (coins t))
    (fits : Follows b T base coins (initial M x y))
    (accept : Accept (frozenRun M coins (initial M x y) (T+1)))
    (result : writes M (config (frozenRun M coins (initial M x y) (T+1))) out) :
    History hb T base allowed x y out := by
  let m := n ⌈/⌉ b
  let e := epochs T b
  let phase j := RunAt coins (initial M x y) T b j
  let mem (t : ℕ) : Memory M b := if t < m then store hb (.running (initial M (loadedPrefix x b t) y))
    else store hb (phase (min (t-m) e))
  have load (j : ℕ) (hj : j ≤ m) : mem j = store hb (.running (initial M (loadedPrefix x b j) y)) := by
    rcases lt_or_eq_of_le hj with h | rfl
    · simp [mem,h]
    · simp [mem,phase,RunAt,cut,frozenRun,m,prefix_all hb]
  have during (j : ℕ) (hj : j ≤ e) : mem (m+j) = store hb (phase j) := by
    simp [mem,min_eq_left hj,Nat.not_lt.mpr (Nat.le_add_right m j)]
  have endPhase : phase e = frozenRun M coins (initial M x y) (T+1) := by simp [phase,RunAt,e,cut_final T hb]
  have ended (j : ℕ) : mem (m+e+j) = store hb (phase e) := by
    simp only [mem,Nat.add_assoc,Nat.not_lt.mpr (Nat.le_add_right ..),ite_false, if_false,Nat.add_sub_cancel_left,
      min_eq_right (Nat.le_add_right e j)]
  apply (history_iff_stages hb T base allowed x y out).mpr
  refine ⟨mem,?_,?_,?_,?_⟩
  · simpa only [prefix_zero] using load 0 (Nat.zero_le _)
  · intro j hj k
    rw [load _ (by omega),load _ (by omega),prefix_succ]
  · intro j hj
    have forward := (cut_succ T b j).1
    have len : cut T b (j+1) - cut T b j ≤ b := by have := (cut_succ T b j).2; omega
    have segmentEq : segment coins (cut T b j) (phase j) (cut T b (j+1)-cut T b j) = phase (j+1) := by
      simp only [phase,RunAt,frozenRun_segment,Nat.add_sub_of_le forward]
    have after : Fits (b:=b) (base (j+1)) (phase (j+1)) := fits _ (by omega)
    have unchanged := (realize_epoch hb (fits j hj.le) (fits j hj.le) (fun _ _ => rfl) coins
      (cut T b j) _ len (segmentEq.symm ▸ after)).2.2
    change EpochStep hb T base allowed j (mem (m+j)) (mem (m+(j+1))) ∧ _
    rw [during j hj.le,during (j+1) (by omega)]
    refine ⟨⟨phase j,coins,ok,fits j hj.le,segmentEq.symm ▸ after,?_,?_⟩,?_⟩
    · intro last
      rw [segmentEq]
      change j+1=e at last
      rw [last,endPhase]
      exact accept
    · intro k _
      exact ⟨rfl,congrArg (fun p => store hb p k) segmentEq⟩
    · intro k hk
      change mem (m+(j+1)) k = store hb (phase j) k
      rw [during _ (by omega)]
      exact (congrArg (fun p => store hb p k) segmentEq.symm).trans (unchanged k hk)
  · intro j hj
    change mem (m+e+(j+1)) = mem (m+e+j) ∧ _
    rw [ended,ended]
    exact ⟨rfl,fun i _ => by simpa only [endPhase,readCell_store] using result i⟩

/-- Local nondeterministic epoch witnesses need only agree on their boundary
registers. Splicing their choices gives one run on the original initial tapes. -/
theorem path_of_history (hb : 0 < b) (base : ℕ → M.Tapes → ℤ) (allowed : ℕ → M.Choice → Prop)
    (canChoose : ∃ f : ℕ → M.Choice, ∀ t, allowed t (f t)) (x y out : Word n)
    (fitsInit : Fits (b:=b) (base 0) (.running (initial M x y)))
    (h : History hb T base allowed x y out) :
    ∃ coins : ℕ → M.Choice, (∀ t, allowed t (coins t)) ∧
      Accept (frozenRun M coins (initial M x y) (T+1)) ∧
      writes M (config (frozenRun M coins (initial M x y) (T+1))) out := by
  obtain ⟨mem,st⟩ := (history_iff_stages hb T base allowed x y out).mp h
  let m := n ⌈/⌉ b
  let e := epochs T b
  let p := initial M x y
  have trace (j : ℕ) (hj : j ≤ e) :
      ∃ f : ℕ → M.Choice, (∀ t, allowed t (f t)) ∧
        let phase := RunAt f p T b j
        Fits (b:=b) (base j) phase ∧ store hb phase = mem (m+j) ∧ (j = e → Accept phase) := by
    induction j with
    | zero =>
      obtain ⟨f,ok⟩ := canChoose
      refine ⟨f,ok,?_,?_,?_⟩
      · simpa [RunAt,cut,frozenRun,p] using fitsInit
      · simpa [RunAt,cut,frozenRun,p,m] using st.loaded.symm
      · simp [e,epochs]
    | succ j ih =>
      have lt : j < e := by omega
      obtain ⟨f,ok,atJ,values,_⟩ := ih lt.le
      obtain ⟨⟨w,g,allowedG,fw,endW,acceptW,io⟩,outside⟩ := st.epoch j lt
      let a := cut T b j
      let d := cut T b (j+1)
      let joined t := if t < a then f t else g t
      have clock := cut_succ T b j
      have len : d-a ≤ b := by dsimp [a,d]; omega
      let actual := RunAt f p T b j
      have done : RunAt joined p T b (j+1) = segment g a actual (d-a) := splice_epoch f g p clock.1
      obtain ⟨fitsEnd,matched,untouched⟩ := realize_epoch hb fw atJ
        (fun k hk => ((io k hk).1).trans (congrFun values.symm k)) g a (d-a) len endW
      refine ⟨joined,fun t => by by_cases ht : t < a <;> simp [joined,ht,ok,allowedG],?_,?_,?_⟩
      · rwa [done]
      · rw [done]
        funext k
        by_cases hk : k ∈ epochKeys M (base j)
        · exact (matched k hk).symm.trans (io k hk).2
        · exact (untouched k hk).trans ((congrFun values k).trans (outside k hk).symm)
      · intro last
        rw [done]
        exact accept_of_controller hb (matched none (Finset.mem_insert_self ..)) (acceptW last)
  obtain ⟨f,ok,_,values,accept⟩ := trace e le_rfl
  have endEq : RunAt f p T b e = frozenRun M f (initial M x y) (T+1) := by
    simp [RunAt,e,p,cut_final T hb]
  refine ⟨f,ok,endEq ▸ accept rfl,fun i => ?_⟩
  have reads := st.written i
  change readCell hb (mem (m+e)) M.output _ = _ at reads
  rwa [← values,endEq,readCell_store] at reads

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CoarseTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed-machine coarse trace lemma for timely successful paths -/

namespace OAI.Computability.MultitapeWeakETH

open PhysicalBlocks
open scoped Classical
noncomputable section

variable {M : Machine} {n T : ℕ}

private theorem timely_path (s : Seed M T) (x y out : Word n) :
    timely M T s x y out ↔
      let p := frozenRun M (extend s) (initial M x y) (T+1)
      Accept p ∧ writes M (config p) out := by
  rw [timely_frozen_iff]
  change (∃ cfg, frozenRun M (extend s) (initial M x y) (T+1) = .halted cfg ∧ _) ↔ _
  cases h : frozenRun M (extend s) (initial M x y) (T+1) with
  | running p => simp [Accept,stopped]
  | halted p => simp [Accept,stopped,config]

private theorem select_mode (ret : retained M n T) :
    ∃ mode : Option (Seed M T), (mode.isSome = true ∨ Sound M) ∧
      threshold n ≤ density (Eligible mode : Word n → Word n → Prop) := by
  rcases ret with ⟨s,good⟩ | ⟨sound,good⟩
  · refine ⟨some s,Or.inl rfl,?_⟩
    have eq : (Eligible (some s) : Word n → Word n → Prop) =
        fun x y => ∃ out, timely M T s x y out ∧ 100*errors out (lowProduct x y) ≤ n := by
      funext x y
      apply propext
      constructor
      · rintro ⟨r,out,permit,ok,err⟩
        exact ⟨out,permit s rfl ▸ ok,err⟩
      · rintro ⟨out,ok,err⟩
        exact ⟨s,out,by simp [Permits],ok,err⟩
    rwa [eq]
  · refine ⟨none,Or.inr sound,?_⟩
    have eq (x y : Word n) : Eligible (M:=M) (T:=T) none x y ↔ ∃ s out, timely M T s x y out := by
      constructor
      · rintro ⟨s,out,_,valid,_⟩
        exact ⟨s,out,valid⟩
      · rintro ⟨s,out,valid⟩
        exact ⟨s,out,by simp [Permits],valid,by simp [sound n T s x y out valid,errors]⟩
    have events := funext (fun x => funext (fun y => propext (eq x y)))
    rwa [events]

private theorem unique_output {mode : Option (Seed M T)} (single : mode.isSome = true ∨ Sound M)
    {s r : Seed M T} (hs : Permits mode s) (hr : Permits mode r) {x y a d : Word n}
    (ha : timely M T s x y a) (hd : timely M T r x y d) : a = d := by
  rcases single with fixed | sound
  · cases mode with
    | none => simp at fixed
    | some f =>
      have same : r = s := (hr f rfl).trans (hs f rfl).symm
      subst r
      have aBits := ((timely_path s x y a).mp ha).2
      have dBits := ((timely_path s x y d).mp hd).2
      exact funext fun i => M.bit_injective ((aBits i).symm.trans (dBits i))
  · exact (sound _ _ _ _ _ _ ha).trans (sound _ _ _ _ _ _ hd).symm

private theorem admitted_path {mode : Option (Seed M T)} (s : Seed M T) (hs : Permits mode s) :
    ∀ t, admitted mode t (extend s t) :=
  fun t f h => congrArg (fun seed => extend seed t) (hs f h)

private theorem seed_of_path {mode : Option (Seed M T)} {x y out : Word n} (coins : ℕ → M.Choice)
    (ok : ∀ t, admitted mode t (coins t))
    (acc : Accept (frozenRun M coins (initial M x y) (T+1)))
    (writes : writes M (config (frozenRun M coins (initial M x y) (T+1))) out) :
    ∃ s, Permits mode s ∧ timely M T s x y out := by
  let s : Seed M T := fun i => coins i.val
  have agree t (ht : t < T+1) : extend s t = coins t := by simp [s,extend,min_eq_left (by omega : t ≤ T)]
  refine ⟨s,fun f h => funext (fun i => ?_), (timely_path s x y out).mpr ?_⟩
  · simpa [s,extend,min_eq_left (Nat.le_of_lt_succ i.isLt)] using ok i.val f h
  · rw [prefix_coins _ _ agree]
    exact ⟨acc,writes⟩

private theorem density_fiber {h e : ℕ} (event : Word n → Word n → Prop)
    (record : Word n × Word n → TraceCode h e) :
    ∃ code, ∀ good : Word n → Word n → Prop,
      (∀ x y, event x y → record (x,y) = code → good x y) →
      density event ≤ (3:ℝ)^(h*e) * density good := by
  let inputs := Finset.univ.filter (fun xy : Word n × Word n => event xy.1 xy.2)
  obtain ⟨code,best⟩ := most_frequent_trace inputs record
  refine ⟨code,fun good keep => ?_⟩
  have inclus : inputs.filter (fun xy => record xy = code) ⊆
      Finset.univ.filter (fun xy : Word n × Word n => good xy.1 xy.2) := by
    intro xy mem
    obtain ⟨input,recorded⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,keep _ _ (Finset.mem_filter.mp input).2 recorded⟩
  have bound := best.trans (Nat.mul_le_mul_left _ (Finset.card_le_card inclus))
  unfold density
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (Nat.cast_nonneg _)

private theorem trace_loss {b : ℕ} (hb : 0 < b) (heads T : ℕ) (a : ℕ) (ha : 2*heads ≤ a) :
    (3:ℝ)^(heads * epochs T b) ≤ (2:ℝ) ^ ((a:ℝ)*(1+(T:ℝ)/b)) := by
  have div : ((T/b:ℕ):ℝ) ≤ (T:ℝ)/b :=
    (le_div_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast Nat.div_mul_le_self T b)
  calc
    _ ≤ (2^2:ℝ)^(heads * epochs T b) := by gcongr; norm_num
    _ = (2:ℝ)^((2*(heads * epochs T b):ℕ):ℝ) := by rw [Real.rpow_natCast]; exact (pow_mul ..).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have c : (2:ℝ)*heads ≤ a := by exact_mod_cast ha
      simp only [epochs,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      calc
        _ = (2*(heads:ℝ))*(((T/b:ℕ):ℝ)+1) := by ring
        _ ≤ _ := by rw [add_comm (1:ℝ)]; gcongr

attribute [local instance] OAI.Computability.MultitapeWeakETH.instFintypeTapes
/-- Lemma 2.3, with binary wire alphabets and the finite controller of the
physical machine. Both machine-dependent constants are uniform in n and T. -/
theorem coarseTraceBound : CoarseTraceBound := by
  intro M
  let heads := Fintype.card M.Tapes
  let A := 3+2*heads
  refine ⟨degreeFactor M,A,by dsimp [A]; omega,0,fun n _ T ret => ?_⟩
  let b := n.sqrt+1
  have hb : 0 < b := Nat.succ_pos _
  obtain ⟨mode,single,thresholdOk⟩ := select_mode ret
  let event := Eligible mode (n:=n)
  let seed (xy : Word n × Word n) : Seed M T :=
    if he : event xy.1 xy.2 then he.choose else Classical.choice inferInstance
  let record (xy : Word n × Word n) := traceOf M hb T (extend (seed xy)) (initial M xy.1 xy.2)
  obtain ⟨code,keep⟩ := density_fiber event record
  let start i := ((initial M (n:=n) (fun _ => false) (fun _ => false)).tape i).pos
  let base := bases M start code
  let G := traceNetwork M n b T base
  obtain ⟨tables,sem⟩ := exists_trace_tables (n:=n) hb T base (admitted mode)
  have good : density event ≤ (3:ℝ)^(heads * epochs T b) * density (G.Good tables) := by
    apply keep
    intro x y he follows
    let s := seed (x,y)
    have spec : ∃ out, Permits mode s ∧ timely M T s x y out ∧ 100*errors out (lowProduct x y) ≤ n := by
      simpa only [s,seed,dite_eq_left he] using he.choose_spec
    obtain ⟨out,permit,timelyOut,acc⟩ := spec
    have hs : (fun i => ((initial M x y).tape i).pos) = start :=
      funext ((initial_controller M x y (fun _ => false) (fun _ => false)).2)
    have fits : Follows b T base (extend s) (initial M x y) := by
      intro j hj
      have facts := traceOf_fits M hb T (extend s) (initial M x y) hj
      change record (x,y) = code at follows
      change traceOf M hb T (extend s) (initial M x y) = code at follows
      rwa [hs,follows] at facts
    obtain ⟨accept,write⟩ := (timely_path s x y out).mp timelyOut
    refine ⟨out,(sem x y out).mpr (history_of_path hb base _ x y out _ (admitted_path s permit)
      fits accept write),fun other hother => ?_,acc⟩
    have initFits := fits 0 (Nat.zero_le _)
    simp only [RunAt,cut,Nat.zero_mul,Nat.zero_min,frozenRun] at initFits
    obtain ⟨f,ok,ha,hw⟩ := path_of_history hb base _ ⟨extend s,admitted_path s permit⟩ x y other initFits
      ((sem x y other).mp hother)
    obtain ⟨r,hr,same⟩ := seed_of_path f ok ha hw
    exact unique_output single hr permit same timelyOut
  refine ⟨G,traceNetwork_bounded ..,?_,tables,?_⟩
  · have size : G.vertices*b ≤ A*(b+T+n) :=
      (traceNetwork_size M n b T base).trans (Nat.mul_le_mul_right _ (by dsimp [A]; omega))
    exact_mod_cast size
  · have bound := thresholdOk.trans good
    have large := trace_loss hb heads T A (by dsimp [A]; omega)
    have pos : (0:ℝ) ≤ density (G.Good tables) := by unfold density; positivity
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact bound.trans (mul_le_mul_of_nonneg_right large pos)

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ExternalRoot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging pin entropy to a point outside the placed network -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset MatrixMultiplication MatrixMultiplication.Foundation
open LabelHierarchyCounts StageHierarchyResources ConditionalLabels
open scoped Classical
noncomputable section

variable {K J E A : Type} [Field K] [Fintype J] [Fintype E] [Fintype A]

omit [Fintype J] in
private theorem withRoot_support (a b : E → J) (I : E → Type) [∀ e, Fintype (I e)]
    (z : ∀ j, (wireNetwork (k:=K) (some ∘ a) (some ∘ b) I).Basis j) (value : (e : E) → I e) :
    (fun j => withRootBasis a b I j (z (some j))) = edgeAssignment a b value ↔
      z = edgeAssignment (some ∘ a) (some ∘ b) value := by
  refine ⟨fun eq => ?_,fun eq => by subst z; rfl⟩
  funext v
  apply Prod.ext
  · funext e h
    subst v
    exact congrFun (congrFun (congrArg Prod.fst (congrFun eq (a e))) e) rfl
  · funext e h
    subst v
    exact congrFun (congrFun (congrArg Prod.snd (congrFun eq (b e))) e) rfl

set_option maxHeartbeats 650000 in
/-- An isolated site at the geometric root has unit tensor and contributes zero
pin charge. This permits taking the barycenter of the placement as root. -/
theorem paired_entropy_external_root {X : Type} [PseudoMetricSpace X]
    (realizable : VPVNP.WireGeometry.RealizableConfigurations K X) (place : J → X) (root : X)
    (a b : E → J) (w : E → ℕ) (Pin : J → Type) [∀ j, Fintype (Pin j)] (pin : ∀ j, A → Pin j)
    (p : FiniteLaw A) (labels : ℕ → A → Bool) (depth : ℕ)
    (separate : Function.Injective (labelRecordOf labels depth)) (u v : Fin depth → J)
    (maps : ∀ j, Pin j → (wireNetwork (k:=K) u v (fun _ => Bool)).Basis j →
      (wireNetwork (k:=K) a b (fun e => Fin (2^w e))).Basis j → K)
    (scalar : A → K) (nz : ∀ x, scalar x ≠ 0)
    (display : ∀ x, applyLocal (fun j => maps j (pin j x))
      (wireNetwork a b (fun e => Fin (2^w e))).coeff =
      fun z => if z = edgeAssignment u v (fun j => labels j x) then scalar x else 0) :
    (∑ l : Fin depth, (FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy l /
      Real.log 2 * dist (place (u l)) (place (v l))) ≤
      ∑ e, (w e:ℝ)*dist (place (a e)) (place (b e)) +
        ∑ j, finiteEntropy ((p.map (pin j)).mass)/Real.log 2 * dist root (place j) := by
  let extra (j : Option J) (x : A) : extraPin Pin j :=
    match j with | none => () | some k => pin k x
  let U := fun e => Fin (2^w e)
  let M (j : Option J) : extraPin Pin j →
      (wireNetwork (k:=K) (some ∘ u) (some ∘ v) (fun _ => Bool)).Basis j →
      (wireNetwork (k:=K) (some ∘ a) (some ∘ b) U).Basis j → K :=
    match j with
    | none => fun _ _ _ => 1
    | some k => fun t z y => maps k t (withRootBasis u v _ k z) (withRootBasis a b U k y)
  have showAt (x : A) : applyLocal (fun j => M j (extra j x))
      (wireNetwork (some ∘ a) (some ∘ b) U).coeff = fun z =>
        if z = edgeAssignment (some ∘ u) (some ∘ v) (fun l : Fin depth => labels l x) then scalar x else 0 := by
    funext z
    let old j := withRootBasis (K:=K) u v _ j (z (some j))
    have h := congrFun (display x) old
    rw [applyLocal_wireNetwork] at h ⊢
    simp only [Fintype.prod_option,M,extra,one_mul]
    apply h.trans
    have support := withRoot_support (K:=K) u v (fun _ => Bool) z (fun l => labels l x)
    split <;> rename_i condition
    · exact (ite_eq_left (support.mp condition)).symm
    · exact (ite_eq_right (fun eq => condition (support.mpr eq))).symm
  have bound := paired_entropy_at_placement realizable (fun j => j.elim root place) none
    (some ∘ a) (some ∘ b) w (extraPin Pin) extra p labels depth separate
    (some ∘ u) (some ∘ v) M scalar nz (by
      intro x
      apply (showAt x).trans
      funext z
      split <;> rfl)
  simp only [Fintype.sum_option,Function.comp_apply,Option.elim_some,Option.elim_none,dist_self,mul_zero,zero_add] at bound
  apply bound.trans_eq
  congr 1

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Retention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retained payload length after shift and valuation losses -/

namespace OAI.Computability.MultitapeWeakETH

/-- The joint-density fourth power and the valuation penalty pay exactly
for the discarded trailing zeros. Rounding the payload down to full periods
loses fewer than two periods, including the shift. -/
theorem retained_payload {n B u s : ℕ} (hB : 0 < B) (hu : u < B)
    {γ ρ K δ q : ℝ} (hγ : 0 < γ) (hK : 0 < K)
    (density : (2:ℝ)^(-ρ*n) ≤ δ)
    (quad : δ^4*((2:ℝ)^γ)^s ≤ K*q) :
    let L := B*((n-s-u)/B)
    0 < q ∧ (γ-4*ρ)*n-2*γ*B-Real.logb 2 K ≤ γ*L+Real.logb 2 q := by
  intro L
  have hδ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).trans_le density
  have hq : 0 < q := pos_of_mul_pos_right
    ((mul_pos (pow_pos hδ _) (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _)).trans_le quad) hK.le
  have logarithm := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (mul_pos (pow_pos hδ _) (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _)) quad
  have initial := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Real.rpow_pos_of_pos (by norm_num) _) density
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at initial
  rw [Real.logb_mul (pow_pos hδ _).ne'
    (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _).ne',
    Real.logb_mul hK.ne' hq.ne',Real.logb_pow,Real.logb_pow,
    Real.logb_rpow (by norm_num) (by norm_num)] at logarithm
  have left := Nat.mod_add_div (n-s-u) B
  have remnant := Nat.mod_lt (n-s-u) hB
  have length : n ≤ L+s+2*B := by dsimp [L]; omega
  have prices := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr length) hγ.le
  push_cast at prices
  norm_num at logarithm
  exact ⟨hq,by nlinarith only [initial,logarithm,prices]⟩

/-- Positive retained information forces a nonempty interval fitting
entirely after the valuation and shift, including for saturated subtraction. -/
theorem payload_fits {n B s u : ℕ} {q γ : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (info : 0 < γ*(B*((n-s-u)/B):ℕ)+Real.logb 2 q) :
    let L := B*((n-s-u)/B)
    0 < L ∧ s+u+L ≤ n ∧ B ∣ L := by
  intro L
  have logq := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hq hq'
  rw [Real.logb_one] at logq
  have pos : 0 < L := by
    by_contra! h
    have zero : B*((n-s-u)/B) = 0 := Nat.eq_zero_of_le_zero h
    simp [zero,logq.not_gt] at info
  have bound : L ≤ n-s-u := by simpa only [L,Nat.mul_comm B] using Nat.div_mul_le_self (n-s-u) B
  exact ⟨pos,by omega,dvd_mul_right B _⟩

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FieldColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the weighted four-column lemma to the successful field tables -/

namespace OAI.Computability.MultitapeWeakETH

open Finset
open scoped Classical BigOperators
noncomputable section

variable {n b : ℕ} {K : Type} [Field K] (G : Network n b)
    (tables : Word n → (v : Fin G.vertices) → G.View v → K)

/-- Residues are uniform words, including all inputs with leading zeros. -/
theorem residue_density (P : Word n → Word n → Prop) :
    density P = 𝔼 x : Fin (2^n), 𝔼 y : Fin (2^n),
      if P (residueWord n x) (residueWord n y) then (1:ℝ) else 0 := by
  let indicator (p : Word n × Word n) : ℝ := if P p.1 p.2 then 1 else 0
  let eqv := (residueWord n).prodCongr (residueWord n)
  have equiv := Fintype.expect_equiv eqv (indicator ∘ eqv) indicator (fun _ => rfl)
  rw [← Finset.expect_product']
  simp only [univ_product_univ]
  calc
    density P = 𝔼 p, indicator p := by simp [density,indicator,Fintype.expect_eq_sum_div_card]
    _ = _ := equiv.symm

theorem rowMass_le_one (c : Fin 4 → Fin (2^n)) : rowMass G tables c ≤ 1 := by
  unfold rowMass
  simpa using (expect_le_expect (s:=univ) (g:=fun _ => (1:ℝ)) (fun x _ =>
    show (if commonRows G tables c x then (1:ℝ) else 0) ≤ 1 by split <;> norm_num))

theorem exists_field_columns (u : ℕ) {γ : ℝ} (hγ : γ < 1) :
    ∃ c : Fin 4 → Fin (2^n), c 2-c 3 = 2^u*(c 0-c 1) ∧
      (density (G.FieldGood tables))^4*((2:ℝ)^γ)^(trailing n (c 0-c 1).val) ≤
        (1+1/(2-(2:ℝ)^γ))*rowMass G tables c := by
  let good (x y : Fin (2^n)) := decide (G.FieldGood tables (residueWord n x) (residueWord n y))
  obtain ⟨y,z,y',z',shift,h⟩ := exists_shifted_columns n u good hγ
  let c := quadColumns y z y' z'
  refine ⟨c,shift,?_⟩
  have joint (x : Fin (2^n)) :
      (if commonRows G tables c x then (1:ℝ) else 0) =
        ((if good x y then 1 else 0)*(if good x y' then 1 else 0)) *
        ((if good x z then 1 else 0)*(if good x z' then 1 else 0)) := by
    have iff : commonRows G tables c x = true ↔
        ((good x y ∧ good x z) ∧ (good x y' ∧ good x z')) := by
      simp [commonRows,good,c,quadColumns,Fin.forall_fin_succ, and_assoc]
    simp only [iff]
    split_ifs <;> simp_all
  rw [residue_density,rowMass]
  simp_rw [joint]
  simpa only [good,decide_eq_true_eq,show c 0 = y by rfl,show c 1 = z by rfl] using h

theorem joinPayload_low {L : ℕ} (fits : L ≤ n) (h : Fin (2^(n-L))) (l : Fin (2^L)) :
    (joinPayload n L fits (h,l)).val % 2^L = l.val := by
  change (l.val+2^L*h.val) % 2^L = _
  simp [Nat.mod_eq_of_lt l.isLt]

namespace FoldedNetwork

/-- Once the high input bits and the four columns have been fixed, a
successful low part selects four near-product outputs. Their corrected
display has the odd multiple of that low part at both shifted endpoints. -/
theorem returns_on_low {N L s u d : ℕ} [NeZero N] (hb : 0 < b)
    (fits : s+u+L ≤ n) (odd : Odd d) (hL : L ≤ n) (high : Fin (2^(n-L)))
    (low : Fin (2^L)) (c : Fin 4 → Fin (2^n))
    (factor : (c 0-c 1).val = 2^s*d) (shift : c 2-c 3=2^u*(c 0-c 1))
    (good : commonRows G tables c (joinPayload n L hL (high,low))) :
    let x := joinPayload n L hL (high,low)
    let target := fun i => x*c i
    let w := oddMultiplier L d odd low
    let l := position s (show s+L ≤ n by omega)
    let r := position (s+u) fits
    ∃ (z : Fin 4 → Word n) (k : K), k ≠ 0 ∧ (∀ i, 100*errors (z i) (residueWord n (target i)) ≤ n) ∧
      VPVNP.WireTensor.applyLocal (fun v => maps G hb l r (fun i => tables (residueWord n (c i)))
        v (pinFor G (residueWord n x) (errorMasks b z target) v)) (typedSupply G K (N:=N)).coeff =
        fun ext => if ext = VPVNP.WireTensor.edgeAssignment (destination G hb ∘ l) (destination G hb ∘ r)
          (fun j : Fin L => w.val.testBit j.val) then k else 0 := by
  intro x target w l r
  have allGood : ∀ i, G.FieldGood tables (residueWord n x) (residueWord n (c i)) := of_decide_eq_true good
  choose z support err using allGood
  choose k nz returns using support
  refine ⟨z,∏ i,k i,prod_ne_zero_iff.mpr (fun i _ => nz i),?_,?_⟩
  · simpa only [lowProduct_residueWord] using err
  have intervals := shifted_payload odd fits x (c 0-c 1) (c 2-c 3) factor shift
  have same : (⟨x.val % 2^L,Nat.mod_lt _ (by positivity)⟩ : Fin (2^L)) = low :=
    Fin.ext (joinPayload_low hL high low)
  dsimp only at intervals
  rw [same] at intervals
  apply corrected_display G hb s u fits _ _ z k returns target w
  · change (x*c 0-x*c 1).val / 2^s % 2^L = _
    rw [← mul_sub]
    exact intervals.1
  · change (x*c 2-x*c 3).val / 2^(s+u) % 2^L = _
    rw [← mul_sub]
    exact intervals.2

end FoldedNetwork
end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InputCharge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging only the low input coordinates at the original sites -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open MatrixMultiplication MatrixMultiplication.Foundation Finset
open scoped Classical BigOperators
noncomputable section
variable {n b L : ℕ} (G : Network n b)

attribute [local instance] OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeLocalBitsInput
private theorem bit_site (v : Fin G.vertices) (i : G.localBits G.input v) (hb : 0 < b) :
    G.input (Network.blockIndex hb i.val) = v := by
  obtain ⟨j,hj,hv⟩ := i.property
  exact (congrArg G.input (Fin.ext hj.symm)).trans hv

theorem varying_card (hb : 0 < b) (v : Fin G.vertices) :
    Fintype.card (Varying G L v) ≤ b := by
  let pos (i : Varying G L v) := n-1-i.val.val.val
  let rem (i : Varying G L v) : Fin b := ⟨pos i%b,Nat.mod_lt _ hb⟩
  have inj : Function.Injective rem := by
    intro i j h
    have same := G.input.injective ((bit_site G v i.val hb).trans (bit_site G v j.val hb).symm)
    have div : pos i / b = pos j / b := congrArg Fin.val same
    have mod : pos i % b = pos j % b := congrArg Fin.val h
    have split := Nat.mod_add_div (pos i) b
    rw [div,mod,Nat.mod_add_div] at split
    apply Subtype.ext
    apply Subtype.ext
    apply Fin.ext
    dsimp [pos] at split
    have hi := i.val.val.isLt
    have hj := j.val.val.isLt
    omega
  simpa using Fintype.card_le_of_injective rem inj

theorem total_varying (hb : 0 < b) : ∑ v, Fintype.card (Varying G L v) ≤ L := by
  let coord (s : (v : Fin G.vertices) × Varying G L v) : Fin L :=
    ⟨n-1-s.2.val.val.val,s.2.property⟩
  have inj : Function.Injective coord := by
    rintro ⟨v,i⟩ ⟨w,j⟩ eq
    have h : n-1-i.val.val.val = n-1-j.val.val.val := congrArg Fin.val eq
    have hi := i.val.val.isLt
    have hj := j.val.val.isLt
    have bits : i.val.val = j.val.val := Fin.ext (by omega)
    have sites := (bit_site G v i.val hb).symm
    rw [bits,bit_site] at sites
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext (Subtype.ext bits))
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_le_of_injective coord inj

theorem joinPayload_high (fits : L ≤ n) (h : Fin (2^(n-L))) (l : Fin (2^L)) :
    (joinPayload n L fits (h,l)).val / 2^L = h.val := by
  change (l.val+2^L*h.val)/2^L = h.val
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt l.isLt,zero_add]

/-- All rows in the support have the same high bits. At a vertex, its
input pin factors through the Boolean coordinates below the payload cutoff. -/
theorem input_entropy {A : Type} [Fintype A] (p : FiniteLaw A) (fits : L ≤ n)
    (high : Fin (2^(n-L))) (low : A → Fin (2^L)) (v : Fin G.vertices) :
    let row (a : A) := residueWord n (joinPayload n L fits (high,low a))
    finiteEntropy (p.map (fun a (i : G.localBits G.input v) => row a i.val)).mass ≤
      Fintype.card (Varying G L v)*Real.log 2 := by
  intro row
  let restrict (a : A) (i : Varying G L v) := row a i.val.val
  let fill (s : Varying G L v → Bool) (i : G.localBits G.input v) :=
    if h : n-1-i.val.val < L then s ⟨i,h⟩ else high.val.testBit (n-1-i.val.val-L)
  have same (a : A) (i : G.localBits G.input v) : fill (restrict a) i = row a i.val := by
    by_cases h : n-1-i.val.val < L
    · simp [fill,h,restrict]
    · simp only [fill,h,dite_false,row,residueWord_digit]
      rw [← joinPayload_high fits high (low a),Nat.testBit_div_two_pow]
      congr 1
      omega
  have h := (p.map restrict).map_entropy_le fill
  rw [DualEntropyHelpers.map_comp_mass] at h
  simp_rw [funext (same _)] at h
  apply h.trans
  have bound := (p.map restrict).entropy_le_log_card
  simpa only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using bound

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.RamseyFive_Entropy_Law
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpRamseyFive.FiniteEntropy
open scoped BigOperators Classical

variable {α β : Type*} [Fintype α] [Fintype β]

lemma point_log_ratio (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p → 0 < q) : p-q ≤ p*Real.log (p/q) := by
  by_cases h : p=0
  · simp [h,hq]
  · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm h)
    have hq' := hpq hp'
    have hl := Real.log_le_sub_one_of_pos (div_pos hq' hp')
    have hm := mul_le_mul_of_nonneg_left hl hp
    rw [Real.log_div (ne_of_gt hq') (ne_of_gt hp')] at hm
    rw [Real.log_div h (ne_of_gt hq')]
    have he : p*(q/p-1)=q-p := by field_simp
    rw [he] at hm
    nlinarith

end SharpRamseyFive.FiniteEntropy

end OAI
end

section
-- module Solutions.OAIQ684.RamseyFive_Entropy_Map
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpRamseyFive.FiniteEntropy
open scoped BigOperators Classical
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma sum_map (p : Law α) (f : α → β) (w : β → ℝ) :
    (∑ b,map p f b*w b) = ∑ a,p a*w (f a) := by
  change (∑ b,(∑ a,if f a=b then p a else 0)*w b)=_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  classical
  simp [ite_mul]

end SharpRamseyFive.FiniteEntropy

end OAI
end

section
-- module Solutions.OAIQ684.RamseyFive_Entropy_EntropyCrossEntropy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpRamseyFive.FiniteEntropy

section
open scoped BigOperators Classical
variable {α β : Type*} [Fintype α] [Fintype β]

theorem entropy_le_cross_entropy (p : Law α) (q : α → ℝ)
    (hq : ∀ a,0≤q a) (hs : ∑ a,q a≤1) (hac : ∀ a,0<p a → 0<q a) :
    entropy p≤ -(∑ a,p a*Real.log (q a)) := by
  have hh:=Finset.sum_le_sum (fun a (_ : a∈Finset.univ) =>
    point_log_ratio (p a) (q a) (p.nonneg a) (hq a) (hac a))
  rw [Finset.sum_sub_distrib,p.sum_one] at hh
  have he (a : α) : p a*Real.log (p a/q a)=p a*Real.log (p a)-p a*Real.log (q a) := by
    by_cases hz : p a=0
    · simp [hz]
    · rw [Real.log_div hz (ne_of_gt (hac a (lt_of_le_of_ne (p.nonneg a) (Ne.symm hz)))),mul_sub]
  simp only [he,Finset.sum_sub_distrib] at hh
  unfold entropy
  linarith

end

open scoped BigOperators Classical

end SharpRamseyFive.FiniteEntropy

end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MaskEntropy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_entropy _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.MatrixMultiplication.Foundation.entropyTerm_one _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging blockwise error masks by their marginal entropies -/

namespace OAI.Computability.MultitapeWeakETH

open MatrixMultiplication.Foundation Finset
open scoped Classical BigOperators

private theorem block_entropy {A : Type*} [Fintype A] (p : FiniteLaw A) (w : ℕ)
    (mask : A → Fin w → Bool) {e : ℝ} (he : 0 < e) (hsmall : e ≤ 1/2) :
    finiteEntropy ((p.map mask).mass) ≤
      ∑ a, p.mass a * (-(w:ℝ)*Real.log (1-e) +
        ((univ.filter fun i => mask a i).card : ℝ)*(Real.log (1-e)-Real.log e)) := by
  let prob (b : Bool) := if b then e else 1-e
  let q (x : Fin w → Bool) := ∏ i, prob (x i)
  have positive (b : Bool) : 0 < prob b := by cases b <;> simp [prob] <;> linarith
  have total : ∑ x, q x = 1 := by
    change (∑ x : Fin w → Bool, ∏ i, prob (x i)) = 1
    rw [← Fintype.prod_sum]
    simp [prob]
  let m := SharpRamseyFive.FiniteEntropy.map (asLaw p) mask
  have cross := SharpRamseyFive.FiniteEntropy.entropy_le_cross_entropy m q
    (fun x => (prod_pos fun i _ => positive (x i)).le) total.le
    (fun x _ => prod_pos fun i _ => positive (x i))
  have agrees : finiteEntropy (p.map mask).mass = SharpRamseyFive.FiniteEntropy.entropy m := by
    simp only [finiteEntropy,entropyTerm,SharpRamseyFive.FiniteEntropy.entropy,← sum_neg_distrib,
      neg_mul]
    rfl
  rw [agrees]
  apply cross.trans_eq
  rw [SharpRamseyFive.FiniteEntropy.sum_map]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  have point (i : Fin w) : Real.log (prob (mask a i)) =
      Real.log (1-e) + (if mask a i then Real.log e-Real.log (1-e) else 0) := by
    cases h : mask a i <;> simp [prob]
  change -(p.mass a*Real.log (∏ i, prob (mask a i))) = _
  rw [Real.log_prod (fun i _ => (positive (mask a i)).ne')]
  simp only [point,sum_add_distrib,sum_ite,sum_const_zero,add_zero,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

/-- If all masks together have weight at most en, their block marginal
entropies cost at most n times the binary entropy in natural logarithms. The
blocks can have different widths and arbitrary dependencies. -/
theorem mask_entropy {A V : Type*} [Fintype A] [Fintype V] (p : FiniteLaw A)
    (width : V → ℕ) (mask : (v : V) → A → Fin (width v) → Bool)
    {e : ℝ} (he : 0 < e) (hsmall : e ≤ 1/2)
    (weight : ∀ a, (∑ v, ((univ.filter fun i => mask v a i).card : ℝ)) ≤ e * ∑ v, (width v:ℝ)) :
    ∑ v, finiteEntropy ((p.map (mask v)).mass) ≤ (∑ v, (width v:ℝ))*Real.binEntropy e := by
  let g := Real.log (1-e)-Real.log e
  have hg : 0 ≤ g := sub_nonneg.mpr (Real.log_le_log he (by linarith))
  apply (sum_le_sum (s := univ) (fun v _ => block_entropy p _ (mask v) he hsmall)).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ a, p.mass a * ((∑ v, (width v:ℝ))*Real.binEntropy e) := by
      apply sum_le_sum
      intro a _
      rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,sum_neg_distrib]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg a)
      have h := mul_le_mul_of_nonneg_right (weight a) hg
      simp only [g] at h
      rw [Real.binEntropy,Real.log_inv,Real.log_inv]
      nlinarith only [h]
    _ = _ := by rw [← sum_mul,p.total,one_mul]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MaskCharge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entropy of the four physical masks on each block processor -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open Finset MatrixMultiplication MatrixMultiplication.Foundation
open scoped BigOperators Classical
noncomputable section

private theorem flatten_injective {b : ℕ} : Function.Injective (flatten (b:=b)) := by
  intro p q eq
  funext r i
  simpa [flatten] using congrFun eq (finProdFinEquiv (r,i))

private theorem mask_at {n b : ℕ} (z : Fin 4 → Word n) (target : Fin 4 → Fin (2^n))
    (r : Fin 4) (j : Block n b) (i : Fin b) :
    errorMasks b z target r j i = true ↔
      ∃ hi : j.val*b+i.val < n, z r (⟨_,hi⟩ : Fin n).rev ≠ residueWord n (target r) (⟨_,hi⟩ : Fin n).rev := by
  rw [errorMasks,Difference.maskFor,← residueWord_reverse]
  by_cases pos : j.val*b+i.val < n
  · have eq (x : Word n) :
        Difference.message b j.val (List.ofFn x).reverse i = x (⟨_,pos⟩ : Fin n).rev := by
      have idx : j.val*b+i.val < (List.ofFn x).reverse.length := by simpa using pos
      simp only [Difference.message,List.getElem?_eq_getElem idx,Option.getD_some,List.getElem_reverse,List.getElem_ofFn]
      apply congrArg x
      apply Fin.ext
      simp only [List.length_ofFn,Fin.val_rev]
      omega
    rw [eq,eq]
    simp [pos]
  · simp [Difference.message,pos]

private theorem card_as_sum {I : Type} [Fintype I] (p : I → Bool) :
    (univ.filter fun i => p i).card = ∑ i, if p i then 1 else 0 := by simp

private theorem column_weight {n b : ℕ} (hb : 0 < b) (z : Fin 4 → Word n)
    (target : Fin 4 → Fin (2^n)) (r : Fin 4) :
    (∑ j : Block n b, (univ.filter fun i => errorMasks b z target r j i).card) ≤
      errors (z r) (residueWord n (target r)) := by
  let bad := univ.filter fun ji : Block n b × Fin b => errorMasks b z target r ji.1 ji.2
  have sum : (∑ j : Block n b, (univ.filter fun i => errorMasks b z target r j i).card) = bad.card := by
    unfold bad
    simp_rw [card_as_sum]
    rw [Fintype.sum_prod_type]
  rw [sum]
  let index (p : ↥bad) : Fin n :=
    (⟨p.val.1.val*b+p.val.2.val,((mask_at z target r _ _).mp (mem_filter.mp p.property).2).choose⟩ : Fin n).rev
  apply card_le_card_of_injective (f:=fun p => ⟨index p,mem_filter.mpr
    ⟨mem_univ _,((mask_at z target r _ _).mp (mem_filter.mp p.property).2).choose_spec⟩⟩)
  intro p q h
  have idx := congrArg (fun v => (Fin.rev v.val).val) h
  change (Fin.rev (index p)).val = (Fin.rev (index q)).val at idx
  simp only [index,Fin.rev_rev] at idx
  have high := congrArg (· / b) idx
  have low := congrArg (· % b) idx
  simp [Nat.mul_comm _ b,Nat.mul_add_div hb,Nat.div_eq_of_lt p.val.2.isLt,Nat.div_eq_of_lt q.val.2.isLt,
    Nat.mod_eq_of_lt p.val.2.isLt,Nat.mod_eq_of_lt q.val.2.isLt] at high low
  exact Subtype.ext (Prod.ext (Fin.ext high) (Fin.ext low))

/-- Four padded block masks are one joint site pin. Padding adds coordinates
with zero error. The law on the returned rows can be arbitrary. -/
theorem processor_entropy {A : Type} [Fintype A] {n b : ℕ} (hb : 0 < b) (p : FiniteLaw A)
    (z : A → Fin 4 → Word n) (target : A → Fin 4 → Fin (2^n))
    (budget : ∀ x r, 100*errors (z x r) (residueWord n (target x r)) ≤ n) :
    (∑ j : Block n b, finiteEntropy (p.map (fun x r => errorMasks b (z x) (target x) r j)).mass) ≤
      ((n ⌈/⌉ b : ℕ):ℝ)*(4*b:ℕ)*Real.binEntropy (1/100) := by
  let m := n ⌈/⌉ b
  let raw (j : Fin m) (x : A) := fun r => errorMasks b (z x) (target x) r j
  let mask (j : Fin m) (x : A) := flatten (raw j x)
  have weight (x : A) : (∑ j : Fin m, (univ.filter fun i => mask j x i).card) ≤ 4*(n/100) := by
    have per (j : Fin m) : (univ.filter fun i => mask j x i).card =
        ∑ r, (univ.filter fun i => raw j x r i).card := by
      simp_rw [card_as_sum]
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv finProdFinEquiv.symm
      intro i
      rfl
    simp_rw [per]
    rw [sum_comm]
    have total := sum_le_sum (s:=univ) (fun (r : Fin 4) _ =>
      (column_weight hb (z x) (target x) r).trans (show errors (z x r) (residueWord n (target x r)) ≤ n/100 by
        have := budget x r; omega))
    simpa [raw,m] using total
  have cap : n ≤ m*b := by rw [mul_comm]; exact (ceilDiv_le_iff_le_mul hb).mp le_rfl
  have charged := mask_entropy p (fun _ : Fin m => 4*b) mask (e:=1/100) (by norm_num) (by norm_num) (by
    intro x
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Nat.cast_sum]
    have h : 100*(∑ j : Fin m, (univ.filter fun i => mask j x i).card) ≤ m*(4*b) := by
      calc
        _ ≤ 100*(4*(n/100)) := Nat.mul_le_mul_left 100 (weight x)
        _ = 4*(n/100*100) := by ring
        _ ≤ 4*(m*b) := Nat.mul_le_mul_left _ ((Nat.div_mul_le_self n 100).trans cap)
        _ = _ := by ring
    exact (by
      push_cast at *
      have bound := Nat.cast_le (α:=ℝ) |>.mpr h
      push_cast at bound
      linarith))
  have ent (j : Fin m) : finiteEntropy (p.map (mask j)).mass = finiteEntropy (p.map (raw j)).mass := by
    rw [← DualEntropyHelpers.map_comp_mass p (raw j) flatten]
    exact (p.map (raw j)).map_entropy_of_injective _ flatten_injective
  simpa only [ent,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using charged

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PinBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint pin budget for one fixed high input part and four columns -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork
open Finset MatrixMultiplication.Foundation
open scoped BigOperators Classical
noncomputable section
variable {n b N L : ℕ} {A : Type} [Fintype A] (G : Network n b)

theorem pin_budget (hb : 0 < b) (p : FiniteLaw A) (fits : L ≤ n) (high : Fin (2^(n-L)))
    (low : A → Fin (2^L)) (z : A → Fin 4 → Word n) (target : A → Fin 4 → Fin (2^n))
    (budget : ∀ x r, 100*errors (z x r) (residueWord n (target x r)) ≤ n) :
    let h := charge G (N:=N) p (rowPin G fits high low z target)
    (∀ v, 0 ≤ h v ∧ h v ≤ 4*b) ∧
      ∑ v, h v ≤ L + ((n ⌈/⌉ b : ℕ):ℝ)*(4*b:ℕ)*entropyBits (1/100) := by
  intro h
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have input (v : Fin G.vertices) : h (original G v) ≤ Fintype.card (Varying G L v) := by
    apply (div_le_iff₀ logpos).mpr
    convert! input_entropy G p fits high low v using 1
    all_goals try with_reducible_and_instances rfl
    unfold rowPin original pinFor
    congr!
    subst_vars
    rfl
  have proc (j : Block n b) : h (processor G j) ≤ 4*b := by
    apply (div_le_iff₀ logpos).mpr
    apply ((p.map (rowPin G (N:=N) fits high low z target (processor G j))).entropy_le_log_card).trans_eq
    have card : Fintype.card (Pin G (processor G (N:=N) j)) = 2^(b*4) := by
      rw [← Nat.card_eq_fintype_card]
      simp [processor,Pin,Word,pow_mul]
    rw [card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    push_cast
    ring
  have term (t : Fin N) : h (terminal G t) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ logpos.le
    apply ((p.map (rowPin G fits high low z target (terminal G t))).entropy_le_log_card).trans_eq
    have card : Fintype.card (Pin G (terminal G t)) = 1 := by
      rw [← Nat.card_eq_fintype_card]
      simp [terminal,Pin]
    simp [card]
  constructor
  · intro v
    refine ⟨div_nonneg (p.map _).entropy_nonneg logpos.le,?_⟩
    rcases v with v | j | t
    · apply (input v).trans
      have le : (Fintype.card (Varying G L v):ℝ) ≤ b := by exact_mod_cast varying_card G hb v
      linarith [Nat.cast_nonneg (α:=ℝ) b]
    · exact proc j
    · exact (term t).trans (by positivity)
  · have I := sum_le_sum (s:=univ) (fun v _ => input v)
    have total := Nat.cast_le (α:=ℝ) |>.mpr (total_varying (L:=L) G hb)
    push_cast at total
    have T := sum_le_sum (s:=univ) (fun t _ => term t)
    have P : ∑ j : Block n b, h (processor G j) ≤
        ((n ⌈/⌉ b : ℕ):ℝ)*(4*b:ℕ)*entropyBits (1/100) := by
      change ∑ j, finiteEntropy (p.map (rowPin G fits high low z target (processor G j))).mass / Real.log 2 ≤ _
      rw [← sum_div,entropyBits,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ logpos.le
      convert! processor_entropy hb p z target budget using 1
      all_goals try with_reducible_and_instances rfl
    simp only [sum_const_zero] at T
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    exact (add_le_add (I.trans total) (add_le_add P T)).trans_eq (by ring)

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShiftLaw
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entropy price of a retained payload on the common folded supply -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork
open VPVNP.WireTensor MatrixMultiplication.Foundation Finset
open scoped Classical BigOperators
noncomputable section

variable {n b N Q : ℕ} [NeZero N] [NeZero b] {K X : Type} [Field K] [PseudoMetricSpace X]
    (G : Network n b) (tables : Word n → (v : Fin G.vertices) → G.View v → K)

/-- All prices use the same graph, side lengths, scale and root. Only the
source law, rate profile, pins and local matrices vary with the shift. -/
theorem shift_law (realizable : VPVNP.WireGeometry.RealizableConfigurations K X)
    (place : Site G N → X) (root : X) (a : ℝ) (ha : 0 ≤ a)
    (s d : ℕ) (t : Fin N) (c : Fin 4 → Fin (2^n))
    (factor : (c 0-c 1).val = 2^s*d) (odd : Odd d) (shift : c 2-c 3=2^(t.val*b)*(c 0-c 1))
    (fits : s+t.val*b+Q*(N*b) ≤ n) (pos : 0 < rowMass G tables c) :
    let L := Q*(N*b)
    ∃ (rate : Fin L → ℝ) (h : Site G N → ℝ),
      (∀ j, 0 ≤ rate j ∧ rate j ≤ 1) ∧ (∀ v, 0 ≤ h v ∧ h v ≤ 4*b) ∧
      L + Real.logb 2 (rowMass G tables c) ≤ ∑ j, rate j ∧
      (∑ v, h v) ≤ L + ((n ⌈/⌉ b : ℕ):ℝ)*(4*b:ℕ)*entropyBits (1/100) ∧
      (∑ j, rate j*(a*dist (place (terminal G (foldedTerminal s j)))
        (place (terminal G (foldedTerminal s j+t))))) ≤
        supplyCost G place a + ∑ v, h v*(a*dist (place v) root) := by
  intro L
  have hL : L ≤ n := by dsimp [L]; omega
  let good := commonRows G tables c
  obtain ⟨high,size⟩ := fix_high_payload hL odd good (show rowMass G tables c ≤ _ by rfl)
  let lows := univ.filter fun low => good (joinPayload n L hL (high,low))
  change rowMass G tables c*(2:ℝ)^L ≤ ((lows.image (oddMultiplier L d odd)).card:ℝ) at size
  rw [card_image_of_injective _ (oddMultiplier L d odd).injective] at size
  have positive := (mul_pos pos (pow_pos (by norm_num : (0:ℝ)<2) L)).trans_le size
  let _ : Nonempty ↥lows := (card_pos.mp (Nat.cast_pos.mp positive)).to_subtype
  let p := FiniteLaw.uniform ↥lows
  let low (x : ↥lows) := x.val
  let word (x : ↥lows) := oddMultiplier L d odd (low x)
  have inj : Function.Injective word := (oddMultiplier L d odd).injective.comp Subtype.val_injective
  let target (x : ↥lows) (i : Fin 4) := joinPayload n L hL (high,low x)*c i
  let labels := payloadLabels word
  let rate := bitRate p labels L
  let hb := NeZero.pos b
  let l := position s (show s+L ≤ n by dsimp [L]; omega)
  let r := position (s+t.val*b) fits
  have rows (x : ↥lows) := returns_on_low (N:=N) G tables hb fits odd hL high (low x) c factor shift
    ((mem_filter.mp x.property).2)
  choose z scalar nz budget disp using rows
  let pin := rowPin (N:=N) G hL high low z target
  let h := charge G p pin
  have pinBound := pin_budget (N:=N) G hb p hL high low z target budget
  refine ⟨rate,h,bitRate_range p labels L,pinBound.1,?_,pinBound.2,?_⟩
  · rw [show (∑ j, rate j) = _ from sum_bitRate word inj,Fintype.card_coe]
    have logSize := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (mul_pos pos (pow_pos (by norm_num) _)) size
    rw [Real.logb_mul pos.ne' (pow_pos (by norm_num) _).ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at logSize
    linarith
  · let u := destination G (N:=N) hb ∘ l
    let v := destination G (N:=N) hb ∘ r
    let M := binaryMaps G (N:=N) hb l r (fun i => tables (residueWord n (c i)))
    have paired := paired_entropy_external_root realizable place root (src G) (dst G) (width G)
      (Pin G) pin p labels L (payload_separates word inj) u v M scalar nz (by
        intro x
        apply (binary_contraction G hb l r _ (fun v => pin v x)).trans
        apply (disp x).trans
        funext y
        split <;> first | rfl | (split <;> first | rfl | contradiction))
    have left (j : Fin L) : u j = terminal G (foldedTerminal s j) := by
      apply congrArg (terminal G)
      apply Fin.ext
      exact (foldedTerminal_val s j).symm
    have right (j : Fin L) : v j = terminal G (foldedTerminal s j+t) :=
      congrArg (terminal G) (Difference.shifted_terminal t s j)
    change (∑ j, rate j * dist (place (u j)) (place (v j))) ≤
      (∑ e, (width G e:ℝ)*dist (place (src G e)) (place (dst G e))) +
      ∑ v, h v * dist root (place v) at paired
    simp_rw [left,right] at paired
    have scaled := mul_le_mul_of_nonneg_left paired ha
    simp only [supplyCost]
    simp_rw [mul_left_comm _ a _,← mul_sum,← mul_add]
    simpa only [dist_comm root] using scaled

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RetainedSupply
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Averaging field-slice entropy over every folded shift -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open Finset
open scoped BigOperators Classical
noncomputable section

theorem gamma_range : 0 < gamma ∧ gamma < 1 := by
  have h : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  constructor
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  · unfold gamma
    linarith [show (0:ℝ) < 1/Real.sqrt 2 by positivity]

theorem quadConstant_pos : 0 < quadConstant gamma := by
  have lt : (2:ℝ)^gamma < 2 := by simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) gamma_range.2
  unfold quadConstant
  positivity

variable {n b N : ℕ} [NeZero N] [NeZero b] {K X : Type} [Field K] [PseudoMetricSpace X]
    (G : Network n b) (tables : Word n → (v : Fin G.vertices) → G.View v → K)

private theorem retained_shift (realizable : VPVNP.WireGeometry.RealizableConfigurations K X)
    (p : Site G N → X) (o : X) (a : ℝ) (ha : 0 ≤ a)
    (densityBound : (2:ℝ)^(-rho*n) ≤ density (G.FieldGood tables))
    (info : 0 < retainedInfo n (N*b)) (t : Fin N) :
    ∃ (Q s : ℕ) (logDensity : ℝ) (rate : Fin (Q*(N*b)) → ℝ) (h : Site G N → ℝ),
      0 < Q ∧ Q*(N*b) ≤ n ∧ (∀ j, 0 ≤ rate j ∧ rate j ≤ 1) ∧
      (∀ v, 0 ≤ h v ∧ h v ≤ 4*b) ∧ (Q*(N*b):ℕ)+logDensity ≤ ∑ j, rate j ∧
      retainedInfo n (N*b) ≤ gamma*(Q*(N*b):ℕ)+logDensity ∧
      (∑ v, h v) ≤ (Q*(N*b):ℕ)+maskCost n b ∧
      (∑ j, rate j*(a*dist (p (terminal G (foldedTerminal s j)))
        (p (terminal G (foldedTerminal s j+t))))) ≤
        supplyCost G p a + ∑ v, h v*(a*dist (p v) o) := by
  let u := t.val*b
  let B := N*b
  have hB : 0 < B := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have hu : u < B := Nat.mul_lt_mul_of_pos_right t.isLt (NeZero.pos _)
  obtain ⟨c,shift,quad⟩ := exists_field_columns G tables u gamma_range.2
  let s := trailing n (c 0-c 1).val
  let Q := (n-s-u)/B
  obtain ⟨hq,val⟩ := retained_payload hB hu gamma_range.1 quadConstant_pos densityBound quad
  change retainedInfo n B ≤ gamma*(B*Q:ℕ)+Real.logb 2 (rowMass G tables c) at val
  obtain ⟨len,fits,_⟩ := payload_fits (n:=n) (B:=B) (s:=s) (u:=u) hq (rowMass_le_one G tables c) (info.trans_le val)
  change 0 < B*Q at len
  change s+u+B*Q ≤ n at fits
  rw [Nat.mul_comm B Q] at val len fits
  obtain ⟨d,odd,factor⟩ := trailing_odd_factor (x:=(c 0-c 1).val) (n:=n) (by change s < n; omega)
  obtain ⟨rate,h,hr,hh,source,pins,demand⟩ := shift_law G tables realizable p o a ha s d t c
    factor odd shift fits hq
  exact ⟨Q,s,_,rate,h,Nat.pos_of_mul_pos_right len,by change Q*B ≤ n; omega,hr,hh,source,val,pins,demand⟩

/-- The root bound and the error-mask budget pay for all advice. The
independent terminal-pair deviation is charged only after averaging shifts. -/
theorem retained_supply (realizable : VPVNP.WireGeometry.RealizableConfigurations K X)
    (p : Site G N → X) (o : X) (a E : ℝ) (ha : 0 ≤ a)
    (densityBound : (2:ℝ)^(-rho*n) ≤ density (G.FieldGood tables))
    (info : 0 < retainedInfo n (N*b))
    (center : ∀ h : Site G N → ℝ, (∀ v, 0 ≤ h v ∧ h v ≤ 4*b) →
      (∑ v, h v*(a*dist (p v) o)) ≤ (∑ v, h v)/Real.sqrt 2 +
        Real.sqrt (4*b*∑ v, h v)*Real.sqrt E) :
    let d (i j : Fin N) := a*dist (p (terminal G i)) (p (terminal G j))
    retainedInfo n (N*b) - maskCost n b / Real.sqrt 2 -
      Real.sqrt (4*b*(n+maskCost n b))*Real.sqrt E -
      (n:ℝ)*(𝔼 i, 𝔼 j, |d i j-1|) ≤ supplyCost G p a := by
  intro d
  choose Q s logDensity rate h pos len range hbounds source valuation pins demand using
    retained_shift G tables realizable p o a ha densityBound info
  let cost (t : Fin N) := ∑ v, h t v*(a*dist (p v) o)
  apply supply_from_entropy Q s pos len d rate range logDensity cost _ _ source _ demand
  intro t
  have charged := center _ (hbounds t)
  have sumBound := pins t
  have lenBound : ((Q t*(N*b):ℕ):ℝ) ≤ n := by exact_mod_cast len t
  have maxSum := sumBound.trans (add_le_add lenBound (le_refl _))
  have errBound := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left maxSum (by positivity : (0:ℝ) ≤ 4*b))) (Real.sqrt_nonneg E)
  have linear := div_le_div_of_nonneg_right sumBound (Real.sqrt_nonneg 2)
  rw [add_div] at linear
  have val := valuation t
  simp only [gamma,sub_mul,one_mul,one_div,inv_mul_eq_div] at val
  dsimp only [cost]
  linarith only [charged,errBound,linear,val]

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldSize
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed fold ratio and the positive entropy margin -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

noncomputable section

theorem maskEntropy_nonneg : 0 ≤ entropyBits (1/100) :=
  div_nonneg (Real.binEntropy_nonneg (by norm_num) (by norm_num)) (Real.log_nonneg (by norm_num))

/-- A fold into floor(m/r) terminals has bounded fan-in, and pays at most
one extra block of padding even when n is not divisible by b. -/
theorem fold_size (n b r : ℕ) (hb : 0 < b) (hr : 0 < r) (large : r+2 ≤ n ⌈/⌉ b) :
    let m := n ⌈/⌉ b
    let N := m/r
    0 < N ∧ N ≤ m ∧ m ≤ 2*r*N ∧ m ≤ n ∧ m*b ≤ n+b ∧ r*b ≤ n ∧ r*(N*b) ≤ 2*n := by
  intro m N
  have pos : 0 < N := Nat.div_pos (by omega) hr
  have fan : m ≤ 2*r*N := by
    have rem := Nat.mod_lt m hr
    have split := Nat.mod_add_div m r
    have lower := Nat.le_mul_of_pos_right r pos
    change r ≤ r*(m/r) at lower
    dsimp only [N]
    rw [show 2*r*(m/r) = 2*(r*(m/r)) by ring]
    omega
  have round : m*b ≤ n+b := (Nat.div_mul_le_self (n+b-1) b).trans (by omega)
  have rb : r*b ≤ n := by
    have h := (Nat.mul_le_mul_right b (show r+1 ≤ m by omega)).trans round
    rw [Nat.add_mul,one_mul] at h
    omega
  have m_le_n := (ceilDiv_le_iff_le_mul hb).mpr (Nat.le_mul_of_pos_left n hb)
  refine ⟨pos,Nat.div_le_self ..,fan,m_le_n,round,rb,?_⟩
  calc
    r*(N*b) = (N*r)*b := by ring
    _ ≤ m*b := Nat.mul_le_mul_right b (Nat.div_mul_le_self m r)
    _ ≤ n+b := round
    _ ≤ _ := by have := Nat.le_mul_of_pos_left b hr; omega

/-- A single fold ratio works for every large block count. The gain is
linear in n after accounting for valuation, rounding and mask entropy. -/
theorem fold_margin :
    ∃ (τ : ℝ) (r m₀ : ℕ), 0 < τ ∧ 0 < r ∧ r+2 ≤ m₀ ∧ ∀ n b, 0 < b → m₀ ≤ n ⌈/⌉ b →
      let m := n ⌈/⌉ b
      let N := m/r
      0 < retainedInfo n (N*b) ∧
      τ*n ≤ retainedInfo n (N*b)-maskCost n b/Real.sqrt 2 ∧
      maskCost n b ≤ 8*entropyBits (1/100)*n := by
  let H := entropyBits (1/100)
  let R := Real.sqrt 2
  have rp : 0 < R := by positivity
  have Hpos : 0 ≤ H := maskEntropy_nonneg
  let gap := gamma-4*rho-4*H/R
  have gp : 0 < gap := by
    have h := trace_density_margin
    dsimp [gap,gamma,rho,H,R]
    ring_nf at h ⊢
    linarith
  obtain ⟨r,hr⟩ := exists_nat_gt (max 1 ((4*gamma+4*H/R)/(gap/4)))
  have rpos : 0 < r := by have := (le_max_left ..).trans_lt hr; exact_mod_cast (by linarith : (0:ℝ) < r)
  have ratio := (div_lt_iff₀ (by positivity : 0 < gap/4)).mp ((le_max_right ..).trans_lt hr)
  obtain ⟨m₁,hm₁⟩ := exists_nat_ge (Real.logb 2 (quadConstant gamma)/(gap/4))
  refine ⟨gap/2,r,max (r+2) m₁,by positivity,rpos,le_max_left ..,?_⟩
  intro n b hb large m N
  obtain ⟨_,_,_,mn,round,rb,period⟩ := fold_size n b r hb rpos ((le_max_left ..).trans large)
  have nh : 0 < n := by omega
  have bn : b ≤ n := (Nat.le_mul_of_pos_left b rpos).trans rb
  have mask : maskCost n b ≤ 4*H*(n+b) := by
    unfold maskCost
    push_cast
    calc
      _ = 4*H*((m*b:ℕ):ℝ) := by push_cast <;> ring
      _ ≤ _ := by gcongr; exact_mod_cast round
  have sum : maskCost n b ≤ 8*H*n := by
    have bound : (b:ℝ) ≤ n := by exact_mod_cast bn
    nlinarith only [mask,mul_le_mul_of_nonneg_left bound Hpos]
  have bdiv : (b:ℝ) ≤ n/r := (le_div_iff₀ (Nat.cast_pos.mpr rpos)).mpr (by
    rw [mul_comm]; exact_mod_cast rb)
  have Bdiv : ((N*b:ℕ):ℝ) ≤ 2*n/r := (le_div_iff₀ (Nat.cast_pos.mpr rpos)).mpr (by
    rw [mul_comm]; exact_mod_cast period)
  have losses : (4*gamma+4*H/R)*((n:ℝ)/r) ≤ gap/4*n := by
    have h := mul_le_mul_of_nonneg_right ratio.le (show 0 ≤ (n:ℝ)/r by positivity)
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    field_simp
  have constant : Real.logb 2 (quadConstant gamma) ≤ gap/4*n := by
    have h := (div_le_iff₀ (by positivity : 0 < gap/4)).mp hm₁
    have hn : (m₁:ℝ) ≤ n := by exact_mod_cast ((le_max_right ..).trans large).trans mn
    nlinarith only [h,mul_le_mul_of_nonneg_left hn (show 0 ≤ gap/4 by positivity)]
  have adv := div_le_div_of_nonneg_right mask rp.le
  have penalty := mul_le_mul_of_nonneg_left Bdiv (show 0 ≤ 2*gamma by have := gamma_range.1; positivity)
  have pad := mul_le_mul_of_nonneg_left bdiv (show 0 ≤ 4*H/R by positivity)
  have gain : gap/2*n ≤ retainedInfo n (N*b)-maskCost n b/R := by
    unfold retainedInfo
    dsimp only [gap] at losses constant ⊢
    ring_nf at adv pad losses penalty constant ⊢
    linarith only [adv,pad,losses,penalty,constant]
  have pos : 0 < gap/2*(n:ℝ) := by positivity
  have charge : 0 ≤ maskCost n b/R := by unfold maskCost; have := maskEntropy_nonneg; positivity
  exact ⟨by linarith only [pos,gain,charge],gain,sum⟩

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FieldLower
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The characteristic-zero field-table lower bound for multiplication -/

namespace OAI.Computability.MultitapeWeakETH

open FoldedNetwork Finset
open scoped BigOperators Classical
noncomputable section

/-- The multiplication case at the post-trace density and Hamming error
thresholds. The size constant and the minimum block count depend only on
the degree/width bound, uniformly over all widths and tables. -/
theorem fieldTableBound_of_price (price : PriceZero) : FieldTableBound (AlgebraicClosure ℚ) := by
  intro D
  obtain ⟨τ,r,m₁,τpos,rpos,large₁,margin⟩ := fold_margin
  let C := 2*r
  obtain ⟨K,Kpos,m₂,geom⟩ := folded_geometry price D C
  let W : ℝ := (D+2:ℕ)
  let d : ℝ := (4*D+7+C:ℕ)
  let F := 8*entropyBits (1/100)
  have Wpos : 0 ≤ W := by dsimp [W] <;> positivity
  have dpos : 0 ≤ d := by dsimp [d] <;> positivity
  have Fpos : 0 ≤ F := mul_nonneg (by norm_num) maskEntropy_nonneg
  let U := costCoefficient W d K C F
  have Upos : 0 ≤ U := by dsimp [U,costCoefficient] <;> positivity
  let x := min 1 (τ/(2*(U+1)))
  have xpos : 0 < x := lt_min (by norm_num) (by positivity)
  have xle : x ≤ 1 := min_le_left ..
  have small : U*x < τ := by
    have h := (le_div_iff₀ (show 0 < 2*(U+1) by positivity)).mp (min_le_right 1 (τ/(2*(U+1))))
    change x*(2*(U+1)) ≤ τ at h
    nlinarith only [h,xpos,mul_nonneg Upos xpos.le]
  let c := x^2*Real.sqrt (Real.log 2)/3
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m₃,expBound⟩ := exists_nat_ge (Real.exp 1)
  refine ⟨c,by dsimp [c] <;> positivity,max m₁ (max m₂ m₃),?_⟩
  intro n b hb hm G bounded tables densityBound
  let _ : NeZero b := ⟨hb.ne'⟩
  let m := n ⌈/⌉ b
  let N := m/r
  have large : m₁ ≤ m := (le_max_left ..).trans hm
  obtain ⟨Npos,Nsmall,fold,mn,round,rb,_⟩ := fold_size n b r hb rpos (large₁.trans large)
  let _ : NeZero N := ⟨Npos.ne'⟩
  let P := Fintype.card (Site G N)
  have mP : m ≤ P := by
    simp only [P,Fintype.card_sum,Fintype.card_fin]
    exact (Nat.le_add_right m N).trans (Nat.le_add_left ..)
  have count := site_count G (N:=N) Nsmall
  change P ≤ 3*G.vertices at count
  have geomSize : m₂ ≤ P := ((le_max_left ..).trans ((le_max_right ..).trans hm)).trans mP
  obtain ⟨X,p,o,a,apos,edges,deviation,center⟩ := geom hb G geomSize fold bounded
  obtain ⟨info,gain,mask⟩ := margin n b hb large
  let E := K*P/Real.log P
  have available := retained_supply G tables X.realizable p o a E apos.le densityBound info center
  dsimp only at available
  by_contra! short
  have mpos : 0 < m := by omega
  have npos : 0 < n := mpos.trans_le mn
  have expP : Real.exp 1 ≤ P := expBound.trans (by
    exact_mod_cast ((le_max_right ..).trans ((le_max_right ..).trans hm)).trans mP)
  have logP : 1 ≤ Real.log P := by simpa using Real.log_le_log (Real.exp_pos _) expP
  have graph : (P:ℝ)/Real.sqrt (Real.log P) ≤ x^2*m := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
    have logs := Real.log_le_log (Nat.cast_pos.mpr mpos) (Nat.cast_le.mpr mP)
    have h : (P:ℝ) ≤ 3*G.vertices := by exact_mod_cast count
    apply h.trans
    apply (mul_le_mul_of_nonneg_left short.le (by norm_num : (0:ℝ) ≤ 3)).trans
    unfold c scale
    rw [Real.logb,Real.sqrt_div (Real.log_nonneg (by exact_mod_cast mpos))]
    calc
      _ = x^2*m*Real.sqrt (Real.log m) := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr logtwo)]
        rfl
      _ ≤ _ := by gcongr
  have bn : b ≤ n := (Nat.le_mul_of_pos_left b rpos).trans rb
  have pad : (m:ℝ)*b ≤ 2*n := by exact_mod_cast round.trans (show n+b ≤ 2*n by omega)
  have Hpos : 0 ≤ maskCost n b := by unfold maskCost; have := maskEntropy_nonneg; positivity
  have cap := small_graph_cost Wpos dpos Kpos.le (Nat.cast_nonneg C) Fpos xpos.le xle
    (Nat.cast_nonneg n) (Nat.cast_nonneg b) (Nat.cast_nonneg m) (Nat.cast_pos.mpr Npos)
    (Nat.cast_nonneg P) Hpos logP graph (by exact_mod_cast fold) pad mask
  dsimp only at cap
  have terminal := mul_le_mul_of_nonneg_left deviation (Nat.cast_nonneg n)
  have demand : τ*n ≤ W*b*Real.sqrt (d*P)*Real.sqrt E +
      Real.sqrt (4*b*(n+maskCost n b))*Real.sqrt E + n*Real.sqrt (12*E/N) := by
    have edge : supplyCost G p a ≤ W*b*Real.sqrt (d*P)*Real.sqrt E := by
      simpa only [W,Nat.cast_mul] using edges
    linarith only [gain,available,terminal,edge]
  exact ((mul_lt_mul_of_pos_right small (Nat.cast_pos.mpr npos)).not_ge (demand.trans cap))

end
end OAI.Computability.MultitapeWeakETH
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
-- module Solutions.OAIQ684.MultitapeWeakETH_Reduction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.prefix_zero _root_.OAI.Computability.MultitapeWeakETH.PhysicalBlocks.readCell_store _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From coarse traces and partial tables to the tape bound -/

namespace OAI.Computability.MultitapeWeakETH

open Filter

private theorem block_estimates (n : ℕ) (hn : 4 ≤ n) :
    let b := n.sqrt + 1
    let m := n ⌈/⌉ b
    n.sqrt ≤ m ∧ n ≤ b * m ∧ n ≤ m ^ 4 := by
  dsimp only
  let m := n ⌈/⌉ (n.sqrt+1)
  have cover : n ≤ (n.sqrt+1)*m := (ceilDiv_le_iff_le_mul (Nat.succ_pos _)).mp le_rfl
  have hs : n.sqrt ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_left (n.sqrt+1) (Nat.succ_le_of_lt h)
    nlinarith [Nat.sqrt_le n]
  have two : 2 ≤ m := (Nat.le_sqrt.mpr hn).trans hs
  refine ⟨hs, cover, cover.trans ?_⟩
  calc
    _ ≤ (m+1)*m := Nat.mul_le_mul_right _ (by omega)
    _ ≤ m^2*m^2 := Nat.mul_le_mul (by nlinarith [Nat.mul_le_mul_left m two])
      (by nlinarith [Nat.mul_le_mul_left m two])
    _ = _ := by ring

private theorem eventually_trace_loss (A : ℕ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, (T : ℝ) ≤ scale n →
      A * (1 + (T : ℝ) / (n.sqrt + 1 : ℕ)) ≤ (n : ℝ)/1000 := by
  have pos : (0 : ℝ) < A := by exact_mod_cast hA
  let K : ℝ := 2000 * A
  have hk : 0 < K := by dsimp [K] <;> positivity
  have slack : 0 < Real.log 2 / K^2 := by positivity
  have little := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound slack)
  filter_upwards [little, eventually_ge_atTop (2000*A+1)] with n small hn
  intro T hT
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  change ‖Real.log (n : ℝ)‖ ≤ _ * ‖(n : ℝ)‖ at small
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)] at small
  let b : ℝ := (n.sqrt+1 : ℕ)
  have hb : 0 < b := by dsimp [b] <;> positivity
  have sq : (n : ℝ) ≤ b^2 := by dsimp [b]; exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have scaled : Real.logb 2 n ≤ (b/K)^2 := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num)), div_pow]
    calc
      _ ≤ _ := small
      _ ≤ (Real.log 2 / K^2) * b^2 := mul_le_mul_of_nonneg_left sq slack.le
      _ = _ := by ring
  have root := Real.sqrt_le_sqrt scaled
  rw [Real.sqrt_sq (div_nonneg hb.le hk.le)] at root
  have dt : (T : ℝ)/b ≤ n/K := by
    apply (div_le_iff₀ hb).mpr
    exact hT.trans ((mul_le_mul_of_nonneg_left root (Nat.cast_nonneg n)).trans_eq (by ring))
  have half : (A : ℝ) ≤ (n : ℝ)/2000 := by
    have low : 2000*A ≤ n := by omega
    have realLow : (2000:ℝ)*A ≤ n := by exact_mod_cast low
    linarith
  change A * (1 + (T : ℝ)/b) ≤ _
  calc
    _ ≤ A * (1 + (n : ℝ)/K) := by gcongr
    _ = A + (n : ℝ)/2000 := by dsimp [K]; field_simp
    _ ≤ _ := by linarith

theorem retained_lower_bound (trace : CoarseTraceBound) (table : PartialTableBound)
    (M : Machine) : LowerBound (retained M) := by
  obtain ⟨D,A,hA,N,extract⟩ := trace M
  obtain ⟨c,hc,m₀,hard⟩ := table D
  have apos : (0 : ℝ) < A := by exact_mod_cast hA
  have grow := Real.tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop
    (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  let constant := min 1 (c / (4*A))
  refine ⟨constant, lt_min zero_lt_one (by positivity), eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (max N (m₀*m₀))),
    eventually_trace_loss A hA, grow.eventually_ge_atTop (12*A/c)] with n hn loss large
  intro T good
  have hn4 : 4 ≤ n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have nonneg : 0 ≤ scale n := mul_nonneg hnpos.le (Real.sqrt_nonneg _)
  by_cases fast : (T : ℝ) ≤ scale n
  · let b := n.sqrt+1
    let m := n ⌈/⌉ b
    obtain ⟨hs,cover,four⟩ := block_estimates n hn4
    obtain ⟨G,bounded,size,tables,goodrows⟩ := extract n (by omega) T good
    have retainedRows : (2 : ℝ)^(-(11/1000 : ℝ)*n) ≤ density (G.Good tables) := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) goodrows
      linarith [loss T fast]
    have min_m : m₀ ≤ m := (Nat.le_sqrt.mpr (by omega)).trans hs
    have lb := hard n b (Nat.succ_pos _) min_m G bounded tables retainedRows
    have logs := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hnpos
      (show (n : ℝ) ≤ (m:ℝ)^4 by exact_mod_cast four)
    rw [Real.logb_pow] at logs
    have mpos : 1 ≤ m := (Nat.le_sqrt.mpr (by omega)).trans hs
    have root := Real.sqrt_le_sqrt logs
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ (4:ℕ))] at root
    norm_num at root
    try rw [show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]] at root
    have sizes : (n:ℝ) ≤ (b:ℝ)*m := by exact_mod_cast cover
    have demands : c * scale n ≤ 2*((G.vertices:ℝ)*b) := by
      unfold scale at lb ⊢
      calc
        _ ≤ c * (((b:ℝ)*m) * (2 * Real.sqrt (Real.logb 2 m))) := by gcongr
        _ = 2 * ((c * (m * Real.sqrt (Real.logb 2 m))) * b) := by ring
        _ ≤ _ := by gcongr
    have bsmall : (b:ℝ) ≤ 2*n := by
      exact_mod_cast (show b ≤ 2*n by dsimp [b]; have := Nat.sqrt_le_self n; omega)
    have overhead : 12*A*n ≤ c * scale n := by
      change 12*A/c ≤ Real.sqrt (Real.logb 2 n) at large
      have aux := (div_le_iff₀ hc).mp large
      unfold scale
      nlinarith only [mul_le_mul_of_nonneg_right aux hnpos.le]
    have main : c * scale n ≤ 4*A*T := by
      nlinarith only [demands,size,overhead,mul_le_mul_of_nonneg_left bsmall apos.le]
    calc
      constant * scale n ≤ (c/(4*A))*scale n := mul_le_mul_of_nonneg_right (min_le_right ..) nonneg
      _ = (c * scale n)/(4*A) := by ring
      _ ≤ T := (div_le_iff₀ (by positivity)).mpr (by linarith)
  · exact (mul_le_of_le_one_left nonneg (min_le_left ..)).trans (le_of_not_ge fast)

theorem main_of_tables (trace : CoarseTraceBound)
    (table : PartialTableBound) : MainStatement := by
  intro M
  obtain ⟨c,hc,N,lower⟩ := retained_lower_bound trace table M
  constructor
  · refine ⟨c,hc,N,fun n hn T ⟨law,success⟩ => ?_⟩
    obtain ⟨seed,bound⟩ := fix_private_coins M n T law
    exact lower n hn T (.inl ⟨seed,success.trans bound⟩)
  · exact fun sound => ⟨c,hc,N,fun n hn T mass => lower n hn T (.inr ⟨sound,mass⟩)⟩

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multitape integer multiplication under Weak ETH

The hypothesis `WeakETH` in `Price` rules out a deterministic power saving in
the exponent for 3-SAT measured by variable count. The algorithm in
`MiddleDecision` gives `PriceZero` under this hypothesis. The partial table
bound and the coarse trace of a tape computation then imply `MainStatement`
in `Machine`.

For each machine, a success probability of at least 2^(-n/100) on uniform
input pairs forces a deadline of Ω(n√log n). The randomized machine may
make up to n/100 errors in the low n product bits. A sound nondeterministic
machine must write those bits exactly whenever it accepts with an output.

The companion module `NearRoot` combines this bound with the uniform
multiplication algorithm to identify the infimum of the achievable exponents.
-/

namespace OAI.Computability.MultitapeWeakETH

/-- The tape lower bound follows from the characteristic-zero Price alternative. -/
theorem main_of_price (price : PriceZero) : MainStatement :=
  main_of_tables coarseTraceBound (partialTableBound_of_field (fieldTableBound_of_price price))

/-- For each fixed machine the randomized and sound nondeterministic lower
bounds are uniform in all sufficiently large input lengths and all deadlines. -/
theorem main_of_weakETH_oai (weak : WeakETH) : MainStatement :=
  main_of_price (price_of_variable_weakETH weak)

end OAI.Computability.MultitapeWeakETH
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.main_of_weakETH_oai := @OAI.Computability.MultitapeWeakETH.main_of_weakETH_oai
