-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.FoldedNetwork.folded_geometry
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T16:52:55.952888+00:00
-- url     : https://prove2.me/submissions/f00b823d-5853-474f-8e79-4ce35ceb3e5a

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Torsor.Defs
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
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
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
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684.FockCircuits_Laplace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits

private theorem weighted_exp_le_three
    (x q s t u L H : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u) :
    q * Real.exp (-t * x) ≤
      Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) +
      Real.exp (-t * L) * (if x ≤ H then q else 0) +
      Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
  have hlow : 0 ≤ Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (Real.exp_nonneg _))
  have hcut : 0 ≤ (if x ≤ H then q else 0) := by
    by_cases hx : x ≤ H
    · simpa [hx] using hq
    · simp [hx]
  have hmiddle : 0 ≤ Real.exp (-t * L) * (if x ≤ H then q else 0) :=
    mul_nonneg (Real.exp_nonneg _) hcut
  have hhigh : 0 ≤ Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (Real.exp_nonneg _))
  by_cases hxL : x ≤ L
  · have hexp : -t * x ≤ (u - t) * L + -u * x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hxL)]
    have hbound :
        q * Real.exp (-t * x) ≤
          Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) := by
      calc
        q * Real.exp (-t * x) ≤ q * Real.exp ((u - t) * L + -u * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
        _ = Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) := by
          rw [Real.exp_add]
          ring
    linarith
  · by_cases hxH : x ≤ H
    · have hexp : -t * x ≤ -t * L := by
        nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge hxL))]
      have hbound :
          q * Real.exp (-t * x) ≤
            Real.exp (-t * L) * (if x ≤ H then q else 0) := by
        rw [ite_eq_left hxH]
        calc
          q * Real.exp (-t * x) ≤ q * Real.exp (-t * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
          _ = Real.exp (-t * L) * q := mul_comm _ _
      linarith
    · have hexp : -t * x ≤ -(t - s) * H + -s * x := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hst)
          (sub_nonneg.mpr (le_of_not_ge hxH))]
      have hbound :
          q * Real.exp (-t * x) ≤
            Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
        calc
          q * Real.exp (-t * x) ≤ q * Real.exp (-(t - s) * H + -s * x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
          _ = Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
            rw [Real.exp_add]
            ring
      linarith

theorem laplaceSeries_three_evaluations
    (q : ℕ → ℝ) (H : ℕ) (s t u L : ℝ)
    (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u)
    (hsum_s : Summable fun e : ℕ => q e * Real.exp (-s * (e : ℝ)))
    (hsum_t : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hsum_u : Summable fun e : ℕ => q e * Real.exp (-u * (e : ℝ))) :
    laplaceSeries q t -
        Real.exp ((u - t) * L) * laplaceSeries q u -
        Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s ≤
      Real.exp (-t * L) * cumulativeWeight q H := by
  let qH : ℕ → ℝ := fun e => if e ≤ H then q e else 0
  have hzero : ∀ e ∉ Finset.range (H + 1), qH e = 0 := by
    intro e he
    have hnot : ¬e ≤ H := fun hle =>
      he (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp only [qH, ite_eq_right hnot]
  have hsum_qH : Summable qH := summable_of_ne_finset_zero hzero
  have hqH_sum : (∑' e : ℕ, qH e) = cumulativeWeight q H := by
    rw [tsum_eq_sum (s := Finset.range (H + 1)) hzero]
    unfold cumulativeWeight
    apply Finset.sum_congr rfl
    intro e he
    simp only [qH, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp he))]
  have hpoint (e : ℕ) :
      q e * Real.exp (-t * (e : ℝ)) ≤
        Real.exp ((u - t) * L) * (q e * Real.exp (-u * (e : ℝ))) +
        Real.exp (-t * L) * qH e +
        Real.exp (-(t - s) * (H : ℝ)) * (q e * Real.exp (-s * (e : ℝ))) := by
    simpa only [qH, Nat.cast_le] using
      weighted_exp_le_three (e : ℝ) (q e) s t u L (H : ℝ) (hq e) ht hst htu
  have hright :
      HasSum
        (fun e : ℕ =>
          Real.exp ((u - t) * L) * (q e * Real.exp (-u * (e : ℝ))) +
          Real.exp (-t * L) * qH e +
          Real.exp (-(t - s) * (H : ℝ)) * (q e * Real.exp (-s * (e : ℝ))))
        (Real.exp ((u - t) * L) * laplaceSeries q u +
          Real.exp (-t * L) * (∑' e : ℕ, qH e) +
          Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s) := by
    exact ((hsum_u.hasSum.mul_left _).add (hsum_qH.hasSum.mul_left _)).add
      (hsum_s.hasSum.mul_left _)
  have hbound := hasSum_le hpoint hsum_t.hasSum hright
  rw [hqH_sum] at hbound
  change laplaceSeries q t ≤
    Real.exp ((u - t) * L) * laplaceSeries q u +
      Real.exp (-t * L) * cumulativeWeight q H +
      Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s at hbound
  linarith

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Asymptotics
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits

open Filter
open scoped Topology

theorem cumulativeWeight_pos (q : ℕ → ℝ) (H : ℕ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) :
    0 < cumulativeWeight q H := by
  apply hq0.trans_le
  exact Finset.single_le_sum (fun e _ => hq e) (by simp)

theorem laplaceSeries_pos (q : ℕ → ℝ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    0 < laplaceSeries q t := by
  have h := hsum.le_tsum 0 fun e _ =>
    mul_nonneg (hq e) (Real.exp_nonneg _)
  apply hq0.trans_le
  simpa only [laplaceSeries, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    using h

theorem cumulativeWeight_le_exp_mul_laplaceSeries
    (q : ℕ → ℝ) (H : ℕ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    cumulativeWeight q H ≤ Real.exp (t * (H : ℝ)) * laplaceSeries q t := by
  have hpoint (e : ℕ) (he : e ∈ Finset.range (H + 1)) :
      q e ≤ Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ))) := by
    have heH : (e : ℝ) ≤ H := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp he)
    have heq : Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ))) =
        q e * Real.exp (t * ((H : ℝ) - e)) := by
      rw [show t * ((H : ℝ) - e) = t * (H : ℝ) + -t * (e : ℝ) by ring,
        Real.exp_add]
      ring
    rw [heq]
    have hexp : 1 ≤ Real.exp (t * ((H : ℝ) - e)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg ht (sub_nonneg.mpr heH))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (hq e)
  calc
    cumulativeWeight q H ≤ (Finset.range (H + 1)).sum
        (fun e => Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ)))) :=
      Finset.sum_le_sum hpoint
    _ = Real.exp (t * (H : ℝ)) * (Finset.range (H + 1)).sum
        (fun e => q e * Real.exp (-t * (e : ℝ))) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (t * (H : ℝ)) * laplaceSeries q t := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact hsum.sum_le_tsum _ fun e _ => mul_nonneg (hq e) (Real.exp_nonneg _)

theorem log_cumulativeWeight_le (q : ℕ → ℝ) (H : ℕ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (ht : 0 ≤ t)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    Real.log (cumulativeWeight q H) ≤ t * (H : ℝ) + Real.log (laplaceSeries q t) := by
  have h := Real.log_le_log (cumulativeWeight_pos q H hq hq0)
    (cumulativeWeight_le_exp_mul_laplaceSeries q H t hq ht hsum)
  rwa [Real.log_mul (Real.exp_ne_zero _) (laplaceSeries_pos q t hq hq0 hsum).ne',
    Real.log_exp] at h

theorem exp_difference_tendsto_zero {α : Type*} {l : Filter α}
    {scale f g : α → ℝ} {A B : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B)) (hBA : B < A) :
    Tendsto (fun n => Real.exp (g n - f n)) l (𝓝 0) := by
  have hdiff := (hg.sub hf).neg_mul_atTop (sub_neg.mpr hBA) hscale
  have hd : Tendsto (fun n => g n - f n) l atBot := by
    refine hdiff.congr' ?_
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  exact Real.tendsto_exp_atBot.comp hd

theorem eventually_half_exp_le_of_three_evaluations
    {α : Type*} {l : Filter α} {scale f g h D : α → ℝ} {A B C : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B))
    (hh : Tendsto (fun n => h n / scale n) l (𝓝 C))
    (hBA : B < A) (hCA : C < A)
    (hD : ∀ᶠ n in l, Real.exp (f n) - Real.exp (g n) - Real.exp (h n) ≤ D n) :
    ∀ᶠ n in l, Real.exp (f n) / 2 ≤ D n := by
  have hg0 := exp_difference_tendsto_zero hscale hf hg hBA
  have hh0 := exp_difference_tendsto_zero hscale hf hh hCA
  have hsmall : ∀ᶠ n in l,
      Real.exp (g n - f n) + Real.exp (h n - f n) < 1 / 2 := by
    exact (hg0.add hh0).eventually_lt_const (by norm_num)
  filter_upwards [hD, hsmall] with n hn hsmall
  have hprod (x : ℝ) : Real.exp x = Real.exp (f n) * Real.exp (x - f n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_lt_mul_of_pos_left hsmall (Real.exp_pos (f n))
  rw [mul_add, ← hprod (g n), ← hprod (h n)] at hmul
  linarith

theorem eventually_log_lower_of_three_evaluations
    {α : Type*} {l : Filter α} {scale f g h D : α → ℝ} {A B C : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B))
    (hh : Tendsto (fun n => h n / scale n) l (𝓝 C))
    (hBA : B < A) (hCA : C < A)
    (hD : ∀ᶠ n in l, Real.exp (f n) - Real.exp (g n) - Real.exp (h n) ≤ D n)
    {a : ℝ} (ha : a < A) :
    ∀ᶠ n in l, a < Real.log (D n) / scale n := by
  have hhalf := eventually_half_exp_le_of_three_evaluations hscale hf hg hh hBA hCA hD
  have hlogscale : Tendsto (fun n => Real.log 2 / scale n) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hnorm : Tendsto (fun n => (f n - Real.log 2) / scale n) l (𝓝 A) := by
    simpa only [sub_div, sub_zero] using hf.sub hlogscale
  filter_upwards [hhalf, hnorm.eventually_const_lt ha, hscale.eventually_gt_atTop 0]
    with n hn hnorm hnpos
  have hp : 0 < Real.exp (f n) / 2 := div_pos (Real.exp_pos _) (by norm_num)
  have hlog := Real.log_le_log hp hn
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hlog
  exact hnorm.trans_le (div_le_div_of_nonneg_right hlog hnpos.le)

theorem scaled_laplace_log_tendsto {α : Type*} {l : Filter α}
    (q : ℕ → ℝ) {scale : α → ℝ} {I c : ℝ}
    (hscale : Tendsto scale l atTop) (hc : 0 < c)
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun n => Real.log (laplaceSeries q (c / scale n)) / scale n)
      l (𝓝 (I / c)) := by
  have ht : Tendsto (fun n => c / scale n) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hscale, ?_⟩
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    exact div_pos hc hn
  have h := (hZ.comp ht).div_const c
  refine h.congr' ?_
  filter_upwards [hscale.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp [hc.ne', hn.ne']

theorem exp_laplaceSeries_three_evaluations
    (q : ℕ → ℝ) (H : ℕ) (s t u L : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u)
    (hsum_s : Summable fun e : ℕ => q e * Real.exp (-s * (e : ℝ)))
    (hsum_t : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hsum_u : Summable fun e : ℕ => q e * Real.exp (-u * (e : ℝ))) :
    Real.exp (t * L + Real.log (laplaceSeries q t)) -
        Real.exp (u * L + Real.log (laplaceSeries q u)) -
        Real.exp (t * L - (t - s) * (H : ℝ) + Real.log (laplaceSeries q s)) ≤
      cumulativeWeight q H := by
  have h := laplaceSeries_three_evaluations q H s t u L hq ht hst htu
    hsum_s hsum_t hsum_u
  have hs := laplaceSeries_pos q s hq hq0 hsum_s
  have htpos := laplaceSeries_pos q t hq hq0 hsum_t
  have hu := laplaceSeries_pos q u hq hq0 hsum_u
  calc
    _ = Real.exp (t * L) *
        (laplaceSeries q t - Real.exp ((u - t) * L) * laplaceSeries q u -
          Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s) := by
      rw [Real.exp_add, Real.exp_log htpos,
        Real.exp_add, Real.exp_log hu,
        Real.exp_add, Real.exp_log hs]
      rw [show u * L = t * L + (u - t) * L by ring,
        show t * L - (t - s) * (H : ℝ) = t * L + -(t - s) * (H : ℝ) by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (t * L) * (Real.exp (-t * L) * cumulativeWeight q H) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = cumulativeWeight q H := by
      rw [← mul_assoc, ← Real.exp_add]
      simp only [show t * L + -t * L = 0 by ring, Real.exp_zero, one_mul]

private theorem normalized_energy_term (H : ℕ) (hH : 0 < H) (a : ℝ) :
    ((a / Real.sqrt (H : ℝ)) * (H : ℝ)) / Real.sqrt (H : ℝ) = a := by
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  calc
    _ = a * (H : ℝ) /
        (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) := by ring
    _ = a := by rw [Real.mul_self_sqrt (Nat.cast_nonneg H)]; field_simp [hHR]

private theorem energy_laplace_log_tendsto
    (q : ℕ → ℝ) (a b I : ℝ) (hb : 0 < b)
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun H : ℕ =>
      ((a / Real.sqrt (H : ℝ)) * (H : ℝ) +
        Real.log (laplaceSeries q (b / Real.sqrt (H : ℝ)))) / Real.sqrt (H : ℝ))
      atTop (𝓝 (a + I / b)) := by
  have hscale : Tendsto (fun H : ℕ => Real.sqrt (H : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hterm : Tendsto (fun H : ℕ =>
      ((a / Real.sqrt (H : ℝ)) * (H : ℝ)) / Real.sqrt (H : ℝ)) atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    exact (normalized_energy_term H hH a).symm
  simpa only [add_div] using hterm.add (scaled_laplace_log_tendsto q hscale hb hZ)

theorem eventually_log_cumulativeWeight_lower
    (q : ℕ → ℝ) (c r : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (hc : 0 < c) (hr : 1 < r)
    (hsum : ∀ t : ℝ, 0 < t →
      Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 (c ^ 2)))
    {a : ℝ} (ha : a < c / r ^ 3 + c / r) :
    ∀ᶠ H : ℕ in atTop,
      a < Real.log (cumulativeWeight q H) / Real.sqrt (H : ℝ) := by
  let f : ℕ → ℝ := fun H =>
    ((c / r ^ 3) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q ((r * c) / Real.sqrt (H : ℝ)))
  let g : ℕ → ℝ := fun H =>
    ((c / r ^ 2) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q ((r ^ 2 * c) / Real.sqrt (H : ℝ)))
  let h : ℕ → ℝ := fun H =>
    ((c / r ^ 3 - r * c + c) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q (c / Real.sqrt (H : ℝ)))
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hrc : 0 < r * c := mul_pos hrpos hc
  have hr2c : 0 < r ^ 2 * c := mul_pos (pow_pos hrpos 2) hc
  have hf : Tendsto (fun H => f H / Real.sqrt (H : ℝ))
      atTop (𝓝 (c / r ^ 3 + c / r)) := by
    have hi : c ^ 2 / (r * c) = c / r := by field_simp [hrpos.ne', hc.ne']
    simpa only [f, hi] using energy_laplace_log_tendsto q (c / r ^ 3) (r * c)
      (c ^ 2) hrc hZ
  have hg : Tendsto (fun H => g H / Real.sqrt (H : ℝ))
      atTop (𝓝 (2 * c / r ^ 2)) := by
    have hi : c / r ^ 2 + c ^ 2 / (r ^ 2 * c) = 2 * c / r ^ 2 := by
      field_simp [hrpos.ne', hc.ne']
      ring
    rw [← hi]
    exact energy_laplace_log_tendsto q (c / r ^ 2) (r ^ 2 * c) (c ^ 2) hr2c hZ
  have hh : Tendsto (fun H => h H / Real.sqrt (H : ℝ))
      atTop (𝓝 (c / r ^ 3 + 2 * c - r * c)) := by
    have hi : c / r ^ 3 - r * c + c + c ^ 2 / c =
        c / r ^ 3 + 2 * c - r * c := by
      field_simp [hrpos.ne', hc.ne']
      ring
    rw [← hi]
    exact energy_laplace_log_tendsto q (c / r ^ 3 - r * c + c) c (c ^ 2) hc hZ
  have hgap1 : 2 * c / r ^ 2 < c / r ^ 3 + c / r := by
    have hid : c / r ^ 3 + c / r - 2 * c / r ^ 2 = c * (r - 1) ^ 2 / r ^ 3 := by
      field_simp [hrpos.ne']
      ring
    have hpos : 0 < c * (r - 1) ^ 2 / r ^ 3 :=
      div_pos (mul_pos hc (pow_pos (sub_pos.mpr hr) 2)) (pow_pos hrpos 3)
    linarith
  have hgap2 : c / r ^ 3 + 2 * c - r * c < c / r ^ 3 + c / r := by
    have hid : c / r ^ 3 + c / r - (c / r ^ 3 + 2 * c - r * c) =
        c * (r - 1) ^ 2 / r := by
      field_simp [hrpos.ne']
      ring
    have hpos : 0 < c * (r - 1) ^ 2 / r :=
      div_pos (mul_pos hc (pow_pos (sub_pos.mpr hr) 2)) hrpos
    linarith
  have hD : ∀ᶠ H : ℕ in atTop,
      Real.exp (f H) - Real.exp (g H) - Real.exp (h H) ≤ cumulativeWeight q H := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH)
    let s := c / Real.sqrt (H : ℝ)
    let t := (r * c) / Real.sqrt (H : ℝ)
    let u := (r ^ 2 * c) / Real.sqrt (H : ℝ)
    let L := (H : ℝ) / r ^ 4
    have hspos : 0 < s := div_pos hc hroot
    have htpos : 0 < t := div_pos hrc hroot
    have hupos : 0 < u := div_pos hr2c hroot
    have hst : s ≤ t := div_le_div_of_nonneg_right (by nlinarith) hroot.le
    have htu : t ≤ u := div_le_div_of_nonneg_right (by nlinarith) hroot.le
    have hfEq : f H = t * L + Real.log (laplaceSeries q t) := by
      dsimp [f, t, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
    have hgEq : g H = u * L + Real.log (laplaceSeries q u) := by
      dsimp [g, u, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
    have hhEq : h H = t * L - (t - s) * (H : ℝ) + Real.log (laplaceSeries q s) := by
      dsimp [h, t, s, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
      ring
    rw [hfEq, hgEq, hhEq]
    exact exp_laplaceSeries_three_evaluations q H s t u L hq hq0 htpos.le hst htu
      (hsum s hspos) (hsum t htpos) (hsum u hupos)
  exact eventually_log_lower_of_three_evaluations
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hf hg hh hgap1 hgap2 hD ha

theorem log_cumulativeWeight_tendsto
    (q : ℕ → ℝ) (c : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (hc : 0 < c)
    (hsum : ∀ t : ℝ, 0 < t →
      Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 (c ^ 2))) :
    Tendsto (fun H : ℕ =>
      Real.log (cumulativeWeight q H) / Real.sqrt (H : ℝ)) atTop (𝓝 (2 * c)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      nhdsWithin_le_nhds
    have hlim : Tendsto (fun r : ℝ => c / r ^ 3 + c / r)
        (𝓝[>] (1 : ℝ)) (𝓝 (2 * c)) := by
      simpa only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply,
        one_pow, div_one, two_mul] using
        (tendsto_const_nhds.div (hid.pow 3) (by norm_num)).add
          (tendsto_const_nhds.div hid (by norm_num))
    have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
    obtain ⟨r, hr, har⟩ := (hrpos.and (hlim.eventually_const_lt ha)).exists
    exact eventually_log_cumulativeWeight_lower q c r hq hq0 hc hr hsum hZ har
  · intro b hb
    have hi : c + c ^ 2 / c = 2 * c := by field_simp [hc.ne'] <;> ring
    have hlim := energy_laplace_log_tendsto q c c (c ^ 2) hc hZ
    rw [hi] at hlim
    filter_upwards [hlim.eventually_lt_const hb, eventually_gt_atTop (0 : ℕ)]
      with H hlim hH
    have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH)
    have ht : 0 < c / Real.sqrt (H : ℝ) := div_pos hc hroot
    have hle := log_cumulativeWeight_le q H (c / Real.sqrt (H : ℝ)) hq hq0 ht.le
      (hsum _ ht)
    exact (div_le_div_of_nonneg_right hle hroot.le).trans_lt hlim

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Exterior
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.Fock.contractVector_contractVector_self _root_.Lemmata.FockCircuits.Fock.contractVector_one _root_.Lemmata.FockCircuits.Fock.contractVector_single _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.coordinateDual_single _root_.Lemmata.FockCircuits.Fock.createVector_apply _root_.Lemmata.FockCircuits.Fock.createVector_createVector_self _root_.Lemmata.FockCircuits.Fock.createVector_single _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalList_cons _root_.Lemmata.FockCircuits.Fock.normalList_nil _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_coeff _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_single _root_.Lemmata.FockCircuits.Fock.wickDerivative_cons _root_.Lemmata.FockCircuits.Fock.wickDerivative_nil _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

namespace Fock

variable (R : Type*) [CommRing R]

theorem generator_anticommute (i j : ℕ) :
    generator R i * generator R j + generator R j * generator R i = 0 :=
  ExteriorAlgebra.ι_add_mul_swap _ _

theorem contract_create (i j : ℕ) (x : Fock R) :
    contract R i (create R j x) =
      (if i = j then x else 0) - create R j (contract R i x) := by
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (Finsupp.lapply i) (ExteriorAlgebra.ι R (Finsupp.single j 1) * x) = _
  rw [CliffordAlgebra.contractLeft_ι_mul]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.lapply, create, generator, contract]
  · simp [Finsupp.lapply, hij, create, generator, contract]

theorem contract_create_add_create_contract (i j : ℕ) (x : Fock R) :
    contract R i (create R j x) + create R j (contract R i x) =
      if i = j then x else 0 := by
  rw [contract_create, sub_add_cancel]

@[simp] theorem contract_generator (i j : ℕ) :
    contract R i (generator R j) = if i = j then 1 else 0 := by
  simpa only [create_apply, mul_one, contract_one, mul_zero, sub_zero] using
    contract_create R i j (1 : Fock R)

end Fock

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_BasisAction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractVector_contractVector_self _root_.Lemmata.FockCircuits.Fock.contractVector_one _root_.Lemmata.FockCircuits.Fock.contractVector_single _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.coordinateDual_single _root_.Lemmata.FockCircuits.Fock.createVector_apply _root_.Lemmata.FockCircuits.Fock.createVector_createVector_self _root_.Lemmata.FockCircuits.Fock.createVector_single _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalList_cons _root_.Lemmata.FockCircuits.Fock.normalList_nil _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_coeff _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_single _root_.Lemmata.FockCircuits.Fock.wickDerivative_cons _root_.Lemmata.FockCircuits.Fock.wickDerivative_nil _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem exteriorBasis_eq_sorted_prod {M ι : Type*} [AddCommGroup M] [Module R M]
    [LinearOrder ι] (b : Module.Basis ι R M) (I : Finset ι) :
    b.ExteriorAlgebra I =
      (I.sort.map fun i => ExteriorAlgebra.ι R (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply]
  change ExteriorAlgebra.ιMulti R I.card (fun j => b (I.orderEmbOfFin rfl j)) = _
  rw [ExteriorAlgebra.ιMulti_apply,
    List.ofFn_comp' (I.orderEmbOfFin rfl) (fun i => ExteriorAlgebra.ι R (b i))]
  have hsort : List.ofFn (I.orderEmbOfFin rfl) = I.sort := by
    rw [List.ofFn_eq_map]
    exact Finset.listMap_orderEmbOfFin_finRange I rfl
  rw [hsort]

theorem basis_eq_sorted_prod (I : Finset ℕ) :
    basis R I = (I.sort.map (generator R)).prod := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra I =
    (I.sort.map fun i => ExteriorAlgebra.ι R (Finsupp.single i 1)).prod
  simpa only [Finsupp.coe_basisSingleOne] using
    exteriorBasis_eq_sorted_prod R
      (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)) I

theorem basis_mul_of_not_disjoint {I J : Finset ℕ} (h : ¬Disjoint I J) :
    basis R I * basis R J = 0 := by
  exact ExteriorAlgebra.basis_mul_of_not_disjoint
    (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) h

theorem basis_mul_of_disjoint {I J : Finset ℕ} (h : Disjoint I J) :
    ∃ ε : ℤˣ, basis R I * basis R J = ε • basis R (I ∪ J) := by
  have hd : Disjoint
      (Set.powersetCard.ofCard (s := I) rfl).val
      (Set.powersetCard.ofCard (s := J) rfl).val := h
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simpa only [basis, Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union,
    Set.powersetCard.val_ofCard] using
    ExteriorAlgebra.basis_mul_of_disjoint
      (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
      (Set.powersetCard.ofCard (s := I) rfl)
      (Set.powersetCard.ofCard (s := J) rfl) hd

theorem create_basis_of_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) :
    create R i (basis R I) = 0 := by
  rw [create_apply, ← basis_singleton]
  exact basis_mul_of_not_disjoint R (by simpa using hi)

theorem create_basis_of_not_mem {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    ∃ ε : ℤˣ, create R i (basis R I) = ε • basis R (insert i I) := by
  obtain ⟨ε, hε⟩ := basis_mul_of_disjoint R
    (I := {i}) (J := I) (by simpa using hi)
  exact ⟨ε, by simpa only [basis_singleton, create_apply, Finset.singleton_union] using hε⟩

theorem contract_basis_of_not_mem {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    contract R i (basis R I) = 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
    have hij : i ≠ j := by
      intro h
      apply hi
      simp [h]
    obtain ⟨ε, hε⟩ := create_basis_of_not_mem R hj
    have hb : basis R (insert j I) = ε⁻¹ • create R j (basis R I) := by
      rw [hε]
      exact (inv_smul_smul ε (basis R (insert j I))).symm
    rw [hb, Units.smul_def, map_zsmul, contract_create, ite_eq_right hij, ih hiI]
    simp

theorem contract_basis_of_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) :
    ∃ ε : ℤˣ, contract R i (basis R I) = ε • basis R (I.erase i) := by
  obtain ⟨ε, hε⟩ := create_basis_of_not_mem R (Finset.notMem_erase i I)
  have hb : basis R I = ε⁻¹ • create R i (basis R (I.erase i)) := by
    rw [hε, Finset.insert_erase hi]
    exact (inv_smul_smul ε (basis R I)).symm
  refine ⟨ε⁻¹, ?_⟩
  rw [hb, Units.smul_def, map_zsmul, contract_create]
  simp [contract_basis_of_not_mem R (Finset.notMem_erase i I), Units.smul_def]

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Modes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem createVector_anticommute (v w : OneParticle R) (x : Fock R) :
    createVector R v (createVector R w x) +
      createVector R w (createVector R v x) = 0 := by
  simp only [createVector_apply, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul]

theorem contractVector_anticommute (v w : OneParticle R) (x : Fock R) :
    contractVector R v (contractVector R w x) +
      contractVector R w (contractVector R v x) = 0 := by
  have h := CliffordAlgebra.contractLeft_comm
    (Q := (0 : QuadraticForm R (OneParticle R)))
    (coordinateDual R v) (coordinateDual R w) x
  exact eq_neg_iff_add_eq_zero.mp h

theorem contractVector_createVector (v w : OneParticle R) (x : Fock R) :
    contractVector R v (createVector R w x) =
      coordinateDual R v w • x -
        createVector R w (contractVector R v x) := by
  exact CliffordAlgebra.contractLeft_ι_mul
    (coordinateDual R v) w x

theorem negative_mul_positive (m n k : ℕ) :
    negativeCoefficient m k * positiveCoefficient n k =
      contractionCoefficient m n * ((k + m).choose (m + n) : ℤ) := by
  have hc : (k + m).choose m * k.choose n =
      (m + n).choose m * (k + m).choose (m + n) := by
    simpa only [Nat.add_sub_cancel_right, Nat.add_sub_cancel_left, Nat.mul_comm] using
      (Nat.choose_mul (n := k + m) (k := m + n) (s := m) (Nat.le_add_right m n)).symm
  unfold negativeCoefficient positiveCoefficient contractionCoefficient
  simp only [mul_assoc]
  congr 1
  exact_mod_cast hc

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Wick
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

open scoped BigOperators

variable (R : Type*) [CommRing R]

theorem contractVector_normalList (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    contractVector R v (normalList R L x) = wickDerivative R v L x +
      (-1 : R) ^ L.length • normalList R L (contractVector R v x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    have hdd : contractVector R v (contractVector R a.2 x) =
        -contractVector R a.2 (contractVector R v x) :=
      eq_neg_iff_add_eq_zero.mpr (contractVector_anticommute R v a.2 x)
    simp only [normalList_cons, wickDerivative_cons, List.length_cons]
    rw [map_add, map_smul, contractVector_createVector, ih, ih, hdd]
    simp only [map_add, map_smul, map_neg, smul_add,
      smul_neg, smul_smul, pow_succ, mul_neg, mul_one, neg_mul, neg_smul,
      hs, one_smul]
    module

theorem wickDerivative_eq_sum (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    wickDerivative R v L x =
      ∑ j : Fin L.length, ((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
        normalList R (L.eraseIdx j) x := by
  classical
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    rw [wickDerivative_cons, ih, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.eraseIdx_cons_succ]
    calc
      _ = coordinateDual R v a.1 • normalList R L x +
          ∑ j : Fin L.length,
            (-createVector R a.1
              (((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
                normalList R (L.eraseIdx j) x) +
            (-1 : R) ^ L.length •
              (((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
                normalList R (L.eraseIdx j) (contractVector R a.2 x))) := by
        simp only [map_sum, Finset.smul_sum, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        abel
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hlen := List.length_eraseIdx_add_one j.isLt
        have hs : (-1 : R) ^ L.length =
            -(-1 : R) ^ (L.eraseIdx j).length := by
          calc
            _ = (-1 : R) ^ ((L.eraseIdx j).length + 1) :=
              congrArg (fun n : ℕ => (-1 : R) ^ n) hlen.symm
            _ = _ := by rw [pow_succ]; simp
        rw [hs, normalList_cons]
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
          map_smul, smul_add, smul_smul, pow_succ]
        module

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Kernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.TwoColour

variable (R : Type*) [CommRing R]

private theorem generator_swap (i j : ℕ) :
    Fock.generator R i * Fock.generator R j =
      -(Fock.generator R j * Fock.generator R i) :=
  eq_neg_iff_add_eq_zero.mpr (Fock.generator_anticommute R i j)

theorem factor_commutes_generator (i j : ℕ) :
    factor R i * Fock.generator R j = Fock.generator R j * factor R i := by
  have h : (left R i * right R i) * Fock.generator R j =
      Fock.generator R j * (left R i * right R i) := by
    calc
      _ = left R i * (right R i * Fock.generator R j) := mul_assoc _ _ _
      _ = left R i * -(Fock.generator R j * right R i) := by
        rw [right, generator_swap]
      _ = -((left R i * Fock.generator R j) * right R i) := by
        simp only [mul_neg, mul_assoc]
      _ = Fock.generator R j * (left R i * right R i) := by
        rw [left, generator_swap]
        simp only [neg_mul, neg_neg, mul_assoc]
  simp only [factor, add_mul, mul_add, one_mul, mul_one, h]

theorem factor_commutes_right (i j : ℕ) :
    factor R i * right R j = right R j * factor R i :=
  factor_commutes_generator R i (2 * j + 1)

@[simp] theorem right_mul_factor (i : ℕ) : right R i * factor R i = right R i := by
  have h : right R i * (left R i * right R i) = 0 := by
    rw [← mul_assoc, right, left, generator_swap]
    simp only [neg_mul, mul_assoc, Fock.generator_sq, mul_zero, neg_zero]
  simp only [factor, mul_add, mul_one, h, add_zero]

theorem contract_left_right (i j : ℕ) (x : Fock R) :
    Fock.contract R (2 * i) (right R j * x) =
      -(right R j * Fock.contract R (2 * i) x) := by
  have h : 2 * i ≠ 2 * j + 1 := by omega
  simpa only [Fock.create_apply, right, h, ite_false, if_false, zero_sub] using
    Fock.contract_create R (2 * i) (2 * j + 1) x

theorem contract_factor (i j : ℕ) (x : Fock R) :
    Fock.contract R (2 * i) (factor R j * x) =
      (if i = j then right R j * x else 0) +
        factor R j * Fock.contract R (2 * i) x := by
  have heq : 2 * i = 2 * j ↔ i = j := by omega
  have h := Fock.contract_create R (2 * i) (2 * j)
    (right R j * x)
  simp only [Fock.create_apply, heq, contract_left_right, mul_neg] at h
  simp only [factor, add_mul, one_mul, map_add, mul_assoc, left]
  rw [h]
  by_cases hij : i = j <;> simp only [hij, ite_true, if_true, ite_false, if_false] <;> noncomm_ring

theorem contract_kernel_of_le (N i : ℕ) (hNi : N ≤ i) :
    Fock.contract R (2 * i) (kernel R N) = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [kernel_succ, contract_factor]
    have hne : i ≠ N := by omega
    simp only [hne, ite_false, if_false, ih (by omega), mul_zero, add_zero]

theorem contract_kernel (N i : ℕ) (hiN : i < N) :
    Fock.contract R (2 * i) (kernel R N) = right R i * kernel R N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [kernel_succ, contract_factor]
    by_cases hi : i = N
    · subst i
      rw [ite_eq_left rfl, contract_kernel_of_le R N N le_rfl]
      simp only [mul_zero, add_zero, ← mul_assoc, right_mul_factor]
    · have hiN' : i < N := by omega
      rw [ite_eq_right hi, zero_add, ih hiN', ← mul_assoc,
        factor_commutes_right, mul_assoc]

theorem rightVector_even (N : ℕ) (a : Fin N → R) (i : ℕ) :
    rightVector R N a (2 * i) = 0 := by
  simp only [rightVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have h : 2 * (j : ℕ) + 1 ≠ 2 * i := by omega
  simp only [Finsupp.single_apply, h, ite_false, if_false, mul_zero]

theorem coordinateDual_left_right (N : ℕ) (a b : Fin N → R) :
    Fock.coordinateDual R (leftVector R N a) (rightVector R N b) = 0 := by
  simp only [leftVector, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Fock.coordinateDual_single, one_mul,
    rightVector_even, smul_zero, Finset.sum_const_zero]

theorem createVector_left (N : ℕ) (a : Fin N → R) :
    ExteriorAlgebra.ι R (leftVector R N a) = ∑ i, a i • left R i := by
  simp only [leftVector, map_sum, map_smul, left, Fock.generator]

theorem createVector_right (N : ℕ) (a : Fin N → R) :
    ExteriorAlgebra.ι R (rightVector R N a) = ∑ i, a i • right R i := by
  simp only [rightVector, map_sum, map_smul, right, Fock.generator]

theorem contractVector_left (N : ℕ) (a : Fin N → R) (x : Fock R) :
    Fock.contractVector R (leftVector R N a) x =
      ∑ i, a i • Fock.contract R (2 * (i : ℕ)) x := by
  let d : OneParticle R →ₗ[R] Fock R →ₗ[R] Fock R :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
      (Fock.coordinateDual R)
  change d (∑ i, a i • Finsupp.single (2 * (i : ℕ)) 1) x = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • Fock.contractVector R (Finsupp.single (2 * (i : ℕ)) 1) x = _
  rw [Fock.contractVector_single]

theorem contractVector_kernel (N : ℕ) (a : Fin N → R) :
    Fock.contractVector R (leftVector R N a) (kernel R N) =
      ExteriorAlgebra.ι R (rightVector R N a) * kernel R N := by
  rw [contractVector_left, createVector_right, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [contract_kernel R N i i.isLt, smul_mul_assoc]

theorem normalList_create_of_orthogonal
    (L : List (OneParticle R × OneParticle R)) (y : OneParticle R) (x : Fock R)
    (h : ∀ a ∈ L, Fock.coordinateDual R a.2 y = 0) :
    Fock.normalList R L (Fock.createVector R y x) =
      (-1 : R) ^ L.length • Fock.createVector R y (Fock.normalList R L x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have ha : Fock.coordinateDual R a.2 y = 0 := h a (by simp)
    have hL : ∀ b ∈ L, Fock.coordinateDual R b.2 y = 0 :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have hcc (z : Fock R) :
        Fock.createVector R a.1 (Fock.createVector R y z) =
          -Fock.createVector R y (Fock.createVector R a.1 z) :=
      eq_neg_iff_add_eq_zero.mpr (Fock.createVector_anticommute R a.1 y z)
    have hdc : Fock.contractVector R a.2 (Fock.createVector R y x) =
        -Fock.createVector R y (Fock.contractVector R a.2 x) := by
      rw [Fock.contractVector_createVector, ha, zero_smul, zero_sub]
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    simp only [Fock.normalList_cons, List.length_cons]
    rw [ih _ hL, hdc, map_neg, ih _ hL]
    simp only [map_smul, hcc, pow_succ, mul_neg, mul_one, neg_smul,
      smul_neg, smul_add, smul_smul, hs, one_smul, map_add]
    match_scalars <;>
      rcases neg_one_pow_eq_or R L.length with hsign | hsign <;>
      simp [hsign] <;> ring

theorem normalList_kernel (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    Fock.normalList R (colouredList R N L) (kernel R N) =
      colouredProduct R N L * kernel R N := by
  induction L with
  | nil => simp [colouredList, colouredProduct]
  | cons a L ih =>
    have horth : ∀ b ∈ colouredList R N L,
        Fock.coordinateDual R b.2 (rightVector R N a.2) = 0 := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact coordinateDual_left_right R N c.2 a.2
    have hmove := normalList_create_of_orthogonal R (colouredList R N L)
      (rightVector R N a.2) (kernel R N) horth
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    simp only [colouredList, List.map_cons, Fock.normalList_cons, List.length_map]
    rw [contractVector_kernel]
    change ExteriorAlgebra.ι R (leftVector R N a.1) *
        Fock.normalList R (colouredList R N L) (kernel R N) +
      (-1 : R) ^ L.length • Fock.normalList R (colouredList R N L)
        (Fock.createVector R (rightVector R N a.2) (kernel R N)) = _
    rw [hmove]
    simp only [colouredList, List.length_map] at hs ⊢
    rw [smul_smul, hs, one_smul]
    simp only [Fock.createVector_apply]
    simp only [colouredList] at ih
    rw [← add_mul, ih]
    simp only [colouredProduct, List.map_cons, List.prod_cons, mul_assoc]

end Lemmata.FockCircuits.TwoColour
end
end

section
-- module Solutions.OAIQ684.FockCircuits_FiniteIdentity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.matrix_smul _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

theorem dualSign_mul_self (I : Finset ℕ) : dualSign I * dualSign I = 1 := by
  simp only [dualSign, ← mul_pow]
  simp

theorem contraction_reversal_sign (m n : ℕ) :
    Fock.contractionCoefficient n m * (-1 : ℤ) ^ (m + n + 1) =
      -Fock.contractionCoefficient m n := by
  have hc : (n + m).choose n = (m + n).choose m := by
    rw [Nat.choose_symm_add (a := n) (b := m), Nat.add_comm n m]
  have hs : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  unfold Fock.contractionCoefficient
  rw [hc]
  simp only [pow_add, pow_one]
  calc
    _ = -(((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) *
          ((-1 : ℤ) ^ m * ((m + n).choose m : ℤ))) := by ring
    _ = _ := by rw [hs]; ring

variable (R : Type*) [CommRing R]

theorem substitution_basis (L : ℕ) (I : Index L) :
    ExteriorAlgebra.map (substitution R L) (Fock.basis R I.val) =
      TwoColour.colouredProduct R L (sourceWord R L I) := by
  rw [Fock.basis_eq_sorted_prod, map_list_prod]
  unfold sourceWord TwoColour.colouredProduct
  rw [List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  simp [Fock.generator, substitution_single]

theorem kernel_single (L : ℕ) (I : Index L) (c : R) :
    kernel R L (Pi.single I c) = c •
      Fock.normalList R (TwoColour.colouredList R L (sourceWord R L I))
        (TwoColour.kernel R L) := by
  rw [kernel, realize_single, map_smul, smul_mul_assoc, substitution_basis]
  rw [TwoColour.normalList_kernel]

theorem inversePrefix_eq_trunc (d M : ℕ) :
    inversePrefix R d M =
      PowerSeries.trunc M (PowerSeries.mk fun j => ((d + j).choose d : R)) := by
  ext n
  simp [inversePrefix_coeff, PowerSeries.coeff_trunc]

theorem inversePrefix_mul_coeff (d M n : ℕ) (hn : n < M) :
    (inversePrefix R d M * (1 - Polynomial.X) ^ (d + 1)).coeff n =
      if n = 0 then 1 else 0 := by
  let f : PowerSeries R := PowerSeries.mk fun j => ((d + j).choose d : R)
  have h := congrArg (fun p : Polynomial R => p.coeff n)
    (PowerSeries.trunc_trunc_mul (n := M) f ((1 - PowerSeries.X) ^ (d + 1)))
  simp only [PowerSeries.coeff_trunc, hn, ite_true, if_true] at h
  have hf : f * (1 - PowerSeries.X) ^ (d + 1) = 1 :=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R d
  rw [hf] at h
  rw [← Polynomial.coeff_coe]
  simpa only [f, inversePrefix_eq_trunc, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, PowerSeries.coeff_one] using h

theorem inversePrefix_boundary_dvd (d M : ℕ) :
    Polynomial.X ^ M ∣ inversePrefix R d M * (1 - Polynomial.X) ^ (d + 1) - 1 := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  rw [Polynomial.coeff_sub, inversePrefix_mul_coeff R d M n hn, Polynomial.coeff_one]
  simp

theorem constantTerm_eq_zero_of_upperBound {p : LaurentPolynomial R} {a : ℤ}
    (hp : UpperBound R p a) (ha : a < 0) : p.coeff 0 = 0 := by
  by_contra h
  have := hp 0 (Finsupp.mem_support_iff.mpr h)
  omega

theorem constantTerm_eq_zero_of_lowerBound {p : LaurentPolynomial R} {a : ℤ}
    (hp : LowerBound R p a) (ha : 0 < a) : p.coeff 0 = 0 := by
  by_contra h
  have := hp 0 (Finsupp.mem_support_iff.mpr h)
  omega

theorem upperBound_mul {p q : LaurentPolynomial R} {a b : ℤ}
    (hp : UpperBound R p a) (hq : UpperBound R q b) :
    UpperBound R (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem lowerBound_mul {p q : LaurentPolynomial R} {a b : ℤ}
    (hp : LowerBound R p a) (hq : LowerBound R q b) :
    LowerBound R (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem upperBound_monomial (c : R) (n a : ℤ) (hn : n ≤ a) :
    UpperBound R (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have hi' : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  omega

theorem lowerBound_monomial (c : R) (n a : ℤ) (hn : a ≤ n) :
    LowerBound R (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have hi' : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  omega

theorem upperBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ i ∈ s, UpperBound R (f i) a) : UpperBound R (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    have := hf i hi n (Finsupp.mem_support_iff.mpr hni)
    omega
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem lowerBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ i ∈ s, LowerBound R (f i) a) : LowerBound R (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    have := hf i hi n (Finsupp.mem_support_iff.mpr hni)
    omega
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem forwardContraction_upperBound (L m n : ℕ) :
    UpperBound R (forwardTail R 0 L m n) (-2 * ((m : ℤ) + n + 1)) := by
  apply upperBound_sum
  intro k hk
  by_cases hnk : n ≤ k
  · apply upperBound_monomial
    omega
  · have hkn : k < n := by omega
    have hz : forwardMonomial R m n k = 0 := by
      simp [forwardMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hkn]
    rw [hz]
    exact upperBound_zero R _

theorem reverseContraction_lowerBound (L m n : ℕ) :
    LowerBound R (reverseTail R 0 L m n) 0 := by
  apply lowerBound_sum
  intro k hk
  by_cases hmk : m ≤ k
  · apply lowerBound_monomial
    omega
  · have hkm : k < m := by omega
    have hz : reverseMonomial R m n k = 0 := by
      simp [reverseMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hkm]
    rw [hz]
    exact lowerBound_zero R _

theorem sum_range_shift (f : ℕ → LaurentPolynomial R) (n L : ℕ) (hnL : n ≤ L)
    (hf : ∀ k < n, f k = 0) :
    (∑ k ∈ Finset.range L, f k) = ∑ j ∈ Finset.range (L - n), f (n + j) := by
  have hz : ∑ k ∈ Finset.range n, f k = 0 :=
    Finset.sum_eq_zero fun k hk => hf k (Finset.mem_range.mp hk)
  have hL : n + (L - n) = L := Nat.add_sub_of_le hnL
  calc
    _ = ∑ k ∈ Finset.range (n + (L - n)), f k := by rw [hL]
    _ = (∑ k ∈ Finset.range n, f k) +
        ∑ j ∈ Finset.range (L - n), f (n + j) := by rw [Finset.sum_range_add]
    _ = _ := by rw [hz, zero_add]

theorem forwardContraction_prefix (L m n : ℕ) (hnL : n ≤ L) :
    forwardTail R 0 L m n =
      LaurentPolynomial.C (Fock.contractionCoefficient m n : R) *
        LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) *
          (inversePrefix R (m + n) (L - n)).eval₂
            LaurentPolynomial.C (LaurentPolynomial.T (-2)) := by
  classical
  simp only [forwardTail, Nat.Ico_zero_eq_range]
  rw [sum_range_shift R _ n L hnL (by
    intro k hk
    simp [forwardMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hk])]
  simp only [inversePrefix, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hN : n + j + m = (m + n) + j := by omega
  have he : -2 * (((n + j : ℕ) : ℤ) + m + 1) =
      -2 * ((m : ℤ) + n + 1) + (j : ℤ) * (-2) := by push_cast <;> ring
  simp only [forwardMonomial, Fock.negative_mul_positive, hN, Int.cast_mul,
    Int.cast_natCast, map_mul]
  rw [he, LaurentPolynomial.T_add]
  ring

theorem reverseContraction_prefix (L m n : ℕ) (hmL : m ≤ L) :
    reverseTail R 0 L m n =
      LaurentPolynomial.C (Fock.contractionCoefficient n m : R) *
        (inversePrefix R (m + n) (L - m)).eval₂
          LaurentPolynomial.C (LaurentPolynomial.T 2) := by
  classical
  simp only [reverseTail, Nat.Ico_zero_eq_range]
  rw [sum_range_shift R _ m L hmL (by
    intro k hk
    simp [reverseMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hk])]
  simp only [inversePrefix, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hN : m + j + n = (m + n) + j := by omega
  have hD : n + m = m + n := by omega
  have he : 2 * (((m + j : ℕ) : ℤ) - m) = (j : ℤ) * 2 := by push_cast <;> ring
  simp only [reverseMonomial, Fock.negative_mul_positive, hN, hD, Int.cast_mul,
    Int.cast_natCast, map_mul]
  rw [he]
  ring

theorem polynomial_eval_upperBound (p : Polynomial R) (a : ℤ) (ha : a ≤ 0) :
    UpperBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply upperBound_sum
  intro k hk
  rw [LaurentPolynomial.T_pow]
  apply upperBound_monomial
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) ha

theorem polynomial_eval_lowerBound (p : Polynomial R) (a : ℤ) (ha : 0 ≤ a) :
    LowerBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply lowerBound_sum
  intro k hk
  rw [LaurentPolynomial.T_pow]
  apply lowerBound_monomial
  exact mul_nonneg (Int.natCast_nonneg k) ha

theorem polynomial_eval_upperBound_of_dvd (p : Polynomial R) (M : ℕ)
    (hp : Polynomial.X ^ M ∣ p) (a : ℤ) (ha : a ≤ 0) :
    UpperBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) ((M : ℤ) * a) := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have hT : UpperBound R (LaurentPolynomial.T ((M : ℤ) * a)) ((M : ℤ) * a) := by
    simpa using upperBound_monomial R 1 ((M : ℤ) * a) ((M : ℤ) * a) le_rfl
  simpa only [add_zero] using upperBound_mul R hT (polynomial_eval_upperBound R q a ha)

theorem polynomial_eval_lowerBound_of_dvd (p : Polynomial R) (M : ℕ)
    (hp : Polynomial.X ^ M ∣ p) (a : ℤ) (ha : 0 ≤ a) :
    LowerBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) ((M : ℤ) * a) := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have hT : LowerBound R (LaurentPolynomial.T ((M : ℤ) * a)) ((M : ℤ) * a) := by
    simpa using lowerBound_monomial R 1 ((M : ℤ) * a) ((M : ℤ) * a) le_rfl
  simpa only [add_zero] using lowerBound_mul R hT (polynomial_eval_lowerBound R q a ha)

theorem inversePrefix_cleared_upperBound (d M : ℕ) :
    UpperBound R
      ((inversePrefix R d M).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-2)) *
        (1 - LaurentPolynomial.T (-2)) ^ (d + 1) - 1) (-2 * (M : ℤ)) := by
  simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_comm] using
    polynomial_eval_upperBound_of_dvd R _ M (inversePrefix_boundary_dvd R d M) (-2) (by omega)

theorem inversePrefix_cleared_lowerBound (d M : ℕ) :
    LowerBound R
      ((inversePrefix R d M).eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2) *
        (1 - LaurentPolynomial.T 2) ^ (d + 1) - 1) (2 * (M : ℤ)) := by
  simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_comm] using
    polynomial_eval_lowerBound_of_dvd R _ M (inversePrefix_boundary_dvd R d M) 2 (by omega)

theorem forwardContraction_cleared (L m n : ℕ) (hnL : n ≤ L) :
    UpperBound R
      ((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * forwardTail R 0 L m n -
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R))
      (-2 * ((L - n : ℕ) : ℤ)) := by
  rw [forwardContraction_prefix R L m n hnL]
  let γ : LaurentPolynomial R := LaurentPolynomial.C (Fock.contractionCoefficient m n : R)
  let P := (inversePrefix R (m + n) (L - n)).eval₂
    LaurentPolynomial.C (LaurentPolynomial.T (-2))
  have hs : (LaurentPolynomial.T 2 - 1) *
      (LaurentPolynomial.T (-2) : LaurentPolynomial R) =
        1 - LaurentPolynomial.T (-2) := by
    rw [sub_mul, ← LaurentPolynomial.T_add]
    norm_num
  have hT : (LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) : LaurentPolynomial R) =
      LaurentPolynomial.T (-2) ^ (m + n + 1) := by
    rw [LaurentPolynomial.T_pow]
    congr 1
    push_cast
    ring
  have hp : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
      (LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) : LaurentPolynomial R) =
        (1 - LaurentPolynomial.T (-2)) ^ (m + n + 1) := by
    rw [hT, ← mul_pow, hs]
  have he : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
        (γ * LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) * P) - γ =
      γ * (P * (1 - LaurentPolynomial.T (-2)) ^ (m + n + 1) - 1) := by
    calc
      _ = γ * (((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
          LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1))) * P - 1) := by ring
      _ = _ := by rw [hp]; ring
  rw [he]
  have hγ : UpperBound R γ 0 := by
    simpa [γ] using upperBound_monomial R (Fock.contractionCoefficient m n : R) 0 0 le_rfl
  simpa only [zero_add] using
    upperBound_mul R hγ (inversePrefix_cleared_upperBound R (m + n) (L - n))

theorem reverseContraction_cleared (L m n : ℕ) (hmL : m ≤ L) :
    LowerBound R
      ((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * reverseTail R 0 L m n +
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R))
      (2 * ((L - m : ℕ) : ℤ)) := by
  rw [reverseContraction_prefix R L m n hmL]
  let γ : LaurentPolynomial R := LaurentPolynomial.C (Fock.contractionCoefficient n m : R)
  let P := (inversePrefix R (m + n) (L - m)).eval₂
    LaurentPolynomial.C (LaurentPolynomial.T 2)
  have hsign : γ * (-1 : LaurentPolynomial R) ^ (m + n + 1) =
      -LaurentPolynomial.C (Fock.contractionCoefficient m n : R) := by
    simpa only [γ, map_intCast, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one] using
      congrArg (Int.castRingHom (LaurentPolynomial R)) (contraction_reversal_sign m n)
  have hγ : LowerBound R (γ * (-1 : LaurentPolynomial R) ^ (m + n + 1)) 0 := by
    rw [hsign]
    simpa using lowerBound_monomial R (-(Fock.contractionCoefficient m n : R)) 0 0 le_rfl
  have hs : (LaurentPolynomial.T 2 - 1 : LaurentPolynomial R) =
      (-1) * (1 - LaurentPolynomial.T 2) := by ring
  have hΓ : (LaurentPolynomial.C (Fock.contractionCoefficient m n : R) : LaurentPolynomial R) =
      -(γ * (-1) ^ (m + n + 1)) := by rw [hsign]; simp
  have he : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * (γ * P) +
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R) =
      (γ * (-1) ^ (m + n + 1)) * (P * (1 - LaurentPolynomial.T 2) ^ (m + n + 1) - 1) := by
    rw [hΓ, hs, mul_pow]
    ring
  rw [he]
  simpa only [zero_add] using
    lowerBound_mul R hγ (inversePrefix_cleared_lowerBound R (m + n) (L - m))

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelCoevaluation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

theorem sortedLT_append_mpr_q {D : Type*} [LinearOrder D] {l₁ l₂ : List D}
    (h : l₁.SortedLT ∧ l₂.SortedLT ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, a < b) : (l₁ ++ l₂).SortedLT :=
  List.sortedLT_iff_pairwise.mpr (List.pairwise_append.mpr
    ⟨List.sortedLT_iff_pairwise.mp h.1, List.sortedLT_iff_pairwise.mp h.2.1, h.2.2⟩)

variable (R : Type*) [CommRing R]

theorem exteriorBasis_mul_ordered {M D : Type*} [AddCommGroup M] [Module R M]
    [LinearOrder D] (b : Module.Basis D R M) (I J : Finset D)
    (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j) :
    b.ExteriorAlgebra I * b.ExteriorAlgebra J = b.ExteriorAlgebra (I ∪ J) := by
  have hsort : (I ∪ J).sort = I.sort ++ J.sort := by
    apply (Finset.sortedLT_sort _).eq_of_mem_iff
    · exact sortedLT_append_mpr_q ⟨I.sortedLT_sort, J.sortedLT_sort,
        by simpa only [Finset.mem_sort] using hIJ⟩
    · intro d
      simp
  rw [Fock.exteriorBasis_eq_sorted_prod R b,
    Fock.exteriorBasis_eq_sorted_prod R b,
    Fock.exteriorBasis_eq_sorted_prod R b, hsort, List.map_append, List.prod_append]

@[simp] theorem colourBasis_empty : colourBasis R ∅ = 1 := by
  exact (Fock.exteriorBasis_eq_sorted_prod R _ ∅).trans (by simp)

theorem colourBasis_split (I J : Finset ℕ) :
    colourBasis R (colourIndex I ∅) * colourBasis R (colourIndex ∅ J) =
      colourBasis R (colourIndex I J) := by
  unfold colourBasis
  have hIJ : ∀ i ∈ colourIndex I ∅, ∀ j ∈ colourIndex ∅ J, i < j := by
    intro i hi j hj
    simp only [colourIndex, Finset.image_empty, Finset.union_empty,
      Finset.empty_union] at hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact Sum.Lex.sep a b
  simpa only [colourIndex, Finset.image_empty, Finset.union_empty,
    Finset.empty_union] using exteriorBasis_mul_ordered R
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
        (Equiv.natSumNatEquivNat.symm.trans toLex))
      (colourIndex I ∅) (colourIndex ∅ J) hIJ

theorem sort_image_strictMono {D E : Type*} [LinearOrder D] [LinearOrder E]
    (f : D → E) (hf : StrictMono f) (I : Finset D) :
    (I.image f).sort = I.sort.map f := by
  apply (I.image f).sortedLT_sort.eq_of_mem_iff
    (hf.sortedLT_listMap.mpr I.sortedLT_sort)
  intro d
  simp

theorem colourBasis_left_word (I : Finset ℕ) :
    colourBasis R (colourIndex I ∅) = (I.sort.map (TwoColour.left R)).prod := by
  unfold colourBasis
  rw [Fock.exteriorBasis_eq_sorted_prod]
  simp only [colourIndex, Finset.image_empty, Finset.union_empty]
  rw [sort_image_strictMono (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ))
    (fun _ _ h => Sum.Lex.inl h) I]
  simp [List.map_map, Function.comp_def, Module.Basis.reindex_apply,
    Finsupp.coe_basisSingleOne, Equiv.natSumNatEquivNat_apply,
    TwoColour.left, Fock.generator]
  rfl

theorem colourBasis_right_word (I : Finset ℕ) :
    colourBasis R (colourIndex ∅ I) = (I.sort.map (TwoColour.right R)).prod := by
  unfold colourBasis
  rw [Fock.exteriorBasis_eq_sorted_prod]
  simp only [colourIndex, Finset.image_empty, Finset.empty_union]
  rw [sort_image_strictMono (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ))
    (fun _ _ h => Sum.Lex.inr h) I]
  simp [List.map_map, Function.comp_def, Module.Basis.reindex_apply,
    Finsupp.coe_basisSingleOne, Equiv.natSumNatEquivNat_apply,
    TwoColour.right, Fock.generator]
  rfl

theorem leftInclusion_basis (I : Finset ℕ) :
    leftInclusion R (Fock.basis R I) = colourBasis R (colourIndex I ∅) := by
  rw [Fock.basis_eq_sorted_prod, map_list_prod, colourBasis_left_word,
    List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact leftInclusion_generator R i

theorem colourIndex_eq_iff (I J K L : Finset ℕ) :
    colourIndex I J = colourIndex K L ↔ I = K ∧ J = L := by
  constructor
  · intro h
    constructor
    · apply Finset.ext
      intro i
      calc
        i ∈ I ↔ toLex (Sum.inl i : ℕ ⊕ ℕ) ∈ colourIndex I J := by simp [colourIndex]
        _ ↔ toLex (Sum.inl i : ℕ ⊕ ℕ) ∈ colourIndex K L := by rw [h]
        _ ↔ i ∈ K := by simp [colourIndex]
    · apply Finset.ext
      intro i
      calc
        i ∈ J ↔ toLex (Sum.inr i : ℕ ⊕ ℕ) ∈ colourIndex I J := by simp [colourIndex]
        _ ↔ toLex (Sum.inr i : ℕ ⊕ ℕ) ∈ colourIndex K L := by rw [h]
        _ ↔ i ∈ L := by simp [colourIndex]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem leftInclusion_right_coefficient (x : Fock R) (I J K : Finset ℕ) :
    (colourBasis R).repr
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) (colourIndex I K) =
      if J = K then (Fock.basis R).repr x I else 0 := by
  classical
  let F : Fock R →ₗ[R] R :=
    ((Finsupp.lapply (colourIndex I K)).comp (colourBasis R).repr.toLinearMap).comp
      ((LinearMap.mulRight R (colourBasis R (colourIndex ∅ J))).comp
        (leftInclusion R).toLinearMap)
  let G : Fock R →ₗ[R] R :=
    if J = K then (Finsupp.lapply I).comp (Fock.basis R).repr.toLinearMap else 0
  have h : F = G := by
    apply (Fock.basis R).ext
    intro A
    by_cases hJK : J = K <;>
      simp [F, G, hJK, leftInclusion_basis, colourBasis_split, colourIndex_eq_iff,
        Finsupp.single_apply]
  by_cases hJK : J = K <;> simpa [F, G, hJK] using LinearMap.congr_fun h x

theorem right_word_move (j : ℕ) (I : List ℕ) :
    TwoColour.right R j * (I.map (TwoColour.left R)).prod =
      (-1 : R) ^ I.length •
        ((I.map (TwoColour.left R)).prod * TwoColour.right R j) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hc : TwoColour.right R j * TwoColour.left R i =
        -(TwoColour.left R i * TwoColour.right R j) := by
      apply eq_neg_iff_add_eq_zero.mpr
      exact Fock.generator_anticommute R _ _
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, hc]
    simp only [neg_mul, mul_assoc, ih, mul_smul_comm, ← smul_neg,
      pow_succ, mul_neg, mul_one, neg_smul]

theorem paired_word_ordering (I : List ℕ) :
    (I.map fun i => TwoColour.left R i * TwoColour.right R i).prod =
      (-1 : R) ^ (I.length.choose 2) •
        ((I.map (TwoColour.left R)).prod * (I.map (TwoColour.right R)).prod) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih]
    calc
      _ = (-1 : R) ^ (I.length.choose 2) •
          (TwoColour.left R i *
            ((TwoColour.right R i * (I.map (TwoColour.left R)).prod) *
              (I.map (TwoColour.right R)).prod)) := by
        simp only [mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ (I.length.choose 2) •
          ((-1 : R) ^ I.length •
            ((TwoColour.left R i * (I.map (TwoColour.left R)).prod) *
              (TwoColour.right R i * (I.map (TwoColour.right R)).prod))) := by
        rw [right_word_move]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = _ := by
        rw [smul_smul, ← pow_add]
        congr 2
        simp [Nat.choose_succ_succ, Nat.add_comm]

theorem paired_word_basis (I : Finset ℕ) :
    (I.sort.map fun i => TwoColour.left R i * TwoColour.right R i).prod =
      (dualSign I : R) • colourBasis R (colourIndex I I) := by
  rw [paired_word_ordering, ← colourBasis_left_word, ← colourBasis_right_word,
    colourBasis_split]
  congr 1
  simp [dualSign, Nat.choose_two_right]

theorem pairedWord_insert_max {I : Finset ℕ} {j : ℕ}
    (hI : ∀ i ∈ I, i < j) :
    pairedWord R (insert j I) =
      pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
  have hsort : (insert j I).sort = I.sort ++ [j] := by
    apply (insert j I).sortedLT_sort.eq_of_mem_iff
    · exact sortedLT_append_mpr_q ⟨I.sortedLT_sort, by simp [List.sortedLT_iff_pairwise],
        by simpa using hI⟩
    · intro i
      simp [or_comm]
  simp only [pairedWord, hsort, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton]

theorem pair_commutes_pairedWord (j : ℕ) (I : Finset ℕ) :
    (TwoColour.left R j * TwoColour.right R j) * pairedWord R I =
      pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
  have h : Commute (TwoColour.factor R j) (pairedWord R I) := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (show Commute (TwoColour.factor R j) (TwoColour.left R i) from
      TwoColour.factor_commutes_generator R j (2 * i)).mul_right
        (show Commute (TwoColour.factor R j) (TwoColour.right R i) from
          TwoColour.factor_commutes_generator R j (2 * i + 1))
  have he : pairedWord R I +
      (TwoColour.left R j * TwoColour.right R j) * pairedWord R I =
      pairedWord R I + pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
    simpa only [TwoColour.factor, add_mul, one_mul, mul_add, mul_one] using h.eq
  exact add_left_cancel he

theorem kernel_pairedWord (L : ℕ) :
    TwoColour.kernel R L = ∑ I ∈ (Finset.range L).powerset, pairedWord R I := by
  induction L with
  | zero => simp [pairedWord]
  | succ L ih =>
    rw [TwoColour.kernel_succ, ih, Finset.mul_sum, Finset.range_add_one,
      Finset.sum_powerset_insert (by simp), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I hI
    have hIL : ∀ i ∈ I, i < L := fun i hi =>
      Finset.mem_range.mp (Finset.mem_powerset.mp hI hi)
    rw [pairedWord_insert_max R hIL]
    simp only [TwoColour.factor, add_mul, one_mul, pair_commutes_pairedWord]

theorem kernel_coevaluation (L : ℕ) :
    TwoColour.kernel R L = ∑ I ∈ (Finset.range L).powerset,
      (dualSign I : R) • colourBasis R (colourIndex I I) := by
  rw [kernel_pairedWord]
  apply Finset.sum_congr rfl
  intro I hI
  exact paired_word_basis R I

theorem kernel_diagonal_coefficient (L : ℕ) (I J : Finset ℕ) :
    (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) =
      if I = J ∧ I ⊆ Finset.range L then (dualSign I : R) else 0 := by
  rw [kernel_coevaluation]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self_apply, colourIndex_eq_iff]
  by_cases hIJ : I = J
  · subst J
    simp [Finset.mem_powerset]
  · have hz (K : Finset ℕ) : ¬(K = I ∧ K = J) := by
      rintro ⟨rfl, rfl⟩
      exact hIJ rfl
    simp [hIJ, hz]

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelOperators
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem leftParticle_even (v : OneParticle R) (i : ℕ) :
    leftParticle R v (2 * i) = v i := by
  have h : (Finsupp.lapply (2 * i)).comp (leftParticle R) = Finsupp.lapply i := by
    apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
    intro j
    by_cases hji : j = i
    · subst j
      simp [Finsupp.lapply_apply]
    · have hne : 2 * j ≠ 2 * i := by omega
      simp [Finsupp.lapply_apply, Finsupp.single_apply, hji, hne]
  exact LinearMap.congr_fun h v

theorem contract_right_word (i : ℕ) (J : List ℕ) :
    Fock.contract R (2 * i) (J.map (TwoColour.right R)).prod = 0 := by
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [List.map_cons, List.prod_cons, TwoColour.contract_left_right,
      ih, mul_zero, neg_zero]

theorem contract_leftInclusion_mul_right (i : ℕ) (x : Fock R) (J : Finset ℕ) :
    Fock.contract R (2 * i) (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.contract R i x) * colourBasis R (colourIndex ∅ J) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, ← Algebra.smul_def, map_smul, colourBasis_right_word,
      contract_right_word]
    simp [Fock.contract, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy =>
    simp only [map_add, add_mul, hx, hy]
  | ι_mul x v ih =>
    have hm (y z : Fock R) : leftInclusion R (y * z) =
        leftInclusion R y * leftInclusion R z := (leftInclusion R).map_mul y z
    have hι : leftInclusion R (ExteriorAlgebra.ι R v) =
        ExteriorAlgebra.ι R (leftParticle R v) :=
      ExteriorAlgebra.map_apply_ι _ _
    have hd (w : OneParticle R) (k : ℕ) (z : Fock R) :
        Fock.contract R k (ExteriorAlgebra.ι R w * z) =
          w k • z - ExteriorAlgebra.ι R w * Fock.contract R k z := by
      simpa only [Fock.contract, Finsupp.lapply_apply] using
        (CliffordAlgebra.contractLeft_ι_mul
          (Q := (0 : QuadraticForm R (OneParticle R))) (Finsupp.lapply k) w z)
    rw [hm, hι, mul_assoc, hd, leftParticle_even, ih, hd,
      map_sub, map_smul, hm, hι]
    simp only [smul_mul_assoc, sub_mul, mul_assoc]

theorem coordinateDual_finiteVector (L : ℕ) (a b : Fin L → R) :
    Fock.coordinateDual R (finiteVector R L a) (finiteVector R L b) =
      ∑ i, a i * b i := by
  change Fock.coordinateDual R (∑ i : Fin L, a i • Finsupp.single (i : ℕ) (1 : R))
    (finiteVector R L b) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fock.coordinateDual_single, one_mul, finiteVector_apply, smul_eq_mul]

theorem leftParticle_finiteVector (L : ℕ) (a : Fin L → R) :
    leftParticle R (finiteVector R L a) = TwoColour.leftVector R L a := by
  simp [finiteVector, TwoColour.leftVector, smul_smul]

theorem contractVector_finiteVector (L : ℕ) (a : Fin L → R) (x : Fock R) :
    Fock.contractVector R (finiteVector R L a) x =
      ∑ i, a i • Fock.contract R i x := by
  let d : OneParticle R →ₗ[R] Fock R →ₗ[R] Fock R :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
      (Fock.coordinateDual R)
  change d (∑ i : Fin L, a i • Finsupp.single (i : ℕ) (1 : R)) x = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • Fock.contractVector R (Finsupp.single (i : ℕ) (1 : R)) x = _
  rw [Fock.contractVector_single]

theorem createVector_leftInclusion_mul_right (L : ℕ) (a : Fin L → R)
    (x : Fock R) (J : Finset ℕ) :
    Fock.createVector R (TwoColour.leftVector R L a)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.createVector R (finiteVector R L a) x) *
        colourBasis R (colourIndex ∅ J) := by
  simp only [Fock.createVector_apply, map_mul, leftInclusion_ι,
    leftParticle_finiteVector, mul_assoc]

theorem contractVector_leftInclusion_mul_right (L : ℕ) (a : Fin L → R)
    (x : Fock R) (J : Finset ℕ) :
    Fock.contractVector R (TwoColour.leftVector R L a)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.contractVector R (finiteVector R L a) x) *
        colourBasis R (colourIndex ∅ J) := by
  rw [TwoColour.contractVector_left, contractVector_finiteVector]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
    contract_leftInclusion_mul_right]

theorem normalList_leftInclusion_mul_right (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) (x : Fock R) (J : Finset ℕ) :
    Fock.normalList R (TwoColour.colouredList R L S)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.normalList R (plainList R L S) x) *
        colourBasis R (colourIndex ∅ J) := by
  induction S generalizing x with
  | nil => simp [TwoColour.colouredList, plainList]
  | cons a S ih =>
    simp only [TwoColour.colouredList, plainList, List.map_cons,
      Fock.normalList_cons, List.length_map]
    change Fock.createVector R (TwoColour.leftVector R L a.1)
        (Fock.normalList R (TwoColour.colouredList R L S)
          (leftInclusion R x * colourBasis R (colourIndex ∅ J))) +
        (-1 : R) ^ S.length • Fock.normalList R (TwoColour.colouredList R L S)
          (Fock.contractVector R (TwoColour.leftVector R L a.2)
            (leftInclusion R x * colourBasis R (colourIndex ∅ J))) = _
    rw [ih, createVector_leftInclusion_mul_right,
      contractVector_leftInclusion_mul_right, ih]
    simp only [map_add, map_smul, add_mul, smul_mul_assoc, plainList]

theorem normalList_kernel_coevaluation (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) :
    Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L) =
      ∑ J ∈ (Finset.range L).powerset, (dualSign J : R) •
        (leftInclusion R (Fock.normalList R (plainList R L S) (Fock.basis R J)) *
          colourBasis R (colourIndex ∅ J)) := by
  rw [kernel_coevaluation]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro J hJ
  congr 1
  rw [← colourBasis_split, ← leftInclusion_basis, normalList_leftInclusion_mul_right]

theorem normalList_kernel_coefficient (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L))
        (colourIndex I.val J.val) =
      (dualSign J.val : R) *
        (Fock.basis R).repr (Fock.normalList R (plainList R L S) (Fock.basis R J.val)) I.val := by
  rw [normalList_kernel_coevaluation]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, leftInclusion_right_coefficient]
  simp [Finset.mem_powerset.mp J.property]

theorem matrix_single_eq_normalList (L : ℕ) (A I J : Index L) (c : R) :
    matrix R L (Pi.single A c) I J = c *
      (Fock.basis R).repr
        (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R J.val)) I.val := by
  rw [matrix, kernel_single, map_smul, Finsupp.smul_apply, smul_eq_mul,
    normalList_kernel_coefficient]
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
    simpa only [Int.cast_mul, Int.cast_one] using h
  calc
    _ = c * ((dualSign J.val : R) * (dualSign J.val : R)) *
        (Fock.basis R).repr
          (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R J.val)) I.val := by ring
    _ = _ := by rw [hs, mul_one]

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelRectangle
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.KernelRectangle

noncomputable section

variable {R D E M X : Type*} [CommRing R] [Fintype D]
  [AddCommGroup M] [Module R M]

theorem coefficientMatrix_comp_projection (b : Module.Basis E R M) (index : D → E)
    (S T : M →ₗ[R] M) (i j : D) :
    coefficientMatrix b index (T.comp ((projection b index).comp S)) i j =
      ∑ k, coefficientMatrix b index S k j * coefficientMatrix b index T i k := by
  simp only [coefficientMatrix, LinearMap.comp_apply, projection_apply, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

end

end Lemmata.FockCircuits.KernelRectangle
end
end

section
-- module Solutions.OAIQ684.FockCircuits_OperatorMatrix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

theorem finiteProjection_basis {L : ℕ} (I : Finset ℕ) (hI : I ⊆ Finset.range L) :
    finiteProjection R L (Fock.basis R I) = Fock.basis R I :=
  KernelRectangle.projection_basis (Fock.basis R) (fun I : Index L => I.val)
    Subtype.val_injective ⟨I, Finset.mem_powerset.mpr hI⟩

theorem finiteProjection_create_basis {L i : ℕ} (hi : i < L) (I : Index L) :
    finiteProjection R L (Fock.create R i (Fock.basis R I.val)) =
      Fock.create R i (Fock.basis R I.val) := by
  by_cases hmem : i ∈ I.val
  · simp only [Fock.create_basis_of_mem R hmem, map_zero]
  · obtain ⟨ε, hε⟩ := Fock.create_basis_of_not_mem R hmem
    rw [hε, Units.smul_def, map_zsmul]
    rw [finiteProjection_basis R (insert i I.val)
      (Finset.insert_subset (Finset.mem_range.mpr hi) (Finset.mem_powerset.mp I.property))]

theorem finiteProjection_contract_basis {L : ℕ} (i : ℕ) (I : Index L) :
    finiteProjection R L (Fock.contract R i (Fock.basis R I.val)) =
      Fock.contract R i (Fock.basis R I.val) := by
  by_cases hmem : i ∈ I.val
  · obtain ⟨ε, hε⟩ := Fock.contract_basis_of_mem R hmem
    rw [hε, Units.smul_def, map_zsmul]
    rw [finiteProjection_basis R (I.val.erase i)
      ((Finset.erase_subset i I.val).trans (Finset.mem_powerset.mp I.property))]
  · simp only [Fock.contract_basis_of_not_mem R hmem, map_zero]

theorem finiteProjection_operator {L : ℕ} (T : Fock R →ₗ[R] Fock R)
    (hT : ∀ I : Index L,
      finiteProjection R L (T (Fock.basis R I.val)) = T (Fock.basis R I.val))
    (v : Fock R) (hv : finiteProjection R L v = v) :
    finiteProjection R L (T v) = T v := by
  have hh := congrArg T hv
  calc
    finiteProjection R L (T v) = finiteProjection R L (T (finiteProjection R L v)) :=
      congrArg (finiteProjection R L) hh.symm
    _ = T (finiteProjection R L v) := by
      change finiteProjection R L (T (∑ I : Index L,
        (Fock.basis R).repr v I.val • Fock.basis R I.val)) =
        T (∑ I : Index L, (Fock.basis R).repr v I.val • Fock.basis R I.val)
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro I hI
      rw [hT I]
    _ = T v := hh

theorem finiteProjection_create {L i : ℕ} (hi : i < L) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.create R i v) = Fock.create R i v :=
  finiteProjection_operator R (Fock.create R i) (finiteProjection_create_basis R hi) v hv

theorem finiteProjection_contract {L : ℕ} (i : ℕ) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.contract R i v) = Fock.contract R i v :=
  finiteProjection_operator R (Fock.contract R i) (finiteProjection_contract_basis R i) v hv

theorem createVector_finiteVector (L : ℕ) (a : Fin L → R) (v : Fock R) :
    Fock.createVector R (finiteVector R L a) v = ∑ i, a i • Fock.create R i v := by
  simp only [Fock.createVector_apply, finiteVector, map_sum, map_smul,
    Finset.sum_mul, smul_mul_assoc, Fock.create_apply, Fock.generator]

theorem finiteProjection_createVector {L : ℕ} (a : Fin L → R) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.createVector R (finiteVector R L a) v) =
      Fock.createVector R (finiteVector R L a) v := by
  simp only [createVector_finiteVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteProjection_create R i.isLt v hv]

theorem finiteProjection_contractVector {L : ℕ} (a : Fin L → R) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.contractVector R (finiteVector R L a) v) =
      Fock.contractVector R (finiteVector R L a) v := by
  simp only [contractVector_finiteVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteProjection_contract R i v hv]

theorem finiteProjection_normalList {L : ℕ}
    (S : List ((Fin L → R) × (Fin L → R))) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.normalList R (plainList R L S) v) =
      Fock.normalList R (plainList R L S) v := by
  induction S generalizing v with
  | nil => simpa only [plainList, List.map_nil, Fock.normalList_nil, LinearMap.id_apply] using hv
  | cons a S ih =>
      simp only [plainList] at ih
      simp only [plainList, List.map_cons, Fock.normalList_cons, List.length_map, map_add, map_smul]
      rw [finiteProjection_createVector R a.1 _ (ih v hv)]
      rw [ih _ (finiteProjection_contractVector R a.2 v hv)]

end

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Duality
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

open scoped BigOperators

theorem rightProjection_left_word (I : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex I ∅)) = if I = ∅ then 1 else 0 := by
  rw [colourBasis_left_word, map_list_prod, List.map_map]
  cases h : I.sort with
  | nil =>
    have hI : I = ∅ := by
      have hs := congrArg List.toFinset h
      simpa using hs
    simp [hI]
  | cons i rest =>
    have hI : I ≠ ∅ := by
      intro hI
      subst I
      simp at h
    simp [h, hI, Function.comp_def]

theorem rightProjection_right_word (I : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex ∅ I)) = Fock.basis R I := by
  rw [colourBasis_right_word, map_list_prod, List.map_map]
  simp only [Function.comp_def, rightProjection_right]
  exact (Fock.basis_eq_sorted_prod R I).symm

theorem rightProjection_colourBasis (I J : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex I J)) =
      if I = ∅ then Fock.basis R J else 0 := by
  have hm (x y : Fock R) : rightProjection R (x * y) =
      rightProjection R x * rightProjection R y := (rightProjection R).map_mul x y
  rw [← colourBasis_split, hm, rightProjection_left_word, rightProjection_right_word]
  split_ifs <;> simp

theorem colourIndex_surjective (K : Finset (ℕ ⊕ₗ ℕ)) :
    ∃ I J : Finset ℕ, colourIndex I J = K := by
  classical
  let S : Finset (ℕ ⊕ ℕ) := K.image ofLex
  refine ⟨S.toLeft, S.toRight, ?_⟩
  ext z
  cases h : ofLex z with
  | inl i =>
    have hz : z = toLex (Sum.inl i) := by
      simpa only [toLex_ofLex] using congrArg toLex h
    rw [hz]
    simp [colourIndex, S]
  | inr j =>
    have hz : z = toLex (Sum.inr j) := by
      simpa only [toLex_ofLex] using congrArg toLex h
    rw [hz]
    simp [colourIndex, S]

theorem rightProjection_coefficient (x : Fock R) (J : Finset ℕ) :
    (Fock.basis R).repr (rightProjection R x) J =
      (colourBasis R).repr x (colourIndex ∅ J) := by
  classical
  let F : Fock R →ₗ[R] R :=
    (Finsupp.lapply J).comp ((Fock.basis R).repr.toLinearMap.comp (rightProjection R).toLinearMap)
  let G : Fock R →ₗ[R] R :=
    (Finsupp.lapply (colourIndex ∅ J)).comp (colourBasis R).repr.toLinearMap
  have h : F = G := by
    apply (colourBasis R).ext
    intro K
    obtain ⟨I, T, rfl⟩ := colourIndex_surjective K
    by_cases hI : I = ∅ <;>
      simp [F, G, hI, rightProjection_colourBasis, Finsupp.single_apply,
        colourIndex_eq_iff, eq_comm]
  simpa [F, G] using LinearMap.congr_fun h x

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Matching
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.exteriorEvaluate_cons _root_.Lemmata.FockCircuits.Matching.exteriorEvaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable {α : Type*}

theorem term_length {A B : List α} {t : Term α} (ht : t ∈ terms A B) :
    t.remaining.length + 2 * t.pairs.length = A.length + B.length := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [unmatched, List.length_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := List.length_eraseIdx_add_one j.isLt
      simp only [paired, List.length_cons]
      omega

theorem weight_eraseIdx (ν : α → ℕ) (B : List α) (j : Fin B.length) :
    weight ν (B.eraseIdx j) + (2 * ν B[j] + 1) = weight ν B := by
  induction B with
  | nil => exact Fin.elim0 j
  | cons b B ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_comm]
    · simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, weight_cons, Nat.add_assoc] using
        congrArg (fun n : ℕ => 2 * ν b + 1 + n) (ih j)

theorem term_energy (ν : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) :
    2 * pole ν t + weight ν t.remaining = weight ν A + weight ν B := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp [pole]
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [pole_unmatched, unmatched_remaining, weight_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := weight_eraseIdx ν B j
      simp only [pole_paired, paired_remaining, weight_cons]
      omega

theorem sum_map_eraseIdx (w : α → ℕ) (A : List α) (j : Fin A.length) :
    ((A.eraseIdx j).map w).sum + w A[j] = (A.map w).sum := by
  induction A with
  | nil => exact Fin.elim0 j
  | cons a A ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_comm]
    · simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, Nat.add_assoc] using
        congrArg (fun n : ℕ => w a + n) (ih j)

theorem term_weight_conservation (w : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) :
    (t.remaining.map w).sum + (t.pairs.map fun p => w p.1 + w p.2).sum =
      (A.map w).sum + (B.map w).sum := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [unmatched, List.map_cons, List.sum_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := sum_map_eraseIdx w B j
      simp only [paired, List.map_cons, List.sum_cons]
      omega

theorem pair_mem_sources {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) {p : α × α} (hp : p ∈ t.pairs) : p.1 ∈ A ∧ p.2 ∈ B := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp at hp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs hp
      exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      change p ∈ (a, B[j]) :: s.pairs at hp
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        exact ⟨by simp, List.getElem_mem j.isLt⟩
      · have h := ih hs hp
        exact ⟨List.mem_cons_of_mem _ h.1, List.eraseIdx_subset h.2⟩

theorem length_le_weight (ν : α → ℕ) (A : List α) : A.length ≤ weight ν A := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.length_cons, weight_cons]; omega

theorem incomplete_pole_bound (ν : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) (hparity : Even (A.length + B.length))
    (hne : t.remaining ≠ []) :
    pole ν t ≤ (weight ν A + weight ν B) / 2 - 1 := by
  have hc := term_length ht
  have he := term_energy ν ht
  have hw := length_le_weight ν t.remaining
  have hn := List.length_pos_iff.mpr hne
  rw [Nat.even_iff] at hparity
  omega

variable (R : Type*) [CommRing R]

theorem term_parity {A B : List α} {t : Term α} (ht : t ∈ terms A B) :
    (-1 : R) ^ t.remaining.length = (-1 : R) ^ (A.length + B.length) := by
  have h := term_length ht
  calc
    _ = (-1 : R) ^ t.remaining.length * ((-1 : R) ^ 2) ^ t.pairs.length := by simp
    _ = (-1 : R) ^ (t.remaining.length + 2 * t.pairs.length) := by
      rw [← pow_mul, ← pow_add]
    _ = _ := by rw [h]

theorem evaluate_append (κ : α → α → R) (u v : α → OneParticle R)
    (T U : List (Term α)) (x : Fock R) :
    evaluate R κ u v (T ++ U) x =
      evaluate R κ u v T x + evaluate R κ u v U x := by
  simp [evaluate]

theorem evaluate_paired (κ : α → α → R) (u v : α → OneParticle R)
    (a b : α) (s : ℕ) (T : List (Term α)) (x : Fock R) :
    evaluate R κ u v (T.map (paired a b s)) x =
      ((-1 : R) ^ s * κ a b) • evaluate R κ u v T x := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, evaluate_cons, coefficient_paired, paired_remaining,
      smul_add, smul_smul, ih]

theorem evaluate_unmatched (κ : α → α → R) (u v : α → OneParticle R)
    (a : α) (T : List (Term α)) (s : R)
    (h : ∀ t ∈ T, (-1 : R) ^ t.remaining.length = s) (x : Fock R) :
    evaluate R κ u v (T.map (unmatched a)) x =
      Fock.createVector R (u a) (evaluate R κ u v T x) +
        s • evaluate R κ u v T (Fock.contractVector R (v a) x) := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have ht := h t (by simp)
    have hT : ∀ t ∈ T, (-1 : R) ^ t.remaining.length = s :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, evaluate_cons, coefficient_unmatched, unmatched_remaining,
      Fock.normalList_cons, List.length_map, ht]
    rw [ih hT]
    simp only [map_add, map_smul, smul_add, smul_smul]
    module

theorem evaluate_flatten (κ : α → α → R) (u v : α → OneParticle R)
    (T : List (List (Term α))) (x : Fock R) :
    evaluate R κ u v T.flatten x =
      (T.map fun t => evaluate R κ u v t x).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [evaluate_append, ih]

theorem evaluate_terms_cons (κ : α → α → R) (u v : α → OneParticle R)
    (a : α) (A B : List α) (x : Fock R) :
    evaluate R κ u v (terms (a :: A) B) x =
      Fock.createVector R (u a) (evaluate R κ u v (terms A B) x) +
        (-1 : R) ^ (A.length + B.length) •
          evaluate R κ u v (terms A B) (Fock.contractVector R (v a) x) +
      ∑ j : Fin B.length, ((-1 : R) ^ (A.length + (j : ℕ)) * κ a B[j]) •
        evaluate R κ u v (terms A (B.eraseIdx j)) x := by
  classical
  rw [terms, evaluate_append, evaluate_unmatched R κ u v a _ _
    (fun t ht => term_parity R ht), evaluate_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, evaluate_paired]

theorem contract_normalList_map (u v : α → OneParticle R) (d : OneParticle R)
    (B : List α) (x : Fock R) :
    Fock.contractVector R d (Fock.normalList R (B.map fun a => (u a, v a)) x) =
      (∑ j : Fin B.length,
        ((-1 : R) ^ (j : ℕ) * Fock.coordinateDual R d (u B[j])) •
          Fock.normalList R ((B.eraseIdx j).map fun a => (u a, v a)) x) +
      (-1 : R) ^ B.length •
        Fock.normalList R (B.map fun a => (u a, v a)) (Fock.contractVector R d x) := by
  have h := Fock.contractVector_normalList R d (B.map fun a => (u a, v a)) x
  rw [Fock.wickDerivative_eq_sum] at h
  have hs :
      (∑ j : Fin (B.map fun a => (u a, v a)).length,
        ((-1 : R) ^ (j : ℕ) *
          Fock.coordinateDual R d (B.map fun a => (u a, v a))[j].1) •
          Fock.normalList R ((B.map fun a => (u a, v a)).eraseIdx j) x) =
      ∑ j : Fin B.length,
        ((-1 : R) ^ (j : ℕ) * Fock.coordinateDual R d (u B[j])) •
          Fock.normalList R ((B.eraseIdx j).map fun a => (u a, v a)) x := by
    apply Fintype.sum_equiv (finCongr (show
      (B.map fun a => (u a, v a)).length = B.length by simp))
    intro j
    simp [Fin.getElem_fin, List.getElem_map, List.eraseIdx_map]
  rw [hs] at h
  simpa only [List.length_map] using h

theorem normalList_product (u v : α → OneParticle R) (A B : List α) (x : Fock R) :
    Fock.normalList R (A.map fun a => (u a, v a))
        (Fock.normalList R (B.map fun a => (u a, v a)) x) =
      evaluate R (fun a b => Fock.coordinateDual R (v a) (u b)) u v (terms A B) x := by
  classical
  induction A generalizing B x with
  | nil => simp [terms, evaluate, coefficient]
  | cons a A ih =>
    rw [evaluate_terms_cons]
    simp only [List.map_cons, Fock.normalList_cons, List.length_map]
    rw [contract_normalList_map]
    simp only [map_add, map_sum, map_smul, Finset.smul_sum, smul_add, smul_smul]
    simp only [ih]
    simp only [pow_add, mul_assoc]
    module

section ChangeForm

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem alternatingPart_isAlt (B : LinearMap.BilinForm R M) :
    (alternatingPart R B).IsAlt := by
  intro x
  exact sub_self (B x x)

variable {N : Type*} [AddCommGroup N] [Module R N]

theorem twist_ι_mul (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (m : M) (x : ExteriorAlgebra R M) :
    twist R B hB (ExteriorAlgebra.ι R m * x) =
      ExteriorAlgebra.ι R m * twist R B hB x +
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B m)
          (twist R B hB x) := by
  simp only [twist, CliffordAlgebra.changeForm_ι_mul, LinearMap.neg_apply,
    map_neg, sub_neg_eq_add]

open ExteriorAlgebra in
theorem ι_mul_ιMulti_q (x : M) :
    ∀ (n : ℕ) (b : Fin n → M), ι R x * ιMulti R n b =
      ((-1 : ℤˣ) ^ n) • (ιMulti R n b * ι R x) := by
  intro n
  induction n with
  | zero => intro b; simp
  | succ n ih =>
    intro b
    rw [ιMulti_succ_apply, ← mul_assoc, show ι R x * ι R (b 0) = - (ι R (b 0) * ι R x) from
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap x (b 0)), neg_mul, mul_assoc, ih (Matrix.vecTail b),
      mul_smul_comm, pow_succ, mul_neg_one, Units.neg_smul]
    simp [mul_assoc]

open ExteriorAlgebra in
/-- Absent from our Mathlib: decomposable exterior elements of degrees `m` and `n` commute up to
the sign `(-1)^(m*n)`. -/
theorem ιMulti_mul_ιMulti_anticomm_q {m n : ℕ} (a : Fin m → M) (b : Fin n → M) :
    ιMulti R m a * ιMulti R n b = ((-1 : ℤˣ) ^ (m * n)) • (ιMulti R n b * ιMulti R m a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail a), mul_smul_comm, ← mul_assoc,
      ι_mul_ιMulti_q, smul_mul_assoc, ← mul_assoc, smul_smul, Nat.succ_mul, pow_add, mul_comm]

end ChangeForm

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_NormalSymbol
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem normalPair_ι_mul (a : OneParticle R × OneParticle R)
    (x : ExteriorAlgebra R (OneParticle R × OneParticle R)) :
    normalPair R (ExteriorAlgebra.ι R a * x) = normalStep R a (normalPair R x) := by
  unfold normalPair
  rw [CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]

theorem normalPair_word (L : List (OneParticle R × OneParticle R)) :
    normalPair R (L.map (ExteriorAlgebra.ι R)).prod =
      (normalList R L, (-1 : R) ^ L.length • normalList R L) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, normalPair_ι_mul, ih]
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      change createVector R a.1 (normalList R L x) +
        (-1 : R) ^ L.length • normalList R L (contractVector R a.2 x) = _
      rfl
    · apply LinearMap.ext
      intro x
      have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
        rw [← mul_pow]
        simp
      change -createVector R a.1 (((-1 : R) ^ L.length) • normalList R L x) -
        normalList R L (contractVector R a.2 x) = _
      simp only [normalList_cons, List.length_cons, LinearMap.smul_apply,
        map_smul, smul_add, smul_smul, pow_succ, mul_neg, mul_one, neg_smul,
        hs, one_smul]
      match_scalars <;>
        rcases neg_one_pow_eq_or R L.length with hsign | hsign <;>
        simp [hsign] <;> ring

theorem normalSymbol_word (L : List (OneParticle R × OneParticle R)) :
    normalSymbol R (L.map (ExteriorAlgebra.ι R)).prod = normalList R L := by
  change (normalPair R (L.map (ExteriorAlgebra.ι R)).prod).1 = _
  rw [normalPair_word]

theorem normalList_one (L : List (OneParticle R × OneParticle R)) :
    normalList R L 1 = (L.map fun a => ExteriorAlgebra.ι R a.1).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [normalList_cons, contractVector_one, map_zero, smul_zero,
      add_zero, ih, createVector_apply, List.map_cons, List.prod_cons]

theorem augmentation_normalList_one (L : List (OneParticle R × OneParticle R)) :
    augmentation R (normalList R L 1) = if L = [] then 1 else 0 := by
  rw [normalList_one]
  cases L with
  | nil => simp
  | cons a L => simp only [List.map_cons, List.prod_cons, map_mul,
      augmentation_ι, zero_mul, List.cons_ne_nil, ite_false, if_false]

theorem augmentation_basis (I : Finset ℕ) :
    augmentation R (basis R I) = if I = ∅ then 1 else 0 := by
  classical
  by_cases hI : I = ∅
  · subst I
    simp
  have hsort : I.sort ≠ [] := by
    intro hs
    have hc : I.card = 0 := by
      simpa only [Finset.length_sort, List.length_nil] using congrArg List.length hs
    exact hI (Finset.card_eq_zero.mp hc)
  obtain ⟨i, A, hA⟩ := List.exists_cons_of_ne_nil hsort
  rw [basis_eq_sorted_prod, hA, List.map_cons, List.prod_cons, map_mul]
  simp only [generator, augmentation_ι, zero_mul, hI, ite_false, if_false]

theorem augmentation_eq_basis_empty (x : Fock R) :
    augmentation R x = (basis R).repr x ∅ := by
  have he : (augmentation R).toLinearMap = (basis R).coord ∅ := by
    apply (basis R).ext
    intro I
    change augmentation R (basis R I) = (basis R).repr (basis R I) ∅
    rw [Module.Basis.repr_self_apply]
    exact augmentation_basis R I
  exact LinearMap.congr_fun he x

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_ExteriorMatching
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {α : Type*}

theorem word_eq_ιMulti (x : α → M) (A : List α) :
    word R x A = ExteriorAlgebra.ιMulti R A.length (fun j => x A[j]) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  unfold word
  simp only [Fin.getElem_fin]
  exact congrArg List.prod
    (List.ofFn_getElem_eq_map A (fun a => ExteriorAlgebra.ι R (x a))).symm

theorem word_block_exchange (x : α → M) (A C : List α) :
    word R x A * word R x C =
      ((-1 : ℤˣ) ^ (A.length * C.length)) • (word R x C * word R x A) := by
  simp only [word_eq_ιMulti]
  simpa only [Nat.mul_comm] using
    ιMulti_mul_ιMulti_anticomm_q R (fun j : Fin A.length => x A[j])
      (fun j : Fin C.length => x C[j])

theorem contract_word (x : α → M) (d : Module.Dual R M) (A : List α) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (word R x A) =
      ∑ j : Fin A.length, ((-1 : R) ^ (j : ℕ) * d (x A[j])) •
        word R x (A.eraseIdx j) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [word_cons, CliffordAlgebra.contractLeft_ι_mul, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.eraseIdx_cons_succ, word_cons, Finset.mul_sum, Finset.smul_sum,
      Algebra.mul_smul_comm, pow_succ, mul_neg, neg_mul, mul_one, neg_smul,
      Finset.sum_neg_distrib]
    module

theorem contract_word_mul_of_zero (x : α → M) (d : Module.Dual R M)
    (A : List α) (y : ExteriorAlgebra R M) (hA : ∀ a ∈ A, d (x a) = 0) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (word R x A * y) =
      (-1 : R) ^ A.length •
        (word R x A * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d y) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha : d (x a) = 0 := hA a (by simp)
    have hA' : ∀ b ∈ A, d (x b) = 0 := fun b hb => hA b (List.mem_cons_of_mem _ hb)
    simp only [word_cons, mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
      ha, zero_smul, zero_sub, ih hA', List.length_cons,
      Algebra.mul_smul_comm, pow_succ, mul_neg, mul_one, neg_smul]

theorem twist_word_of_zero (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A : List α) (hA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0) :
    twist R B hB (word R x A) = word R x A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hAA : ∀ b ∈ A, ∀ c ∈ A, B (x b) (x c) = 0 :=
      fun b hb c hc => hA b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have haA : ∀ b ∈ A, B (x a) (x b) = 0 :=
      fun b hb => hA a (by simp) b (List.mem_cons_of_mem _ hb)
    rw [word_cons, twist_ι_mul, ih hAA, contract_word]
    have hz : (∑ j : Fin A.length, ((-1 : R) ^ (j : ℕ) * B (x a) (x A[j])) •
        word R x (A.eraseIdx j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [haA A[j] (List.getElem_mem j.isLt), mul_zero, zero_smul]
    rw [hz, add_zero]

theorem exteriorEvaluate_append (κ : α → α → R) (x : α → M)
    (T U : List (Term α)) :
    exteriorEvaluate R κ x (T ++ U) = exteriorEvaluate R κ x T + exteriorEvaluate R κ x U := by
  simp [exteriorEvaluate]

theorem exteriorEvaluate_unmatched (κ : α → α → R) (x : α → M)
    (a : α) (T : List (Term α)) :
    exteriorEvaluate R κ x (T.map (unmatched a)) =
      ExteriorAlgebra.ι R (x a) * exteriorEvaluate R κ x T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, exteriorEvaluate_cons, coefficient_unmatched,
      unmatched_remaining, word_cons, ih, mul_add, Algebra.mul_smul_comm]

theorem exteriorEvaluate_paired (κ : α → α → R) (x : α → M)
    (a b : α) (s : ℕ) (T : List (Term α)) :
    exteriorEvaluate R κ x (T.map (paired a b s)) =
      ((-1 : R) ^ s * κ a b) • exteriorEvaluate R κ x T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, exteriorEvaluate_cons, coefficient_paired,
      paired_remaining, smul_add, smul_smul, ih]

theorem exteriorEvaluate_flatten (κ : α → α → R) (x : α → M)
    (T : List (List (Term α))) :
    exteriorEvaluate R κ x T.flatten = (T.map fun t => exteriorEvaluate R κ x t).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [exteriorEvaluate_append, ih]

theorem exteriorEvaluate_terms_cons (κ : α → α → R) (x : α → M)
    (a : α) (A B : List α) :
    exteriorEvaluate R κ x (terms (a :: A) B) =
      ExteriorAlgebra.ι R (x a) * exteriorEvaluate R κ x (terms A B) +
        ∑ j : Fin B.length, ((-1 : R) ^ (A.length + (j : ℕ)) * κ a B[j]) •
          exteriorEvaluate R κ x (terms A (B.eraseIdx j)) := by
  rw [terms, exteriorEvaluate_append, exteriorEvaluate_unmatched, exteriorEvaluate_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, exteriorEvaluate_paired]

theorem twist_word_product (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) :
    twist R B hB (word R x A * word R x C) =
      exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms A C) := by
  classical
  induction A generalizing C with
  | nil => simp [terms, exteriorEvaluate, coefficient, twist_word_of_zero R B hB x C hCC]
  | cons a A ih =>
    have hAA' : ∀ b ∈ A, ∀ c ∈ A, B (x b) (x c) = 0 :=
      fun b hb c hc => hAA b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have haA : ∀ b ∈ A, B (x a) (x b) = 0 :=
      fun b hb => hAA a (by simp) b (List.mem_cons_of_mem _ hb)
    have hcomm : twist R B hB
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a))
          (word R x A * word R x C)) =
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a))
          (twist R B hB (word R x A * word R x C)) := by
      simpa only [twist] using CliffordAlgebra.changeForm_contractLeft
        (negative_form_zero R B hB) (B (x a)) (word R x A * word R x C)
    have hd : (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a)))
        (twist R B hB (word R x A * word R x C)) =
        ∑ j : Fin C.length, ((-1 : R) ^ (A.length + (j : ℕ)) * B (x a) (x C[j])) •
          exteriorEvaluate R (fun b c => B (x b) (x c)) x (terms A (C.eraseIdx j)) := by
      rw [← hcomm, contract_word_mul_of_zero R x (B (x a)) A _ haA, contract_word]
      simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_smul, map_sum,
        Finset.smul_sum, smul_smul, pow_add, mul_assoc]
      apply Finset.sum_congr rfl
      intro j hj
      have hCC' : ∀ b ∈ C.eraseIdx j, ∀ c ∈ C.eraseIdx j, B (x b) (x c) = 0 :=
        fun b hb c hc => hCC b (List.eraseIdx_subset hb) c (List.eraseIdx_subset hc)
      rw [ih (C.eraseIdx j) hAA' hCC']
    rw [word_cons, mul_assoc, twist_ι_mul, hd, ih C hAA' hCC, exteriorEvaluate_terms_cons]

theorem exterior_matching_exchange (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) :
    exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms A C) =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms C A) := by
  rw [← twist_word_product R B hB x A C hAA hCC,
    ← twist_word_product R B hB x C A hCC hAA, word_block_exchange]
  simp only [Units.smul_def, map_zsmul]

theorem full_matching_vacuum (u v : α → OneParticle R) (A C : List α) :
    Fock.augmentation R
        (Fock.normalList R (A.map fun a => (u a, v a))
          (Fock.normalList R (C.map fun a => (u a, v a)) 1)) =
      ((terms A C).map fun t =>
        if t.remaining = [] then
          coefficient R (fun a b => Fock.coordinateDual R (v a) (u b)) t else 0).sum := by
  rw [normalList_product]
  simp only [evaluate, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [map_smul, Fock.augmentation_normalList_one, List.map_eq_nil_iff]
  by_cases h : t.remaining = [] <;> simp [h, smul_eq_mul]

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_PartialCancellation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem upperBound_mono {p : LaurentPolynomial R} {a b : ℤ}
    (hp : UpperBound R p a) (hab : a ≤ b) : UpperBound R p b :=
  fun i hi => (hp i hi).trans hab

theorem lowerBound_mono {p : LaurentPolynomial R} {a b : ℤ}
    (hp : LowerBound R p a) (hab : b ≤ a) : LowerBound R p b :=
  fun i hi => hab.trans (hp i hi)

theorem upperBound_add {p q : LaurentPolynomial R} {a : ℤ}
    (hp : UpperBound R p a) (hq : UpperBound R q a) : UpperBound R (p + q) a := by
  intro i hi
  have h : i ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hi)
  rcases Finset.mem_union.mp h with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem lowerBound_add {p q : LaurentPolynomial R} {a : ℤ}
    (hp : LowerBound R p a) (hq : LowerBound R q a) : LowerBound R (p + q) a := by
  intro i hi
  have h : i ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hi)
  rcases Finset.mem_union.mp h with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem multiplier_upperBound (d : ℕ) :
    UpperBound R (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d) (2 * (d : ℤ)) := by
  have hT : UpperBound R (LaurentPolynomial.T 2) 2 := by
    simpa using upperBound_monomial R 1 2 2 le_rfl
  have hC : UpperBound R (-1) 2 := by
    simpa using upperBound_monomial R (-1) 0 2 (by omega)
  have hs : UpperBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 2 := by
    simpa only [sub_eq_add_neg] using upperBound_add R hT hC
  induction d with
  | zero => simpa using upperBound_monomial R 1 0 0 le_rfl
  | succ d ih =>
    simpa only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one] using
      upperBound_mul R ih hs

theorem multiplier_lowerBound (d : ℕ) :
    LowerBound R (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d) 0 := by
  have hT : LowerBound R (LaurentPolynomial.T 2) 0 := by
    simpa using lowerBound_monomial R 1 2 0 (by omega)
  have hC : LowerBound R (-1) 0 := by
    simpa using lowerBound_monomial R (-1) 0 0 le_rfl
  have hs : LowerBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 0 := by
    simpa only [sub_eq_add_neg] using lowerBound_add R hT hC
  induction d with
  | zero => simpa using lowerBound_monomial R 1 0 0 le_rfl
  | succ d ih =>
    rw [pow_succ]
    simpa only [zero_add] using lowerBound_mul R ih hs

theorem list_prod_power_factors {α : Type*} (P : List α) (s : LaurentPolynomial R)
    (p : α → ℕ) (f : α → LaurentPolynomial R) :
    (P.map fun x => s ^ p x * f x).prod =
      s ^ (P.map p).sum * (P.map f).prod := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    ring

theorem weighted_product_factor {α : Type*} (P : List α) (s : LaurentPolynomial R)
    (p : α → ℕ) (f : α → LaurentPolynomial R) (d : ℕ) (hp : (P.map p).sum ≤ d) :
    s ^ d * (P.map f).prod =
      s ^ (d - (P.map p).sum) * (P.map fun x => s ^ p x * f x).prod := by
  rw [list_prod_power_factors R P s p f, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hp]

theorem upperBound_list_prod {α : Type*} (P : List α) (f : α → LaurentPolynomial R)
    (hf : ∀ p ∈ P, UpperBound R (f p) 0) : UpperBound R (P.map f).prod 0 := by
  induction P with
  | nil => simpa using upperBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    have hP : ∀ q ∈ P, UpperBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simpa using upperBound_mul R (hf p (by simp)) (ih hP)

theorem lowerBound_list_prod {α : Type*} (P : List α) (f : α → LaurentPolynomial R)
    (hf : ∀ p ∈ P, LowerBound R (f p) 0) : LowerBound R (P.map f).prod 0 := by
  induction P with
  | nil => simpa using lowerBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    have hP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simpa using lowerBound_mul R (hf p (by simp)) (ih hP)

theorem product_difference_upperBound {α : Type*} (P : List α)
    (f g : α → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ p ∈ P, UpperBound R (f p) 0)
    (hg : ∀ p ∈ P, UpperBound R (g p) 0)
    (he : ∀ p ∈ P, UpperBound R (f p - g p) a) :
    UpperBound R ((P.map f).prod - (P.map g).prod) a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hfP : ∀ q ∈ P, UpperBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hgP : ∀ q ∈ P, UpperBound R (g q) 0 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have heP : ∀ q ∈ P, UpperBound R (f q - g q) a :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h₁ := upperBound_mul R (he p (by simp)) (upperBound_list_prod R P f hfP)
    have h₂ := upperBound_mul R (hg p (by simp)) (ih hfP hgP heP)
    simp only [List.map_cons, List.prod_cons]
    have hsplit : f p * (P.map f).prod - g p * (P.map g).prod =
        (f p - g p) * (P.map f).prod + g p * ((P.map f).prod - (P.map g).prod) := by ring
    rw [hsplit]
    exact upperBound_add R (by simpa using h₁) (by simpa using h₂)

theorem product_difference_lowerBound {α : Type*} (P : List α)
    (f g : α → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ p ∈ P, LowerBound R (f p) 0)
    (hg : ∀ p ∈ P, LowerBound R (g p) 0)
    (he : ∀ p ∈ P, LowerBound R (f p - g p) a) :
    LowerBound R ((P.map f).prod - (P.map g).prod) a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hfP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hgP : ∀ q ∈ P, LowerBound R (g q) 0 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have heP : ∀ q ∈ P, LowerBound R (f q - g q) a :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h₁ := lowerBound_mul R (he p (by simp)) (lowerBound_list_prod R P f hfP)
    have h₂ := lowerBound_mul R (hg p (by simp)) (ih hfP hgP heP)
    simp only [List.map_cons, List.prod_cons]
    have hsplit : f p * (P.map f).prod - g p * (P.map g).prod =
        (f p - g p) * (P.map f).prod + g p * ((P.map f).prod - (P.map g).prod) := by ring
    rw [hsplit]
    exact lowerBound_add R (by simpa using h₁) (by simpa using h₂)

theorem pairConstant_upperBound (p : ℕ × ℕ) : UpperBound R (pairConstant R p) 0 := by
  simpa [pairConstant] using upperBound_monomial R (Fock.contractionCoefficient p.1 p.2 : R) 0 0 le_rfl

theorem neg_pairConstant_lowerBound (p : ℕ × ℕ) : LowerBound R (-pairConstant R p) 0 := by
  simpa [pairConstant] using lowerBound_monomial R (-(Fock.contractionCoefficient p.1 p.2 : R)) 0 0 le_rfl

theorem forward_products_difference (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.2 ≤ N) :
    UpperBound R ((P.map (clearedForward R L)).prod - (P.map (pairConstant R)).prod)
      (-2 * ((L - N : ℕ) : ℤ)) := by
  have he : ∀ p ∈ P, UpperBound R (clearedForward R L p - pairConstant R p)
      (-2 * ((L - N : ℕ) : ℤ)) := by
    intro p hp
    have hn := hP p hp
    exact upperBound_mono R (forwardContraction_cleared R L p.1 p.2 (by omega)) (by omega)
  apply product_difference_upperBound R P (clearedForward R L) (pairConstant R) _
  · intro p hp
    have he0 := upperBound_mono R (he p hp) (show -2 * ((L - N : ℕ) : ℤ) ≤ 0 by omega)
    simpa using upperBound_add R he0 (pairConstant_upperBound R p)
  · intro p hp
    exact pairConstant_upperBound R p
  · exact he

theorem reverse_products_difference (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.1 ≤ N) :
    LowerBound R ((P.map (clearedReverse R L)).prod - (P.map fun p => -pairConstant R p).prod)
      (2 * ((L - N : ℕ) : ℤ)) := by
  have he : ∀ p ∈ P, LowerBound R (clearedReverse R L p - (-pairConstant R p))
      (2 * ((L - N : ℕ) : ℤ)) := by
    intro p hp
    have hm := hP p hp
    have h := reverseContraction_cleared R L p.1 p.2 (by omega)
    exact lowerBound_mono R (by simpa only [clearedReverse, pairConstant, sub_neg_eq_add] using h)
      (by omega)
  apply product_difference_lowerBound R P (clearedReverse R L) (fun p => -pairConstant R p) _
  · intro p hp
    have he0 := lowerBound_mono R (he p hp) (show 0 ≤ 2 * ((L - N : ℕ) : ℤ) by omega)
    simpa using lowerBound_add R he0 (neg_pairConstant_lowerBound R p)
  · intro p hp
    exact neg_pairConstant_lowerBound R p
  · exact he

theorem forward_products_constantTerm (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.2 ≤ N) (u v : LaurentPolynomial R) (a b : ℤ)
    (hu : UpperBound R u a) (hv : UpperBound R v b)
    (hmargin : a - 2 * ((L - N : ℕ) : ℤ) + b < 0) :
    (u * (P.map (clearedForward R L)).prod * v).coeff 0 =
      (u * (P.map (pairConstant R)).prod * v).coeff 0 := by
  have he := forward_products_difference R L N P hN hP
  have hz := constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (upperBound_mul R hu he) hv) hmargin
  have hsplit : u * (P.map (clearedForward R L)).prod * v -
        u * (P.map (pairConstant R)).prod * v =
      u * ((P.map (clearedForward R L)).prod - (P.map (pairConstant R)).prod) * v := by ring
  have h : (u * (P.map (clearedForward R L)).prod * v -
      u * (P.map (pairConstant R)).prod * v).coeff 0 = 0 := by rw [hsplit]; exact hz
  simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] using h

theorem reverse_products_constantTerm (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.1 ≤ N) (u v : LaurentPolynomial R) (a b : ℤ)
    (hu : LowerBound R u a) (hv : LowerBound R v b)
    (hmargin : 0 < a + 2 * ((L - N : ℕ) : ℤ) + b) :
    (u * (P.map (clearedReverse R L)).prod * v).coeff 0 =
      (u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 := by
  have he := reverse_products_difference R L N P hN hP
  have hz := constantTerm_eq_zero_of_lowerBound R
    (lowerBound_mul R (lowerBound_mul R hu he) hv) hmargin
  have hsplit : u * (P.map (clearedReverse R L)).prod * v -
        u * (P.map fun p => -pairConstant R p).prod * v =
      u * ((P.map (clearedReverse R L)).prod - (P.map fun p => -pairConstant R p).prod) * v := by ring
  have h : (u * (P.map (clearedReverse R L)).prod * v -
      u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 = 0 := by rw [hsplit]; exact hz
  simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] using h

theorem constantTerm_mul_of_nonnegative {p q : LaurentPolynomial R}
    (hp : LowerBound R p 0) (hq : LowerBound R q 0) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hpi := hp i hi
    have hz : q.coeff (-i + 0) = 0 := by
      by_contra h
      have := hq (-i + 0) (Finsupp.mem_support_iff.mpr h)
      omega
    change p.coeff i * q.coeff (-i + 0) = 0
    rw [hz, mul_zero]
  · intro h
    have hp0 := Finsupp.notMem_support_iff.mp h
    simp [hp0]

theorem constantTerm_list_prod_of_nonnegative {α : Type*} (P : List α)
    (f : α → LaurentPolynomial R) (hf : ∀ p ∈ P, LowerBound R (f p) 0) :
    (P.map f).prod.coeff 0 = (P.map fun p => (f p).coeff 0).prod := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons]
    rw [constantTerm_mul_of_nonnegative R (hf p (by simp)) (lowerBound_list_prod R P f hP), ih hP]

theorem multiplier_constantTerm (d : ℕ) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1 : LaurentPolynomial R) ^ d).coeff 0 = (-1 : R) ^ d := by
  have hs : LowerBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 0 := by
    simpa using multiplier_lowerBound R 1
  have hc : ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1 : LaurentPolynomial R).coeff 0 = -1 := by simp
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, constantTerm_mul_of_nonnegative R (multiplier_lowerBound R d) hs, ih, hc, pow_succ]

theorem reverseMonomial_constantTerm (m n k : ℕ) :
    (reverseMonomial R m n k).coeff 0 =
      if k = m then ((negativeCoefficient n k * positiveCoefficient m k : ℤ) : R) else 0 := by
  have he : 2 * ((k : ℤ) - m) = 0 ↔ k = m := by omega
  simp only [reverseMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he]

theorem reverseContraction_constantTerm (L m n : ℕ) (hmL : m < L) :
    (reverseTail R 0 L m n).coeff 0 = (Fock.contractionCoefficient n m : R) := by
  classical
  simp only [reverseTail, Nat.Ico_zero_eq_range, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, reverseMonomial_constantTerm]
  rw [Finset.sum_eq_single m]
  · simp [positiveCoefficient, negativeCoefficient, Fock.contractionCoefficient, Nat.add_comm]
  · intro k hk hkm
    simp [hkm]
  · intro h
    exact (h (Finset.mem_range.mpr hmL)).elim

theorem forward_product_upperBound (L : ℕ) (P : List (ℕ × ℕ)) :
    UpperBound R (P.map fun p => forwardTail R 0 L p.1 p.2).prod
      (-2 * (poleSum P : ℤ)) := by
  induction P with
  | nil => simpa [poleSum] using upperBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    simp only [List.map_cons, List.prod_cons]
    have he : -2 * ((p.1 : ℤ) + p.2 + 1) + -2 * (poleSum P : ℤ) =
        -2 * (poleSum (p :: P) : ℤ) := by rw [poleSum_cons]; push_cast <;> ring
    rw [← he]
    exact upperBound_mul R (forwardContraction_upperBound R L p.1 p.2) ih

theorem full_forward_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hpole : poleSum P = d + 1) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
      (P.map fun p => forwardTail R 0 L p.1 p.2).prod).coeff 0 = 0 := by
  apply constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (multiplier_upperBound R d) (forward_product_upperBound R L P))
  omega

theorem full_reverse_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hP : ∀ p ∈ P, p.1 < L) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
      (P.map fun p => reverseTail R 0 L p.1 p.2).prod).coeff 0 =
      (-1 : R) ^ d * (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod := by
  have hnonneg : ∀ p ∈ P, LowerBound R (reverseTail R 0 L p.1 p.2) 0 :=
    fun p hp => reverseContraction_lowerBound R L p.1 p.2
  rw [constantTerm_mul_of_nonnegative R (multiplier_lowerBound R d)
    (lowerBound_list_prod R P _ hnonneg), multiplier_constantTerm,
    constantTerm_list_prod_of_nonnegative R P _ hnonneg]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p hp
  exact reverseContraction_constantTerm R L p.1 p.2 (hP p hp)

theorem contraction_product_reversal (P : List (ℕ × ℕ)) :
    (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod *
        (-1 : R) ^ poleSum P =
      (-1 : R) ^ P.length * (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  induction P with
  | nil => simp [poleSum]
  | cons p P ih =>
    have hp : (Fock.contractionCoefficient p.2 p.1 : R) * (-1 : R) ^ (p.1 + p.2 + 1) =
        -(Fock.contractionCoefficient p.1 p.2 : R) := by
      simpa only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
        congrArg (Int.castRingHom R) (contraction_reversal_sign p.1 p.2)
    simp only [List.map_cons, List.prod_cons, poleSum_cons, List.length_cons]
    rw [pow_add]
    calc
      _ = ((Fock.contractionCoefficient p.2 p.1 : R) * (-1 : R) ^ (p.1 + p.2 + 1)) *
          ((P.map fun q => (Fock.contractionCoefficient q.2 q.1 : R)).prod * (-1 : R) ^ poleSum P) := by ring
      _ = _ := by rw [hp, ih, pow_succ]; ring

theorem two_poleSum (P : List (ℕ × ℕ)) :
    2 * poleSum P = pairedLeftWeight P + pairedRightWeight P := by
  induction P with
  | nil => simp [poleSum, pairedLeftWeight, pairedRightWeight]
  | cons p P ih =>
    simp only [poleSum_cons, pairedLeftWeight, pairedRightWeight,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem pairedLeftWeight_positive {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    0 < pairedLeftWeight P := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons p P => simp only [pairedLeftWeight, List.map_cons, List.sum_cons]; omega

theorem pairedRightWeight_positive {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    0 < pairedRightWeight P := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons p P => simp only [pairedRightWeight, List.map_cons, List.sum_cons]; omega

theorem pairedLeftWeight_mem {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    2 * p.1 + 1 ≤ pairedLeftWeight P := by
  change 2 * p.1 + 1 ≤ (P.map fun q => 2 * q.1 + 1).sum
  apply List.single_le_sum (fun x _ => Nat.zero_le x)
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem pairedRightWeight_mem {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    2 * p.2 + 1 ≤ pairedRightWeight P := by
  change 2 * p.2 + 1 ≤ (P.map fun q => 2 * q.2 + 1).sum
  apply List.single_le_sum (fun x _ => Nat.zero_le x)
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem cutoff_partial_replacements (L e W w d : ℕ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + W ≤ 2 * L)
    (v : LaurentPolynomial R)
    (hvUpper : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hvLower : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff 0 =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff 0) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff 0 =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff 0) := by
  classical
  by_cases hP : P = []
  · subst P
    simp [poleSum]
  have hleftPos := pairedLeftWeight_positive hP
  have hrightPos := pairedRightWeight_positive hP
  have hpoles := two_poleSum P
  let A := (pairedLeftWeight P - 1) / 2
  let B := (pairedRightWeight P - 1) / 2
  have hA : A < L := by dsimp [A]; omega
  have hB : B < L := by dsimp [B]; omega
  have hPA : ∀ p ∈ P, p.1 ≤ A := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    dsimp [A]
    omega
  have hPB : ∀ p ∈ P, p.2 ≤ B := by
    intro p hp
    have h := pairedRightWeight_mem hp
    dsimp [B]
    omega
  constructor
  · rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => forwardTail R 0 L p.1 p.2) d hpole]
    apply forward_products_constantTerm R L B P hB hPB
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
      (2 * ((d - poleSum P : ℕ) : ℤ)) ((e : ℤ) - (w - pairedLeftWeight P : ℕ))
      (multiplier_upperBound R _) hvUpper
    dsimp [A, B] at *
    omega
  · rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => reverseTail R 0 L p.1 p.2) d hpole]
    apply reverse_products_constantTerm R L A P hA hPA
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
      0 (-(e : ℤ) - (w - pairedLeftWeight P : ℕ)) (multiplier_lowerBound R _) hvLower
    dsimp [A, B] at *
    omega

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_LaurentExterior
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem degreeBound_add {dir a : ℤ} {p q : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hq : DegreeBound R dir q a) :
    DegreeBound R dir (p + q) a := by
  intro n hn
  have h : n ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hn)
  rcases Finset.mem_union.mp h with hn | hn
  · exact hp n hn
  · exact hq n hn

theorem degreeBound_mul {dir a b : ℤ} {p q : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hq : DegreeBound R dir q b) :
    DegreeBound R dir (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by
      intro he
      subst n
      rw [mul_add] at h
      omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem degreeBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R)
    (dir a : ℤ) (hf : ∀ i ∈ s, DegreeBound R dir (f i) a) :
    DegreeBound R dir (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    exact h (hf i hi n (Finsupp.mem_support_iff.mpr hni))
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem degreeBound_zsmul {dir a : ℤ} {p : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (z : ℤ) : DegreeBound R dir (z • p) a := by
  intro n hn
  apply hp n
  apply Finsupp.mem_support_iff.mpr
  intro hz
  have h : (z • p).coeff n = 0 := by
    change z • p.coeff n = 0
    rw [hz, smul_zero]
  exact (Finsupp.mem_support_iff.mp hn) h

theorem degreeBound_monomial (dir : ℤ) (c : R) (n a : ℤ) (hn : dir * n ≤ a) :
    DegreeBound R dir (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have he : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  simpa only [he] using hn

variable {ι M : Type*} [LinearOrder ι] [AddCommGroup M] [Module (LaurentPolynomial R) M]

theorem exteriorWeight_union (ω : ι → ℤ) {I J : Finset ι} (hIJ : Disjoint I J) :
    exteriorWeight ω (I ∪ J) = exteriorWeight ω I + exteriorWeight ω J := by
  exact Finset.sum_union hIJ

theorem exteriorBound_add (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {x y : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (hy : ExteriorBound R b dir ω a y) :
    ExteriorBound R b dir ω a (x + y) := by
  intro I
  simp only [map_add, Finsupp.add_apply]
  exact degreeBound_add R (hx I) (hy I)

theorem exteriorBound_sum (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {κ : Type*} (s : Finset κ)
    (f : κ → ExteriorAlgebra (LaurentPolynomial R) M)
    (hf : ∀ k ∈ s, ExteriorBound R b dir ω a (f k)) :
    ExteriorBound R b dir ω a (∑ k ∈ s, f k) := by
  intro I
  simp only [map_sum, Finsupp.finsetSum_apply]
  exact degreeBound_sum R s (fun k => b.ExteriorAlgebra.repr (f k) I) dir _
    (fun k hk => hf k hk I)

theorem exteriorBound_zsmul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {x : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (z : ℤ) : ExteriorBound R b dir ω a (z • x) := by
  intro I
  simp only [map_zsmul, Finsupp.smul_apply]
  exact degreeBound_zsmul R (hx I) z

theorem exteriorBound_scalar_basis (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) (I : Finset ι) (c : LaurentPolynomial R)
    (hc : DegreeBound R dir c (exteriorWeight ω I + a)) :
    ExteriorBound R b dir ω a (c • b.ExteriorAlgebra I) := by
  classical
  intro J
  by_cases hIJ : I = J
  · subst J
    simpa only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      ite_true, if_true, smul_eq_mul, mul_one] using hc
  · simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      hIJ, ite_false, if_false, smul_eq_mul, mul_zero]
    exact degreeBound_zero R dir _

theorem exteriorBasis_product (b : Module.Basis ι (LaurentPolynomial R) M)
    {I J : Finset ι} (hIJ : Disjoint I J) :
    ∃ ε : ℤˣ, b.ExteriorAlgebra I * b.ExteriorAlgebra J = ε • b.ExteriorAlgebra (I ∪ J) := by
  have hd : Disjoint (Set.powersetCard.ofCard (s := I) rfl).val
      (Set.powersetCard.ofCard (s := J) rfl).val := hIJ
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simpa only [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union,
    Set.powersetCard.val_ofCard] using ExteriorAlgebra.basis_mul_of_disjoint b
      (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) hd

theorem exteriorBound_scalar_basis_mul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a a' : ℤ) (I J : Finset ι)
    (c d : LaurentPolynomial R)
    (hc : DegreeBound R dir c (exteriorWeight ω I + a))
    (hd : DegreeBound R dir d (exteriorWeight ω J + a')) :
    ExteriorBound R b dir ω (a + a')
      ((c • b.ExteriorAlgebra I) * (d • b.ExteriorAlgebra J)) := by
  classical
  by_cases hIJ : Disjoint I J
  · obtain ⟨ε, hε⟩ := exteriorBasis_product R b hIJ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hε, Units.smul_def, smul_comm]
    apply exteriorBound_zsmul R b dir ω (a + a') _ (ε : ℤ)
    apply exteriorBound_scalar_basis R b dir ω (a + a') (I ∪ J) (c * d)
    have hp := degreeBound_mul R hc hd
    have he : exteriorWeight ω I + a + (exteriorWeight ω J + a') =
        exteriorWeight ω (I ∪ J) + (a + a') := by
      rw [exteriorWeight_union ω hIJ]
      ring
    simpa only [he] using hp
  · have hz : b.ExteriorAlgebra I * b.ExteriorAlgebra J = 0 := by
      exact ExteriorAlgebra.basis_mul_of_not_disjoint b
        (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) hIJ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hz, smul_zero]
    exact exteriorBound_zero R b dir ω (a + a')

theorem exteriorBound_mul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) {a a' : ℤ} {x y : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (hy : ExteriorBound R b dir ω a' y) :
    ExteriorBound R b dir ω (a + a') (x * y) := by
  classical
  have hex (z : ExteriorAlgebra (LaurentPolynomial R) M) : z =
      ∑ I ∈ (b.ExteriorAlgebra.repr z).support,
        b.ExteriorAlgebra.repr z I • b.ExteriorAlgebra I := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.ExteriorAlgebra.linearCombination_repr z).symm
  rw [hex x, hex y, Finset.sum_mul]
  apply exteriorBound_sum R b dir ω (a + a')
  intro I hI
  rw [Finset.mul_sum]
  apply exteriorBound_sum R b dir ω (a + a')
  intro J hJ
  exact exteriorBound_scalar_basis_mul R b dir ω a a' I J _ _ (hx I) (hy J)

theorem sourceBound_add {a : ℤ} {x y : Fock (LaurentPolynomial R)}
    (hx : SourceBound R a x) (hy : SourceBound R a y) : SourceBound R a (x + y) :=
  ⟨exteriorBound_add R _ _ _ _ hx.1 hy.1, exteriorBound_add R _ _ _ _ hx.2 hy.2⟩

theorem sourceBound_sum {κ : Type*} (s : Finset κ) (f : κ → Fock (LaurentPolynomial R))
    (a : ℤ) (hf : ∀ i ∈ s, SourceBound R a (f i)) : SourceBound R a (∑ i ∈ s, f i) :=
  ⟨exteriorBound_sum R _ _ _ _ s f (fun i hi => (hf i hi).1),
    exteriorBound_sum R _ _ _ _ s f (fun i hi => (hf i hi).2)⟩

theorem sourceBound_mul {a b : ℤ} {x y : Fock (LaurentPolynomial R)}
    (hx : SourceBound R a x) (hy : SourceBound R b y) : SourceBound R (a + b) (x * y) := by
  refine ⟨?_, exteriorBound_mul R _ _ _ hx.2 hy.2⟩
  simpa only [neg_add] using exteriorBound_mul R _ _ _ hx.1 hy.1

theorem sourceBound_one : SourceBound R 0 1 := by
  have he : (colourParticleBasis R).ExteriorAlgebra ∅ = 1 := by
    exact (Fock.exteriorBasis_eq_sorted_prod (LaurentPolynomial R) _ ∅).trans (by simp)
  have hbound (dir : ℤ) (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
      ExteriorBound R (colourParticleBasis R) dir ω 0 1 := by
    have hc : DegreeBound R dir (1 : LaurentPolynomial R) (exteriorWeight ω ∅ + 0) := by
      simpa only [exteriorWeight, Finset.sum_empty, zero_add,
        map_one, LaurentPolynomial.T_zero, one_mul] using
          degreeBound_monomial R dir 1 0 0 (by simp)
    simpa only [one_smul, he] using
      exteriorBound_scalar_basis R (colourParticleBasis R) dir ω 0 ∅ 1 hc
  exact ⟨by simpa only [neg_zero] using hbound 1 leftGrade, hbound (-1) rightGrade⟩

theorem colourBasis_left_singleton (k : ℕ) :
    (colourParticleBasis R).ExteriorAlgebra {toLex (Sum.inl k)} =
      TwoColour.left (LaurentPolynomial R) k := by
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton _)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, colourParticleBasis,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator]

theorem colourBasis_right_singleton (k : ℕ) :
    (colourParticleBasis R).ExteriorAlgebra {toLex (Sum.inr k)} =
      TwoColour.right (LaurentPolynomial R) k := by
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton _)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, colourParticleBasis,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator]

theorem sourceBound_left_monomial (k : ℕ) (a : ℤ) (c : R) (e : ℤ)
    (he : -a ≤ e ∧ e ≤ 2 * (k : ℤ) + 1 - a) :
    SourceBound R a
      ((LaurentPolynomial.C c * LaurentPolynomial.T e) • TwoColour.left (LaurentPolynomial R) k) := by
  rw [← colourBasis_left_singleton]
  constructor
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) 1 leftGrade (-a)
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, leftGrade, ofLex_toLex, one_mul]
    omega
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) (-1) rightGrade a
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, rightGrade, ofLex_toLex, zero_add]
    omega

theorem sourceBound_right_monomial (k : ℕ) (a : ℤ) (c : R) (e : ℤ)
    (he : -(2 * (k : ℤ) + 1) - a ≤ e ∧ e ≤ -a) :
    SourceBound R a
      ((LaurentPolynomial.C c * LaurentPolynomial.T e) • TwoColour.right (LaurentPolynomial R) k) := by
  rw [← colourBasis_right_singleton]
  constructor
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) 1 leftGrade (-a)
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, leftGrade, ofLex_toLex, zero_add, one_mul]
    exact he.2
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) (-1) rightGrade a
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, rightGrade, ofLex_toLex]
    omega

theorem sourceBound_left (k : ℕ) : SourceBound R 0 (TwoColour.left (LaurentPolynomial R) k) := by
  simpa using sourceBound_left_monomial R k 0 1 0 (by omega)

theorem sourceBound_right (k : ℕ) : SourceBound R 0 (TwoColour.right (LaurentPolynomial R) k) := by
  simpa using sourceBound_right_monomial R k 0 1 0 (by omega)

theorem sourceBound_kernel (L : ℕ) : SourceBound R 0 (TwoColour.kernel (LaurentPolynomial R) L) := by
  induction L with
  | zero => simpa using sourceBound_one R
  | succ L ih =>
    rw [TwoColour.kernel_succ]
    have hp : SourceBound R 0
        (TwoColour.left (LaurentPolynomial R) L * TwoColour.right (LaurentPolynomial R) L) := by
      simpa only [zero_add] using sourceBound_mul R (sourceBound_left R L) (sourceBound_right R L)
    simpa only [zero_add, TwoColour.factor] using
      sourceBound_mul R (sourceBound_add R (sourceBound_one R) hp) ih

theorem sourceBound_scaledSymbol (L m : ℕ) :
    SourceBound R (2 * (m : ℤ) + 1) (scaledSymbol R L m) := by
  unfold scaledSymbol
  rw [TwoColour.createVector_left, TwoColour.createVector_right]
  apply sourceBound_add R
  · apply sourceBound_sum R Finset.univ _ (2 * (m : ℤ) + 1)
    intro k hk
    exact sourceBound_left_monomial R k (2 * (m : ℤ) + 1) _ _ (by omega)
  · apply sourceBound_sum R Finset.univ _ (2 * (m : ℤ) + 1)
    intro k hk
    exact sourceBound_right_monomial R k (2 * (m : ℤ) + 1) _ _ (by omega)

theorem sourceBound_unscaledSymbol (L m : ℕ) : SourceBound R 0 (unscaledSymbol R L m) := by
  unfold unscaledSymbol
  rw [TwoColour.createVector_left, TwoColour.createVector_right]
  apply sourceBound_add R
  · apply sourceBound_sum R Finset.univ _ 0
    intro k hk
    simpa using sourceBound_left_monomial R k 0 (positiveCoefficient m k : R) 0 (by omega)
  · apply sourceBound_sum R Finset.univ _ 0
    intro k hk
    simpa using sourceBound_right_monomial R k 0 (negativeCoefficient m k : R) 0 (by omega)

theorem sourceBound_sourceSymbol (L : ℕ) (i : ℕ ⊕ ℕ) :
    SourceBound R (sourceWeight i) (sourceSymbol R L i) := by
  cases i with
  | inl m => exact sourceBound_scaledSymbol R L m
  | inr m => exact sourceBound_unscaledSymbol R L m

theorem sourceBound_product (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    SourceBound R (A.map sourceWeight).sum (A.map (sourceSymbol R L)).prod := by
  induction A with
  | nil => simpa using sourceBound_one R
  | cons a A ih =>
    simpa only [List.map_cons, List.sum_cons, List.prod_cons] using
      sourceBound_mul R (sourceBound_sourceSymbol R L a) ih

theorem sourceBound_remainder (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    SourceBound R (A.map sourceWeight).sum
      ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L) := by
  simpa only [add_zero] using
    sourceBound_mul R (sourceBound_product R L A) (sourceBound_kernel R L)

theorem colour_images_disjoint (I J : Finset ℕ) :
    Disjoint (I.image fun i => toLex (Sum.inl i : ℕ ⊕ ℕ))
      (J.image fun j => toLex (Sum.inr j : ℕ ⊕ ℕ)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx'
  have h := congrArg ofLex he
  cases h

theorem exteriorWeight_left_colourIndex (I J : Finset ℕ) :
    exteriorWeight leftGrade (colourIndex I J) = (doubledEnergy I : ℤ) := by
  have hL : Function.Injective (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inl.inj (congrArg ofLex h)
  have hR : Function.Injective (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inr.inj (congrArg ofLex h)
  unfold exteriorWeight colourIndex
  rw [Finset.sum_union (colour_images_disjoint I J),
    Finset.sum_image (fun _ _ _ _ h => hL h), Finset.sum_image (fun _ _ _ _ h => hR h)]
  simp only [leftGrade, ofLex_toLex, Finset.sum_const_zero, add_zero,
    doubledEnergy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Nat.cast_one]

theorem exteriorWeight_right_colourIndex (I J : Finset ℕ) :
    exteriorWeight rightGrade (colourIndex I J) = (doubledEnergy J : ℤ) := by
  have hL : Function.Injective (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inl.inj (congrArg ofLex h)
  have hR : Function.Injective (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inr.inj (congrArg ofLex h)
  unfold exteriorWeight colourIndex
  rw [Finset.sum_union (colour_images_disjoint I J),
    Finset.sum_image (fun _ _ _ _ h => hL h), Finset.sum_image (fun _ _ _ _ h => hR h)]
  simp only [rightGrade, ofLex_toLex, Finset.sum_const_zero, zero_add,
    doubledEnergy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Nat.cast_one]

theorem remainder_coefficient_bounds (L : ℕ) (A : List (ℕ ⊕ ℕ)) (I J : Finset ℕ) :
    UpperBound R
      ((colourBasis (LaurentPolynomial R)).repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J))
      ((doubledEnergy I : ℤ) - (A.map sourceWeight).sum) ∧
    LowerBound R
      ((colourBasis (LaurentPolynomial R)).repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J))
      (-(doubledEnergy J : ℤ) - (A.map sourceWeight).sum) := by
  have h := sourceBound_remainder R L A
  constructor
  · intro n hn
    have hn' : n ∈ ((colourParticleBasis R).ExteriorAlgebra.repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J)).coeff.support := hn
    have he := h.1 (colourIndex I J) n hn'
    rw [exteriorWeight_left_colourIndex] at he
    simpa only [one_mul, sub_eq_add_neg] using he
  · intro n hn
    have hn' : n ∈ ((colourParticleBasis R).ExteriorAlgebra.repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J)).coeff.support := hn
    have he := h.2 (colourIndex I J) n hn'
    rw [exteriorWeight_right_colourIndex] at he
    omega

theorem normal_remainder_kernel (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    Fock.normalList (LaurentPolynomial R)
        (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
        (TwoColour.kernel (LaurentPolynomial R) L) =
      (A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L := by
  rw [TwoColour.normalList_kernel]
  congr 1
  unfold TwoColour.colouredProduct
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  cases i <;> rfl

theorem normal_remainder_coefficient_bounds (L : ℕ) (A : List (ℕ ⊕ ℕ)) (I J : Finset ℕ) :
    let p := (colourBasis (LaurentPolynomial R)).repr
      (Fock.normalList (LaurentPolynomial R)
        (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
        (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J)
    UpperBound R p ((doubledEnergy I : ℤ) - (A.map sourceWeight).sum) ∧
      LowerBound R p (-(doubledEnergy J : ℤ) - (A.map sourceWeight).sum) := by
  dsimp only
  rw [normal_remainder_kernel]
  exact remainder_coefficient_bounds R L A I J

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelScaling
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem dilationBy_colour_generator (ω : (ℕ ⊕ₗ ℕ) → ℤ) (i : ℕ ⊕ₗ ℕ) :
    dilationBy R ω (ExteriorAlgebra.ι R (colourParticles R i)) =
      LaurentPolynomial.T (R := R) (ω i) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) := by
  simp only [dilationBy, ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, dilationParticleBy, Module.Basis.constr_basis, map_smul]

theorem dilationBy_colour_word (ω : (ℕ ⊕ₗ ℕ) → ℤ) (A : List (ℕ ⊕ₗ ℕ)) :
    dilationBy R ω (A.map fun i => ExteriorAlgebra.ι R (colourParticles R i)).prod =
      LaurentPolynomial.T (R := R) (A.map ω).sum •
        (A.map fun i => ExteriorAlgebra.ι (LaurentPolynomial R)
          (colourParticles (LaurentPolynomial R) i)).prod := by
  induction A with
  | nil => simp
  | cons i A ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      dilationBy_colour_generator, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, LaurentPolynomial.T_add]
    congr 1
    ring

theorem dilationBy_colourBasis (ω : (ℕ ⊕ₗ ℕ) → ℤ) (I : Finset (ℕ ⊕ₗ ℕ)) :
    dilationBy R ω (colourBasis R I) =
      LaurentPolynomial.T (R := R) (exteriorWeight ω I) •
        colourBasis (LaurentPolynomial R) I := by
  change dilationBy R ω ((colourParticles R).ExteriorAlgebra I) =
    LaurentPolynomial.T (R := R) (exteriorWeight ω I) •
      (colourParticles (LaurentPolynomial R)).ExteriorAlgebra I
  rw [Fock.exteriorBasis_eq_sorted_prod R,
    Fock.exteriorBasis_eq_sorted_prod (LaurentPolynomial R), dilationBy_colour_word]
  have hs : exteriorWeight ω I = (I.sort.map ω).sum := by
    simpa only [exteriorWeight, Finset.sort_toFinset] using
      List.sum_toFinset ω (I.sort_nodup (· ≤ ·))
  rw [← hs]

theorem dilationBy_coefficient (ω : (ℕ ⊕ₗ ℕ) → ℤ) (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) *
        LaurentPolynomial.T (R := R) (exteriorWeight ω I) := by
  let f : Fock R →ₗ[R] LaurentPolynomial R :=
    (Finsupp.lapply I).comp
      (((colourBasis (LaurentPolynomial R)).repr.toLinearMap.restrictScalars R).comp
        (dilationBy R ω).toLinearMap)
  let g : Fock R →ₗ[R] LaurentPolynomial R :=
    (LinearMap.mulRight R (LaurentPolynomial.T (R := R) (exteriorWeight ω I))).comp
      ((Algebra.linearMap R (LaurentPolynomial R)).comp ((colourBasis R).coord I))
  have hfg : f = g := by
    apply (colourBasis R).ext
    intro J
    change (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω (colourBasis R J)) I =
      algebraMap R (LaurentPolynomial R) ((colourBasis R).repr (colourBasis R J) I) *
        LaurentPolynomial.T (R := R) (exteriorWeight ω I)
    rw [dilationBy_colourBasis]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, smul_eq_mul]
    by_cases hJI : J = I
    · subst J
      simp
    · simp [hJI]
  have he := LinearMap.congr_fun hfg x
  change (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω x) I =
    algebraMap R (LaurentPolynomial R) ((colourBasis R).repr x I) *
      LaurentPolynomial.T (R := R) (exteriorWeight ω I) at he
  simpa only [LaurentPolynomial.C_eq_algebraMap] using he

theorem dilation_colour_generator (i : ℕ ⊕ₗ ℕ) :
    dilation R (ExteriorAlgebra.ι R (colourParticles R i)) =
      LaurentPolynomial.T (R := R) (balanceGrade i) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) :=
  dilationBy_colour_generator R balanceGrade i

theorem dilation_coefficient (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (dilation R x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) *
        LaurentPolynomial.T (R := R) (exteriorWeight balanceGrade I) :=
  dilationBy_coefficient R balanceGrade x I

theorem shifted_dilation_generator (i : ℕ ⊕ₗ ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) •
        dilation R (c • ExteriorAlgebra.ι R (colourParticles R i)) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i - a)) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) := by
  rw [map_smul, dilation_colour_generator]
  have htower (u : LaurentPolynomial R) (z : Fock (LaurentPolynomial R)) :
      c • (u • z) = (LaurentPolynomial.C c * u) • z := by
    have hc : c • u = LaurentPolynomial.C c * u := by
      rw [Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap]
    calc
      _ = (c • u) • z := (smul_assoc c u z).symm
      _ = _ := by rw [hc]
  rw [htower, smul_smul]
  have hs : LaurentPolynomial.T (R := R) (-a) *
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i)) =
      LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i - a) := by
    calc
      _ = LaurentPolynomial.C c *
          (LaurentPolynomial.T (R := R) (-a) * LaurentPolynomial.T (R := R) (balanceGrade i)) := by ring
      _ = _ := by rw [← LaurentPolynomial.T_add]; congr 2; omega
  rw [hs]

theorem shifted_dilation_left (k : ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) • dilation R (c • TwoColour.left R k) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (2 * (k : ℤ) + 1 - a)) •
        TwoColour.left (LaurentPolynomial R) k := by
  simpa [colourParticles, balanceGrade, leftGrade, rightGrade,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator] using
      shifted_dilation_generator R (toLex (Sum.inl k)) a c

theorem shifted_dilation_right (k : ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) • dilation R (c • TwoColour.right R k) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (-(2 * (k : ℤ) + 1) - a)) •
        TwoColour.right (LaurentPolynomial R) k := by
  simpa [colourParticles, balanceGrade, leftGrade, rightGrade,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator] using
      shifted_dilation_generator R (toLex (Sum.inr k)) a c

theorem dilation_left (k : ℕ) :
    dilation R (TwoColour.left R k) =
      LaurentPolynomial.T (R := R) (2 * (k : ℤ) + 1) • TwoColour.left (LaurentPolynomial R) k := by
  simpa using shifted_dilation_left R k 0 1

theorem dilation_right (k : ℕ) :
    dilation R (TwoColour.right R k) =
      LaurentPolynomial.T (R := R) (-(2 * (k : ℤ) + 1)) • TwoColour.right (LaurentPolynomial R) k := by
  simpa using shifted_dilation_right R k 0 1

theorem dilation_kernel (L : ℕ) :
    dilation R (TwoColour.kernel R L) = TwoColour.kernel (LaurentPolynomial R) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [TwoColour.kernel_succ, map_mul, ih, TwoColour.kernel_succ]
    congr 1
    simp only [TwoColour.factor, map_add, map_one, map_mul, dilation_left, dilation_right,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add,
      add_neg_cancel, neg_add_cancel, LaurentPolynomial.T_zero, one_smul]

theorem scaledSymbol_eq_dilation (L m : ℕ) :
    scaledSymbol R L m = LaurentPolynomial.T (R := R) (-(2 * (m : ℤ) + 1)) •
      dilation R (plainSymbol R L m) := by
  unfold scaledSymbol plainSymbol
  simp only [TwoColour.createVector_left, TwoColour.createVector_right,
    map_add, map_sum, smul_add, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have he : 2 * ((k : ℤ) - m) = 2 * (k : ℤ) + 1 - (2 * (m : ℤ) + 1) := by ring
    simpa only [scaledPositive, he] using
      (shifted_dilation_left R k (2 * (m : ℤ) + 1) (positiveCoefficient m k : R)).symm
  · apply Finset.sum_congr rfl
    intro k hk
    have he : -2 * ((k : ℤ) + m + 1) = -(2 * (k : ℤ) + 1) - (2 * (m : ℤ) + 1) := by ring
    simpa only [scaledNegative, he] using
      (shifted_dilation_right R k (2 * (m : ℤ) + 1) (negativeCoefficient m k : R)).symm

theorem scaledProduct_eq_dilation (L : ℕ) (A : List ℕ) :
    (A.map (scaledSymbol R L)).prod = LaurentPolynomial.T (R := R) (-wordWeight A) •
      dilation R (A.map (plainSymbol R L)).prod := by
  induction A with
  | nil => simp [wordWeight]
  | cons m A ih =>
    simp only [List.map_cons, List.prod_cons, scaledSymbol_eq_dilation, ih, map_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add,
      wordWeight_cons]
    congr 2
    ring

theorem scaledKernelWord_eq_dilation (L : ℕ) (A : List ℕ) :
    (A.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L =
      LaurentPolynomial.T (R := R) (-wordWeight A) •
        dilation R ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L) := by
  rw [scaledProduct_eq_dilation, smul_mul_assoc, map_mul, dilation_kernel]

theorem balanceGrade_colourIndex (I J : Finset ℕ) :
    exteriorWeight balanceGrade (colourIndex I J) =
      (doubledEnergy I : ℤ) - (doubledEnergy J : ℤ) := by
  simp only [exteriorWeight, balanceGrade, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (exteriorWeight_left_colourIndex I J)
    (exteriorWeight_right_colourIndex I J)

theorem scaledKernelWord_coefficient (L : ℕ) (A : List ℕ) (I J : Finset ℕ) :
    (colourBasis (LaurentPolynomial R)).repr
        ((A.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J) =
      LaurentPolynomial.C
          ((colourBasis R).repr ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L)
            (colourIndex I J)) *
        LaurentPolynomial.T (R := R) ((doubledEnergy I : ℤ) - doubledEnergy J - wordWeight A) := by
  rw [scaledKernelWord_eq_dilation, map_smul, Finsupp.smul_apply, smul_eq_mul,
    dilation_coefficient, balanceGrade_colourIndex]
  calc
    _ = LaurentPolynomial.C _ *
        (LaurentPolynomial.T (R := R) (-wordWeight A) *
          LaurentPolynomial.T (R := R) ((doubledEnergy I : ℤ) - doubledEnergy J)) := by ring
    _ = _ := by rw [← LaurentPolynomial.T_add]; congr 2; omega

theorem constantEmbedding_coefficient (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (constantEmbedding R x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) := by
  simpa only [exteriorWeight, Finset.sum_const_zero, LaurentPolynomial.T_zero, mul_one] using
    dilationBy_coefficient R (fun _ => 0) x I

theorem constantEmbedding_left (k : ℕ) :
    constantEmbedding R (TwoColour.left R k) = TwoColour.left (LaurentPolynomial R) k := by
  simpa [colourParticles, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator] using
      dilationBy_colour_generator R (fun _ => 0) (toLex (Sum.inl k))

theorem constantEmbedding_right (k : ℕ) :
    constantEmbedding R (TwoColour.right R k) = TwoColour.right (LaurentPolynomial R) k := by
  simpa [colourParticles, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator] using
      dilationBy_colour_generator R (fun _ => 0) (toLex (Sum.inr k))

theorem constantEmbedding_kernel (L : ℕ) :
    constantEmbedding R (TwoColour.kernel R L) = TwoColour.kernel (LaurentPolynomial R) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [TwoColour.kernel_succ, map_mul, ih, TwoColour.kernel_succ]
    simp only [TwoColour.factor, map_add, map_one, map_mul,
      constantEmbedding_left, constantEmbedding_right]

theorem constantEmbedding_plainSymbol (L m : ℕ) :
    constantEmbedding R (plainSymbol R L m) = unscaledSymbol R L m := by
  have hc (c : R) (z : Fock (LaurentPolynomial R)) :
      LaurentPolynomial.C c • z = c • z := by
    simpa only [LaurentPolynomial.C_eq_algebraMap] using
      IsScalarTower.algebraMap_smul (LaurentPolynomial R) c z
  simp only [plainSymbol, unscaledSymbol, TwoColour.createVector_left,
    TwoColour.createVector_right, map_add, map_sum, map_smul,
    constantEmbedding_left, constantEmbedding_right, hc]

theorem constantKernelWord_coefficient (L : ℕ) (A : List ℕ) (I J : Finset ℕ) :
    (colourBasis (LaurentPolynomial R)).repr
        ((A.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J) =
      LaurentPolynomial.C
        ((colourBasis R).repr ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L)
          (colourIndex I J)) := by
  have he : (A.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L =
      constantEmbedding R ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L) := by
    simp only [map_mul, map_list_prod, List.map_map, Function.comp_def,
      constantEmbedding_plainSymbol, constantEmbedding_kernel]
  rw [he, constantEmbedding_coefficient]

theorem plainProduct_kernel (L : ℕ) (A : Index L) :
    kernel R L (Pi.single A 1) =
      (A.val.sort.map (plainSymbol R L)).prod * TwoColour.kernel R L := by
  rw [kernel, realize_single, one_smul, substitution_basis]
  congr 1
  unfold TwoColour.colouredProduct sourceWord
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  rfl

theorem wordWeight_eq_natSum (A : List ℕ) :
    wordWeight A = ((A.map fun m : ℕ => 2 * m + 1).sum : ℤ) := by
  induction A with
  | nil => simp [wordWeight]
  | cons m A ih =>
    simp only [wordWeight_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ih]

theorem wordWeight_sort (I : Finset ℕ) : wordWeight I.sort = (doubledEnergy I : ℤ) := by
  rw [wordWeight_eq_natSum]
  apply congrArg (fun n : ℕ => (n : ℤ))
  simpa only [Finset.sort_toFinset, doubledEnergy] using
    (List.sum_toFinset (fun m : ℕ => 2 * m + 1) (I.sort_nodup (· ≤ ·))).symm

theorem scaledMatrix_eq_monomial (L : ℕ) (A I J : Index L) :
    scaledMatrix R L A I J =
      LaurentPolynomial.C (matrix R L (Pi.single A 1) I J) *
        LaurentPolynomial.T (R := R)
          ((doubledEnergy I.val : ℤ) - doubledEnergy J.val - doubledEnergy A.val) := by
  rw [scaledMatrix, scaledKernelWord_coefficient, wordWeight_sort, ← plainProduct_kernel]
  simp only [matrix, map_mul, map_intCast, mul_assoc]

theorem unscaledMatrix_eq_constant (L : ℕ) (A I J : Index L) :
    (dualSign J.val : LaurentPolynomial R) *
        (colourBasis (LaurentPolynomial R)).repr
          ((A.val.sort.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
          (colourIndex I.val J.val) =
      LaurentPolynomial.C (matrix R L (Pi.single A 1) I J) := by
  rw [constantKernelWord_coefficient, ← plainProduct_kernel]
  simp only [matrix, map_mul, map_intCast]

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_MatchingResidue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Lemmata.FockCircuits.Matching

section ExteriorBaseChange

variable (R M A : Type*) [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]

theorem exteriorBaseChange_symm_apply (a : A) (m : M) :
    (exteriorBaseChange R M A).symm (ExteriorAlgebra.ι A (a ⊗ₜ[R] m)) =
      a ⊗ₜ[R] ExteriorAlgebra.ι R m := by
  exact exteriorBaseChangeHom_ι R M A a m

end ExteriorBaseChange

variable (R : Type*) [CommRing R]

theorem poleSelector_monomial (s c : R) (d j : ℕ) :
    poleSelector R s d (Polynomial.monomial j c) =
      if j ≤ d then s ^ (d - j) * c else 0 := by
  classical
  simp [poleSelector, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
    Finset.mem_range, Nat.lt_succ_iff, smul_eq_mul]

variable {α : Type*}

theorem sourceNormalMap_word (x : α → OneParticle R × OneParticle R) (A : List α) :
    sourceNormalMap R x (word R (fun i => Finsupp.single i 1) A) =
      Fock.normalList R (A.map x) := by
  change Fock.normalSymbol R
    (ExteriorAlgebra.map (Finsupp.linearCombination R x)
      (word R (fun i => Finsupp.single i 1) A)) = _
  have he : ExteriorAlgebra.map (Finsupp.linearCombination R x)
      (word R (fun i => Finsupp.single i 1) A) =
      ((A.map x).map (ExteriorAlgebra.ι R)).prod := by
    unfold word
    simp only [map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul]
  rw [he, Fock.normalSymbol_word]

theorem baseChange_generator (i : α) :
    (exteriorBaseChange R (α →₀ R) (Polynomial R)).symm
        (ExteriorAlgebra.ι (Polynomial R) (extendedSource R i)) =
      (1 : Polynomial R) ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single i 1) := by
  simpa only [extendedSource] using
    exteriorBaseChange_symm_apply R (α →₀ R) (Polynomial R)
      (1 : Polynomial R) (Finsupp.single i 1)

theorem baseChange_word (A : List α) :
    (exteriorBaseChange R (α →₀ R) (Polynomial R)).symm
        (word (Polynomial R) (extendedSource R) A) =
      (1 : Polynomial R) ⊗ₜ[R] word R (fun i => Finsupp.single i 1) A := by
  induction A with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons a A ih =>
    rw [word_cons, map_mul, baseChange_generator, ih,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, word_cons]

theorem residueMap_smul_word (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (p : Polynomial R) (A : List α) :
    residueMap R s d x (p • word (Polynomial R) (extendedSource R) A) =
      poleSelector R s d p • Fock.normalList R (A.map x) := by
  unfold residueMap
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgEquiv.toLinearMap_apply, map_smul, baseChange_word,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul,
    sourceNormalMap_word]
  rfl

theorem commonForm_isAlt (γ : ℕ → ℕ → R) : (commonForm R γ).IsAlt :=
  alternatingPart_isAlt (Polynomial R) _

theorem commonForm_apply (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) :
    commonForm R γ (extendedSource R i) (extendedSource R j) =
      Polynomial.monomial (crossPole i j) (crossGamma R γ i j) := by
  simp only [commonForm, alternatingPart_apply, sourceForm_apply]
  cases i <;> cases j <;>
    simp [forwardPolynomial, crossGamma, crossPole, Nat.add_comm]

theorem prod_monomials {β : Type*} (P : List β) (p : β → ℕ) (c : β → R) :
    (P.map fun x => Polynomial.monomial (p x) (c x)).prod =
      Polynomial.monomial (P.map p).sum (P.map c).prod := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih,
      Polynomial.monomial_mul_monomial]

theorem coefficient_monomial (γ : α → α → R) (p : α → α → ℕ) (t : Term α) :
    coefficient (Polynomial R) (fun i j => Polynomial.monomial (p i j) (γ i j)) t =
      Polynomial.monomial (t.pairs.map fun q => p q.1 q.2).sum (coefficient R γ t) := by
  have hs : (t.sign : Polynomial R) = Polynomial.C (t.sign : R) := by simp
  unfold coefficient
  rw [hs, prod_monomials, ← Polynomial.monomial_zero_left,
    Polynomial.monomial_mul_monomial, zero_add]

theorem selected_coefficient (s : R) (d : ℕ) (γ : α → α → R)
    (p : α → α → ℕ) (t : Term α) :
    poleSelector R s d
        (coefficient (Polynomial R) (fun i j => Polynomial.monomial (p i j) (γ i j)) t) =
      if (t.pairs.map fun q => p q.1 q.2).sum ≤ d then
        s ^ (d - (t.pairs.map fun q => p q.1 q.2).sum) * coefficient R γ t else 0 := by
  rw [coefficient_monomial, poleSelector_monomial]

theorem residueMap_exteriorEvaluate (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (κ : α → α → Polynomial R)
    (T : List (Term α)) :
    residueMap R s d x (exteriorEvaluate (Polynomial R) κ (extendedSource R) T) =
      (T.map fun t => poleSelector R s d (coefficient (Polynomial R) κ t) •
        Fock.normalList R (t.remaining.map x)).sum := by
  simp only [exteriorEvaluate, map_list_sum, List.map_map, Function.comp_def,
    residueMap_smul_word]

theorem residueMap_selectedEvaluate (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (γ : α → α → R) (p : α → α → ℕ)
    (T : List (Term α)) :
    residueMap R s d x
        (exteriorEvaluate (Polynomial R)
          (fun i j => Polynomial.monomial (p i j) (γ i j)) (extendedSource R) T) =
      selectedEvaluate R s d γ p x T := by
  rw [residueMap_exteriorEvaluate]
  simp only [selectedEvaluate, selected_coefficient]

theorem selected_matching_exchange (s : R) (d : ℕ) (γ : ℕ → ℕ → R)
    (x : (ℕ ⊕ ℕ) → OneParticle R × OneParticle R) (A C : List ℕ) :
    selectedEvaluate R s d (crossGamma R γ) crossPole x
        (terms (A.map Sum.inl) (C.map Sum.inr)) =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        selectedEvaluate R s d (crossGamma R γ) crossPole x
          (terms (C.map Sum.inr) (A.map Sum.inl)) := by
  have hAA : ∀ a ∈ A.map Sum.inl, ∀ b ∈ A.map Sum.inl,
      commonForm R γ (extendedSource R a) (extendedSource R b) = 0 := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [commonForm_apply]
    simp [crossGamma]
  have hCC : ∀ a ∈ C.map Sum.inr, ∀ b ∈ C.map Sum.inr,
      commonForm R γ (extendedSource R a) (extendedSource R b) = 0 := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [commonForm_apply]
    simp [crossGamma]
  have he := exterior_matching_exchange (Polynomial R) (commonForm R γ)
    (commonForm_isAlt R γ) (extendedSource R) (A.map Sum.inl) (C.map Sum.inr) hAA hCC
  have h := congrArg (residueMap R s d x) he
  simpa only [commonForm_apply, residueMap_selectedEvaluate, List.length_map,
    Units.smul_def, map_zsmul] using h

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_PartitionAnalysis
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.mark_apply _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators Topology

namespace Lemmata.FockCircuits

open Filter MeasureTheory Set

theorem fermionLog_pos (x : ℝ) : 0 < fermionLog x := by
  apply Real.log_pos
  linarith [Real.exp_pos (-x)]

theorem fermionLog_nonneg (x : ℝ) : 0 ≤ fermionLog x := (fermionLog_pos x).le

theorem fermionLog_le_exp (x : ℝ) : fermionLog x ≤ Real.exp (-x) := by
  have h := Real.log_le_sub_one_of_pos
    (by linarith [Real.exp_pos (-x)] : 0 < 1 + Real.exp (-x))
  dsimp [fermionLog]
  linarith

theorem fermionLog_antitone : Antitone fermionLog := by
  intro x y hxy
  apply Real.log_le_log (by linarith [Real.exp_pos (-y)])
  linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]

theorem continuous_fermionLog : Continuous fermionLog := by
  unfold fermionLog
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log
    (fun x => by
      simp only [Pi.add_apply, Function.comp_apply]
      linarith [Real.exp_pos (-x)])

private theorem summable_odd_exp (t : ℝ) (ht : 0 < t) :
    Summable fun i : ℕ => Real.exp (-t * (2 * i + 1 : ℕ)) := by
  have hg := summable_geometric_of_lt_one (Real.exp_nonneg (-2 * t))
    (Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0))
  apply (hg.mul_left (Real.exp (-t))).congr
  intro i
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem finite_exp_product (t : ℝ) (I : Finset ℕ) :
    (∏ i ∈ I, Real.exp (-t * (2 * i + 1 : ℕ))) =
      Real.exp (-t * doubledEnergy I) := by
  rw [← Real.exp_sum]
  congr 1
  simp [doubledEnergy, Finset.mul_sum]

theorem summable_partition_states (t : ℝ) (ht : 0 < t) :
    Summable fun I : Finset ℕ => Real.exp (-t * doubledEnergy I) := by
  apply (summable_finsetProd_of_summable_nonneg
    (fun i : ℕ => Real.exp_nonneg (-t * (2 * i + 1 : ℕ)))
    (summable_odd_exp t ht)).congr
  exact finite_exp_product t

private theorem partition_energy_fiber_sum (k : ℕ) (t : ℝ) :
    (∑' I : doubledEnergy ⁻¹' {k}, Real.exp (-t * doubledEnergy I.val)) =
      (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
  have hset : doubledEnergy ⁻¹' {k} = (partitionSlice k : Set (Finset ℕ)) := by
    ext I
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_coe, mem_partitionSlice]
  rw [hset]
  calc
    (∑' I : (partitionSlice k : Set (Finset ℕ)), Real.exp (-t * doubledEnergy I.val)) =
        ∑ I ∈ partitionSlice k, Real.exp (-t * doubledEnergy I) :=
      Finset.tsum_subtype' (partitionSlice k)
        (fun I : Finset ℕ => Real.exp (-t * doubledEnergy I))
    _ = ∑ _I ∈ partitionSlice k, Real.exp (-t * (k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [mem_partitionSlice.mp hI]
    _ = (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, partitionDimension]

theorem summable_partition_laplace (t : ℝ) (ht : 0 < t) :
    Summable fun k : ℕ => (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
  have h := (summable_partition_states t ht).hasSum.tsum_fiberwise doubledEnergy
  exact (h.congr_fun (fun k => (partition_energy_fiber_sum k t).symm)).summable

theorem log_partition_laplace (t : ℝ) (ht : 0 < t) :
    Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t) =
      ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) := by
  have hprod := summable_finsetProd_of_summable_nonneg
    (fun i : ℕ => Real.exp_nonneg (-t * (2 * i + 1 : ℕ))) (summable_odd_exp t ht)
  have hgroup := (summable_partition_states t ht).hasSum.tsum_fiberwise doubledEnergy
  have hgroup' := hgroup.congr_fun (fun k => (partition_energy_fiber_sum k t).symm)
  have heuler : (∏' i : ℕ, (1 + Real.exp (-t * (2 * i + 1 : ℕ)))) =
      ∑' I : Finset ℕ, Real.exp (-t * doubledEnergy I) := by
    rw [tprod_one_add hprod]
    exact tsum_congr (finite_exp_product t)
  have hlogs := Real.summable_log_one_add_of_summable (summable_odd_exp t ht)
  have hlogproduct := Real.rexp_tsum_eq_tprod
    (fun i : ℕ => by linarith [Real.exp_pos (-t * (2 * i + 1 : ℕ))]) hlogs
  have hseries : laplaceSeries (fun k => (partitionDimension k : ℝ)) t =
      Real.exp (∑' i : ℕ, Real.log (1 + Real.exp (-t * (2 * i + 1 : ℕ)))) := by
    exact hgroup'.tsum_eq.trans (heuler.symm.trans hlogproduct.symm)
  rw [hseries, Real.log_exp]
  apply tsum_congr
  intro i
  simp only [fermionLog, neg_mul]

theorem integrableOn_fermionLog : IntegrableOn fermionLog (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
    continuous_fermionLog.aestronglyMeasurable.restrict
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fermionLog_nonneg x)]
    exact fermionLog_le_exp x

theorem fermionIntegral_pos : 0 < fermionIntegral := by
  apply (integral_pos_iff_support_of_nonneg fermionLog_nonneg integrableOn_fermionLog).mpr
  have hs : Function.support fermionLog = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    change fermionLog x ≠ 0
    exact (fermionLog_pos x).ne'
  rw [hs]
  simp

theorem fermionLog_sum_bounds (t : ℝ) (ht : 0 < t) :
    fermionIntegral / (2 * t) - fermionLog 0 ≤
        ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) ∧
      (∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ))) ≤
        fermionIntegral / (2 * t) + fermionLog 0 := by
  let f : ℝ → ℝ := fun x => fermionLog ((2 * t) * x)
  have h2t : 0 < 2 * t := by positivity
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact fermionLog_antitone (mul_le_mul_of_nonneg_left hxy h2t.le)
  have hint : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff fermionLog 0 h2t).mpr
    simpa only [mul_zero] using integrableOn_fermionLog
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x _ => fermionLog_nonneg _
  have hsum : Summable fun i : ℕ => f (i : ℝ) :=
    hanti.summable_of_integrableOn_Ioi_zero hint hnonneg
  have hsum_shift : Summable fun i : ℕ => f ((i + 1 : ℕ) : ℝ) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum_odd : Summable fun i : ℕ => fermionLog (t * (2 * i + 1 : ℕ)) := by
    simpa only [fermionLog, neg_mul] using
      Real.summable_log_one_add_of_summable (summable_odd_exp t ht)
  have hInt : (∫ x in Ioi (0 : ℝ), f x) = fermionIntegral / (2 * t) := by
    simpa only [f, mul_zero, zero_mul, smul_eq_mul, fermionIntegral, div_eq_mul_inv, mul_comm]
      using integral_comp_mul_left_Ioi fermionLog 0 h2t
  have hupper := hanti.tsum_le_integral hint hnonneg
  have hlower := hanti.integral_le_tsum hsum hnonneg
  rw [hInt] at hupper hlower
  have hOddUpper : (∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ))) ≤
      ∑' i : ℕ, f (i : ℝ) := by
    apply hsum_odd.tsum_le_tsum _ hsum
    intro i
    apply fermionLog_antitone
    push_cast
    nlinarith
  have hOddLower : (∑' i : ℕ, f ((i + 1 : ℕ) : ℝ)) ≤
      ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) := by
    apply hsum_shift.tsum_le_tsum _ hsum_odd
    intro i
    apply fermionLog_antitone
    push_cast
    nlinarith
  have hshift := hsum.tsum_eq_zero_add
  have hf0 : f 0 = fermionLog 0 := by simp only [f, mul_zero]
  rw [hf0] at hupper
  simp only [Nat.cast_zero, hf0] at hshift
  constructor <;> linarith

theorem partition_laplace_log_error (t : ℝ) (ht : 0 < t) :
    |t * Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t) -
      fermionIntegral / 2| ≤ t * Real.log 2 := by
  obtain ⟨hlower, hupper⟩ := fermionLog_sum_bounds t ht
  have hlog : fermionLog 0 = Real.log 2 := by norm_num [fermionLog]
  rw [hlog] at hlower hupper
  have hlo := mul_le_mul_of_nonneg_left hlower ht.le
  have hhi := mul_le_mul_of_nonneg_left hupper ht.le
  have hInt : t * (fermionIntegral / (2 * t)) = fermionIntegral / 2 := by
    field_simp [ht.ne']
  rw [mul_sub, hInt] at hlo
  rw [mul_add, hInt] at hhi
  rw [log_partition_laplace t ht]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem partition_laplace_log_tendsto :
    Tendsto (fun t : ℝ =>
      t * Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t))
      (𝓝[>] 0) (𝓝 (fermionIntegral / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun t : ℝ => t * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const (Real.log 2)
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hzero
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Real.norm_eq_abs] using partition_laplace_log_error t ht

theorem partition_cumulative_log_tendsto :
    Tendsto (fun H : ℕ =>
      Real.log (cumulativeWeight (fun k => (partitionDimension k : ℝ)) H) /
        Real.sqrt (H : ℝ)) atTop (𝓝 (2 * Real.sqrt (fermionIntegral / 2))) := by
  have hI : 0 < fermionIntegral / 2 := div_pos fermionIntegral_pos (by norm_num)
  apply log_cumulativeWeight_tendsto (fun k => (partitionDimension k : ℝ))
    (Real.sqrt (fermionIntegral / 2)) (fun k => Nat.cast_nonneg _) (by simp)
    (Real.sqrt_pos.mpr hI) summable_partition_laplace
  simpa only [Real.sq_sqrt hI.le] using partition_laplace_log_tendsto

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_SignedKernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

theorem orientPair_pole (p : SourceIndex × SourceIndex) :
    (orientPair p).1 + (orientPair p).2 + 1 = derivative p.1 + derivative p.2 + 1 := by
  rcases p with ⟨i, j⟩
  cases i <;> cases j <;> simp [orientPair, derivative, Nat.add_comm]

theorem orientPair_left (p : SourceIndex × SourceIndex) (hp : IsCrossPair p) :
    2 * (orientPair p).1 + 1 = leftSourceWeight p.1 + leftSourceWeight p.2 := by
  rcases hp with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
    simp [orientPair, derivative, leftSourceWeight]

theorem orientPair_right (p : SourceIndex × SourceIndex) (hp : IsCrossPair p) :
    2 * (orientPair p).2 + 1 = rightSourceWeight p.1 + rightSourceWeight p.2 := by
  rcases hp with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
    simp [orientPair, derivative, rightSourceWeight]

theorem orientedPairs_pole (t : Matching.Term SourceIndex) :
    poleSum (orientedPairs t) = Matching.pole derivative t := by
  simp only [poleSum, orientedPairs, Matching.pole, List.map_map, Function.comp_def,
    orientPair_pole]

theorem orientedPairs_left (t : Matching.Term SourceIndex)
    (ht : ∀ p ∈ t.pairs, IsCrossPair p) :
    pairedLeftWeight (orientedPairs t) =
      (t.pairs.map fun p => leftSourceWeight p.1 + leftSourceWeight p.2).sum := by
  simp only [pairedLeftWeight, orientedPairs, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p hp => orientPair_left p (ht p hp)

theorem orientedPairs_right (t : Matching.Term SourceIndex)
    (ht : ∀ p ∈ t.pairs, IsCrossPair p) :
    pairedRightWeight (orientedPairs t) =
      (t.pairs.map fun p => rightSourceWeight p.1 + rightSourceWeight p.2).sum := by
  simp only [pairedRightWeight, orientedPairs, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p hp => orientPair_right p (ht p hp)

theorem forward_pairs_cross {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    ∀ p ∈ t.pairs, IsCrossPair p := by
  intro p hp
  have hs := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, he⟩ := List.mem_map.mp hs.1
  obtain ⟨n, hn, hf⟩ := List.mem_map.mp hs.2
  left
  refine ⟨m, n, ?_⟩
  exact Prod.ext he.symm hf.symm

theorem reverse_pairs_cross {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    ∀ p ∈ t.pairs, IsCrossPair p := by
  intro p hp
  have hs := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, he⟩ := List.mem_map.mp hs.1
  obtain ⟨m, hm, hf⟩ := List.mem_map.mp hs.2
  right
  refine ⟨m, n, ?_⟩
  exact Prod.ext he.symm hf.symm

theorem forward_left_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map leftSourceWeight).sum + pairedLeftWeight (orientedPairs t) = sourceEnergy A := by
  have h := Matching.term_weight_conservation leftSourceWeight ht
  rw [← orientedPairs_left t (forward_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, leftSourceWeight] using h

theorem forward_right_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map rightSourceWeight).sum + pairedRightWeight (orientedPairs t) = sourceEnergy B := by
  have h := Matching.term_weight_conservation rightSourceWeight ht
  rw [← orientedPairs_right t (forward_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, rightSourceWeight] using h

theorem reverse_left_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map leftSourceWeight).sum + pairedLeftWeight (orientedPairs t) = sourceEnergy A := by
  have h := Matching.term_weight_conservation leftSourceWeight ht
  rw [← orientedPairs_left t (reverse_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, leftSourceWeight] using h

theorem reverse_right_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map rightSourceWeight).sum + pairedRightWeight (orientedPairs t) = sourceEnergy B := by
  have h := Matching.term_weight_conservation rightSourceWeight ht
  rw [← orientedPairs_right t (reverse_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, rightSourceWeight] using h

theorem sourceWeight_sum (A : List SourceIndex) :
    (A.map sourceWeight).sum = ((A.map leftSourceWeight).sum : ℤ) := by
  induction A with
  | nil => simp
  | cons i A ih =>
    cases i <;> simp [sourceWeight, leftSourceWeight, ih, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one]

theorem forward_unmatched_weight {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map sourceWeight).sum =
      ((sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ) : ℤ) := by
  rw [sourceWeight_sum]
  have h := forward_left_conservation ht
  have he : (t.remaining.map leftSourceWeight).sum =
      sourceEnergy A - pairedLeftWeight (orientedPairs t) := by omega
  rw [he]

theorem reverse_unmatched_weight {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map sourceWeight).sum =
      ((sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ) : ℤ) := by
  rw [sourceWeight_sum]
  have h := reverse_left_conservation ht
  have he : (t.remaining.map leftSourceWeight).sum =
      sourceEnergy A - pairedLeftWeight (orientedPairs t) := by omega
  rw [he]

theorem sourceEnergy_mod_two (A : List ℕ) : sourceEnergy A % 2 = A.length % 2 := by
  induction A with
  | nil => simp
  | cons m A ih =>
    rw [sourceEnergy_cons, List.length_cons]
    omega

theorem weight_derivative_left (A : List ℕ) :
    Matching.weight derivative (A.map Sum.inl) = sourceEnergy A := by
  simp [Matching.weight, sourceEnergy, List.map_map, Function.comp_def, derivative]

theorem weight_derivative_right (A : List ℕ) :
    Matching.weight derivative (A.map Sum.inr) = sourceEnergy A := by
  simp [Matching.weight, sourceEnergy, List.map_map, Function.comp_def, derivative]

theorem forward_partial_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hne : t.remaining ≠ []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) ≤ d := by
  have hparity : Even ((A.map (Sum.inl : ℕ → SourceIndex)).length +
      (B.map (Sum.inr : ℕ → SourceIndex)).length) := by
    rw [Nat.even_iff]
    simp only [List.length_map]
    have hA := sourceEnergy_mod_two A
    have hB := sourceEnergy_mod_two B
    omega
  have h := Matching.incomplete_pole_bound derivative ht hparity hne
  rw [weight_derivative_left, weight_derivative_right, ← orientedPairs_pole] at h
  omega

theorem reverse_partial_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hne : t.remaining ≠ []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) ≤ d := by
  have hparity : Even ((B.map (Sum.inr : ℕ → SourceIndex)).length +
      (A.map (Sum.inl : ℕ → SourceIndex)).length) := by
    rw [Nat.even_iff]
    simp only [List.length_map]
    have hA := sourceEnergy_mod_two A
    have hB := sourceEnergy_mod_two B
    omega
  have h := Matching.incomplete_pole_bound derivative ht hparity hne
  rw [weight_derivative_right, weight_derivative_left, ← orientedPairs_pole] at h
  omega

theorem forward_full_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hempty : t.remaining = []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) = d + 1 := by
  have h := Matching.term_energy derivative ht
  rw [hempty, Matching.weight_nil, weight_derivative_left, weight_derivative_right,
    ← orientedPairs_pole] at h
  omega

theorem reverse_full_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hempty : t.remaining = []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) = d + 1 := by
  have h := Matching.term_energy derivative ht
  rw [hempty, Matching.weight_nil, weight_derivative_right, weight_derivative_left,
    ← orientedPairs_pole] at h
  omega

variable (R : Type*) [CommRing R]

theorem forward_partial_coefficient_bounds (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J) :
    UpperBound R (normalCoefficient R L t.remaining I J)
        ((doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) ∧
      LowerBound R (normalCoefficient R L t.remaining I J)
        (-(doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) := by
  have h := normal_remainder_coefficient_bounds R L t.remaining I J
  dsimp only at h
  rw [forward_unmatched_weight ht, ← hIJ] at h
  exact h

theorem reverse_partial_coefficient_bounds (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J) :
    UpperBound R (normalCoefficient R L t.remaining I J)
        ((doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) ∧
      LowerBound R (normalCoefficient R L t.remaining I J)
        (-(doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) := by
  have h := normal_remainder_coefficient_bounds R L t.remaining I J
  dsimp only at h
  rw [reverse_unmatched_weight ht, ← hIJ] at h
  exact h

theorem coordinateDual_leftVectors (L : ℕ) (a b : Fin L → R) :
    Fock.coordinateDual R (TwoColour.leftVector R L a) (TwoColour.leftVector R L b) =
      ∑ i, a i * b i := by
  change Fock.coordinateDual R (∑ i : Fin L, a i • Finsupp.single (2 * (i : ℕ)) (1 : R))
    (TwoColour.leftVector R L b) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fock.coordinateDual_single, one_mul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← leftParticle_finiteVector, leftParticle_even, finiteVector_apply]

theorem normalSource_forward (L m n : ℕ) :
    Fock.coordinateDual (LaurentPolynomial R) (normalSource R L (Sum.inl m)).2
        (normalSource R L (Sum.inr n)).1 = forwardTail R 0 L m n := by
  rw [normalSource, normalSource, coordinateDual_leftVectors]
  change (∑ k : Fin L, scaledNegative R m k *
      LaurentPolynomial.C (positiveCoefficient n k : R)) = forwardTail R 0 L m n
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => scaledNegative R m k * LaurentPolynomial.C (positiveCoefficient n k : R)) L]
  simp only [forwardTail, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledNegative, forwardMonomial, Int.cast_mul, map_mul]
  ring

theorem normalSource_reverse (L m n : ℕ) :
    Fock.coordinateDual (LaurentPolynomial R) (normalSource R L (Sum.inr n)).2
        (normalSource R L (Sum.inl m)).1 = reverseTail R 0 L m n := by
  rw [normalSource, normalSource, coordinateDual_leftVectors]
  change (∑ k : Fin L, LaurentPolynomial.C (negativeCoefficient n k : R) *
      scaledPositive R m k) = reverseTail R 0 L m n
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => LaurentPolynomial.C (negativeCoefficient n k : R) * scaledPositive R m k) L]
  simp only [reverseTail, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledPositive, reverseMonomial, Int.cast_mul, map_mul]
  ring

theorem normalSource_list (L : ℕ) (A : List SourceIndex) :
    A.map (normalSource R L) =
      TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)) := by
  simp only [TwoColour.colouredList, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  rfl

theorem forward_matching_coefficient (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    Matching.coefficient (LaurentPolynomial R)
        (fun i j => Fock.coordinateDual (LaurentPolynomial R)
          (normalSource R L i).2 (normalSource R L j).1) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  simp only [Function.comp_apply]
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simpa [orientPair, derivative] using normalSource_forward R L m n

theorem reverse_matching_coefficient (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient (LaurentPolynomial R)
        (fun i j => Fock.coordinateDual (LaurentPolynomial R)
          (normalSource R L i).2 (normalSource R L j).1) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  simp only [Function.comp_apply]
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simpa [orientPair, derivative] using normalSource_reverse R L m n

theorem forward_term_replacement (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (hne : t.remaining ≠ [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
        ((orientedPairs t).map (pairConstant R)).prod *
        normalCoefficient R L t.remaining I J).coeff 0) := by
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  exact (cutoff_partial_replacements R L (doubledEnergy I) (sourceEnergy B)
    (sourceEnergy A) d (orientedPairs t) (forward_partial_pole ht hne d hdegree)
    (by omega) (by omega) (by omega) hw hcut _ hv.1 hv.2).1

theorem reverse_term_replacement (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (hne : t.remaining ≠ [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
        ((orientedPairs t).map fun p => -pairConstant R p).prod *
        normalCoefficient R L t.remaining I J).coeff 0) := by
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  exact (cutoff_partial_replacements R L (doubledEnergy I) (sourceEnergy B)
    (sourceEnergy A) d (orientedPairs t) (reverse_partial_pole ht hne d hdegree)
    (by omega) (by omega) (by omega) hw hcut _ hv.1 hv.2).2

theorem matrix_single_vacuum (L : ℕ) (A B : Index L) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      Fock.augmentation R
        (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R B.val)) := by
  rw [matrix_single_eq_normalList, one_mul, Fock.augmentation_eq_basis_empty]

theorem constantTerm_C_mul (c : R) (p : LaurentPolynomial R) :
    (LaurentPolynomial.C c * p).coeff 0 = c * p.coeff 0 := by
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add]

theorem normalCoefficient_nil (L : ℕ) (I J : Finset ℕ) :
    normalCoefficient R L [] I J =
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) := by
  simp only [normalCoefficient, List.map_nil, TwoColour.colouredList,
    Fock.normalList_nil, LinearMap.id_coe, id_eq, kernel_diagonal_coefficient]
  by_cases hIJ : I = J
  · subst J
    by_cases hI : I ⊆ Finset.range L <;> simp [hI]
  · simp [hIJ]

theorem full_forward_term_zero (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (hempty : t.remaining = [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) (I J : Finset ℕ) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        Matching.coefficient (LaurentPolynomial R)
          (fun i j => Fock.coordinateDual (LaurentPolynomial R)
            (normalSource R L i).2 (normalSource R L j).1) t *
        normalCoefficient R L t.remaining I J).coeff 0 = 0 := by
  rw [forward_matching_coefficient R L ht, hempty, normalCoefficient_nil]
  have hpoly : (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
      (LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod) *
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) =
      LaurentPolynomial.C
        ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod) := by
    rw [map_mul]
    ring
  rw [hpoly, constantTerm_C_mul,
    full_forward_constantTerm R L (orientedPairs t) d (forward_full_pole ht hempty d hdegree),
    mul_zero]

theorem full_reverse_term_value (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (hempty : t.remaining = [])
    (d : ℕ) (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        Matching.coefficient (LaurentPolynomial R)
          (fun i j => Fock.coordinateDual (LaurentPolynomial R)
            (normalSource R L i).2 (normalSource R L j).1) t *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((-1 : R) ^ d *
          ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod) := by
  have hleft := reverse_left_conservation ht
  have hP : ∀ p ∈ orientedPairs t, p.1 < L := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    omega
  rw [reverse_matching_coefficient R L ht, hempty, normalCoefficient_nil]
  have hpoly : (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
      (LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod) *
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) =
      LaurentPolynomial.C
        ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod) := by
    rw [map_mul]
    ring
  rw [hpoly, constantTerm_C_mul, full_reverse_constantTerm R L (orientedPairs t) d hP]

theorem kernelEntry_normalList (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    kernelEntry R L I J (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))) =
      normalCoefficient R L A I J := by
  change (colourBasis (LaurentPolynomial R)).repr
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J) = _
  rw [normalSource_list]
  rfl

theorem crossPole_sum (t : Matching.Term SourceIndex) :
    (t.pairs.map fun p => Matching.crossPole p.1 p.2).sum = poleSum (orientedPairs t) := by
  rw [orientedPairs_pole]
  rfl

theorem kernelEntry_selectedEvaluate (L d : ℕ) (T : List (Matching.Term SourceIndex))
    (I J : Finset ℕ) :
    kernelEntry R L I J
        (Matching.selectedEvaluate (LaurentPolynomial R)
          (LaurentPolynomial.T (R := R) 2 - 1) d
          (Matching.crossGamma (LaurentPolynomial R)
            (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R)))
          Matching.crossPole (normalSource R L) T) =
      (T.map fun t => commonTerm R L d t I J).sum := by
  simp only [Matching.selectedEvaluate, map_list_sum, List.map_map, Function.comp_def,
    map_smul, kernelEntry_normalList, crossPole_sum, commonTerm, smul_eq_mul]

theorem common_sum_exchange (L d : ℕ) (A B : List ℕ) (I J : Finset ℕ) :
    ((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
      fun t => commonTerm R L d t I J).sum =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => commonTerm R L d t I J).sum := by
  have h := Matching.selected_matching_exchange (LaurentPolynomial R)
    (LaurentPolynomial.T (R := R) 2 - 1) d
    (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))
    (normalSource R L) A B
  have he := congrArg (kernelEntry R L I J) h
  simpa only [Units.smul_def, map_zsmul, kernelEntry_selectedEvaluate] using he

theorem forward_common_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t =
      LaurentPolynomial.C (t.sign : R) * ((orientedPairs t).map (pairConstant R)).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp [Matching.crossGamma, orientPair, derivative, pairConstant]

theorem reverse_common_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => -pairConstant R p).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp [Matching.crossGamma, orientPair, derivative, pairConstant]

theorem constantTerm_weighted_C (c : R) (s p v : LaurentPolynomial R) :
    (s * (LaurentPolynomial.C c * p) * v).coeff 0 = c * (s * p * v).coeff 0 := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, constantTerm_C_mul]

theorem forward_term_constantTerm (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (actualTerm R L d t I J).coeff 0 = (commonTerm R L d t I J).coeff 0 := by
  classical
  by_cases hempty : t.remaining = []
  · have hp := forward_full_pole ht hempty d hdegree
    have hnot : ¬poleSum (orientedPairs t) ≤ d := by omega
    rw [actualTerm, full_forward_term_zero R L ht hempty d hdegree I J]
    simp only [commonTerm, hnot, ite_false, if_false, zero_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
  · have hp := forward_partial_pole ht hempty d hdegree
    rw [actualTerm, forward_matching_coefficient R L ht,
      constantTerm_weighted_C, commonTerm, if_pos hp,
      forward_common_coefficient R ht, constantTerm_weighted_C]
    rw [forward_term_replacement R L ht hempty d hdegree hw I J hIJ hcut]

theorem reverse_term_constantTerm (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (actualTerm R L d t I J).coeff 0 =
      (commonTerm R L d t I J).coeff 0 + reverseScalar R L d t I J := by
  classical
  by_cases hempty : t.remaining = []
  · have hp := reverse_full_pole ht hempty d hdegree
    have hnot : ¬poleSum (orientedPairs t) ≤ d := by omega
    rw [actualTerm, full_reverse_term_value R L ht hempty d hw I J hcut]
    simp only [commonTerm, hnot, ite_false, if_false, zero_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, reverseScalar, hempty, ite_true, if_true, zero_add]
  · have hp := reverse_partial_pole ht hempty d hdegree
    rw [actualTerm, reverse_matching_coefficient R L ht,
      constantTerm_weighted_C, commonTerm, if_pos hp,
      reverse_common_coefficient R ht, constantTerm_weighted_C,
      reverseScalar, if_neg hempty, add_zero]
    rw [reverse_term_replacement R L ht hempty d hdegree hw I J hIJ hcut]

theorem colourEntry_normalList (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    colourEntry R I J
        (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
          (TwoColour.kernel (LaurentPolynomial R) L)) = normalCoefficient R L A I J := by
  change kernelEntry R L I J
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))) = _
  exact kernelEntry_normalList R L A I J

theorem productPolynomial_eq_sum (L d : ℕ) (A B : List SourceIndex) (I J : Finset ℕ) :
    productPolynomial R L d A B I J =
      ((Matching.terms A B).map fun t => actualTerm R L d t I J).sum := by
  let wEntry : Fock (LaurentPolynomial R) →ₗ[LaurentPolynomial R] LaurentPolynomial R :=
    (LinearMap.mulLeft (LaurentPolynomial R) ((LaurentPolynomial.T (R := R) 2 - 1) ^ d)).comp
      (colourEntry R I J)
  change wEntry
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
        (TwoColour.kernel (LaurentPolynomial R) L))) = _
  rw [Matching.normalList_product]
  unfold Matching.evaluate
  rw [map_list_sum]
  simp only [List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have heta : t.remaining.map (fun a => ((normalSource R L a).1, (normalSource R L a).2)) =
      t.remaining.map (normalSource R L) := by
    apply List.map_congr_left
    intro a ha
    cases a <;> rfl
  rw [heta]
  simp only [wEntry, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    colourEntry_normalList, smul_eq_mul, actualTerm]
  ring

theorem constantTerm_list_sum (P : List (LaurentPolynomial R)) :
    P.sum.coeff 0 = (P.map fun p => p.coeff 0).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih, List.map_cons]

theorem forward_product_constantTerm (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 =
      (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
        fun t => commonTerm R L d t I J).sum).coeff 0 := by
  rw [productPolynomial_eq_sum, constantTerm_list_sum, constantTerm_list_sum]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact forward_term_constantTerm R L ht d hdegree hw I J hIJ hcut

theorem reverse_product_constantTerm (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => commonTerm R L d t I J).sum).coeff 0 +
      ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => reverseScalar R L d t I J).sum := by
  rw [productPolynomial_eq_sum, constantTerm_list_sum, constantTerm_list_sum]
  simp only [List.map_map, Function.comp_def]
  have he : ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
      fun t => (actualTerm R L d t I J).coeff 0).sum =
      ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => (commonTerm R L d t I J).coeff 0 + reverseScalar R L d t I J).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    exact reverse_term_constantTerm R L ht d hdegree hw I J hIJ hcut
  rw [he, List.sum_map_add]

theorem product_residue (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.length * B.length)) •
          (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      - (((-1 : ℤˣ) ^ (A.length * B.length)) •
        ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => reverseScalar R L d t I J).sum) := by
  have hc : (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
      fun t => commonTerm R L d t I J).sum).coeff 0 =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => commonTerm R L d t I J).sum).coeff 0 := by
    simpa only [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff 0) (common_sum_exchange R L d A B I J)
  rw [forward_product_constantTerm R L A B d hdegree hw I J hIJ hcut,
    reverse_product_constantTerm R L A B d hdegree hw I J hIJ hcut, hc, smul_add]
  abel

theorem augmentationEntry_normalList (A : List (OneParticle R × OneParticle R)) :
    augmentationEntry R (Fock.normalList R A) = if A = [] then 1 else 0 :=
  Fock.augmentation_normalList_one R A

theorem augmentationEntry_selected (D : ℕ) (γ : SourceIndex → SourceIndex → R)
    (x : SourceIndex → OneParticle R × OneParticle R) (T : List (Matching.Term SourceIndex))
    (hfull : ∀ t ∈ T, t.remaining = [] → poleSum (orientedPairs t) = D) :
    augmentationEntry R (Matching.selectedEvaluate R 0 D γ Matching.crossPole x T) =
      fullMatchingSum R γ T := by
  simp only [Matching.selectedEvaluate, fullMatchingSum, map_list_sum,
    List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [augmentationEntry_normalList]
  simp only [List.map_eq_nil_iff]
  by_cases he : t.remaining = []
  · have hp := hfull t ht he
    simp [crossPole_sum, hp, he, smul_eq_mul]
  · simp [he, smul_eq_mul]

theorem fullMatchingSum_exchange (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (A.map Sum.inl) (B.map Sum.inr)) =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
          (Matching.terms (B.map Sum.inr) (A.map Sum.inl)) := by
  let x : SourceIndex → OneParticle R × OneParticle R := fun _ => (0, 0)
  have h := Matching.selected_matching_exchange R 0 (d + 1)
    (fun m n => (Fock.contractionCoefficient m n : R)) x A B
  have he := congrArg (augmentationEntry R) h
  rw [Units.smul_def, map_zsmul,
    augmentationEntry_selected R (d + 1) _ x _
      (fun t ht hempty => forward_full_pole ht hempty d hdegree),
    augmentationEntry_selected R (d + 1) _ x _
      (fun t ht hempty => reverse_full_pole ht hempty d hdegree)] at he
  simpa only [Units.smul_def] using he

theorem finiteVector_single (L : ℕ) (i : Fin L) :
    finiteVector R L (Pi.single i (1 : R)) = Finsupp.single (i : ℕ) 1 := by
  classical
  simp [finiteVector, Pi.single_apply]

theorem vacuumSource_forward (L m n : ℕ) (hn : n < L) :
    Fock.coordinateDual R (vacuumSource R L (Sum.inl m)).2
        (vacuumSource R L (Sum.inr n)).1 = (Fock.contractionCoefficient m n : R) := by
  change Fock.coordinateDual R (finiteVector R L (fun k => (negativeCoefficient m k : R)))
    (Finsupp.single n 1) = _
  rw [← finiteVector_single R L ⟨n, hn⟩, coordinateDual_finiteVector]
  simp [Pi.single_apply, negativeCoefficient, Fock.contractionCoefficient, Nat.add_comm]

theorem vacuumSource_left_list (L : ℕ) (A : Index L) :
    ((A.val.sort.map Sum.inl).map (vacuumSource R L)) = plainList R L (sourceWord R L A) := by
  simp only [plainList, sourceWord, List.map_map, Function.comp_def, vacuumSource]

theorem vacuumSource_right_vacuum (L : ℕ) (B : Index L) :
    Fock.normalList R ((B.val.sort.map Sum.inr).map (vacuumSource R L)) 1 = Fock.basis R B.val := by
  rw [Fock.normalList_one, Fock.basis_eq_sorted_prod]
  simp only [List.map_map, Function.comp_def, vacuumSource, Fock.generator]
  rfl

theorem vacuum_matching_coefficient (L : ℕ) (A B : Index L) {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)) :
    Matching.coefficient R
        (fun i j => Fock.coordinateDual R (vacuumSource R L i).2 (vacuumSource R L j).1) t =
      Matching.coefficient R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R))) t := by
  unfold Matching.coefficient
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  have hnB : n ∈ B.val := by simpa only [Finset.mem_sort] using hn
  have hnL : n < L := Finset.mem_range.mp (Finset.mem_powerset.mp B.property hnB)
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp only [vacuumSource_forward R L m n hnL, Matching.crossGamma]

theorem matrix_single_vacuum_eq_fullMatchingSum (L : ℕ) (A B : Index L) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      fullMatchingSum R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)) := by
  rw [matrix_single_vacuum, ← vacuumSource_left_list, ← vacuumSource_right_vacuum]
  have h := Matching.full_matching_vacuum R
    (fun i => (vacuumSource R L i).1) (fun i => (vacuumSource R L i).2)
    (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
  change Fock.augmentation R
    (Fock.normalList R ((A.val.sort.map Sum.inl).map (vacuumSource R L))
      (Fock.normalList R ((B.val.sort.map Sum.inr).map (vacuumSource R L)) 1)) = _
  rw [h]
  unfold fullMatchingSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [vacuum_matching_coefficient R L A B ht]

theorem reverse_gamma_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R))) t =
      (t.sign : R) *
        ((orientedPairs t).map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  unfold Matching.coefficient
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp only [Matching.crossGamma, Function.comp_def, orientPair, derivative]

theorem neg_contraction_product (P : List (ℕ × ℕ)) :
    (P.map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod =
      (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod * (-1 : R) ^ poleSum P := by
  have hn : (P.map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod =
      (-1 : R) ^ P.length * (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
    simpa only [List.map_map, Function.comp_def, List.length_map] using
      List.prod_map_neg (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R))
  rw [hn]
  exact (contraction_product_reversal R P).symm

theorem reverse_fullMatchingSum (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (B.map Sum.inr) (A.map Sum.inl)) =
      (-1 : R) ^ (d + 1) * reverseFullSum R A B := by
  unfold fullMatchingSum reverseFullSum
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hempty : t.remaining = []
  · have hp := reverse_full_pole ht hempty d hdegree
    rw [if_pos hempty, if_pos hempty, reverse_gamma_coefficient R ht,
      neg_contraction_product, hp]
    ring
  · simp only [hempty, ite_false, if_false, mul_zero]

theorem reverseScalar_sum (L d : ℕ) (A B : List ℕ) (I J : Finset ℕ) :
    ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => reverseScalar R L d t I J).sum =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        ((-1 : R) ^ d * reverseFullSum R A B) := by
  unfold reverseScalar reverseFullSum
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hempty : t.remaining = []
  · simp only [hempty, ite_true, if_true]
    ring
  · simp only [hempty, ite_false, if_false, mul_zero]

theorem product_residue_scalar_lists (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.length * B.length)) •
          (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        fullMatchingSum R
          (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
          (Matching.terms (A.map Sum.inl) (B.map Sum.inr)) := by
  rw [product_residue R L A B d hdegree hw I J hIJ hcut,
    reverseScalar_sum, fullMatchingSum_exchange R A B d hdegree,
    reverse_fullMatchingSum R A B d hdegree]
  simp only [Units.smul_def, zsmul_eq_mul]
  rw [pow_succ]
  ring

theorem product_residue_scalar (L : ℕ) (A B : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B.val.sort ≤ 2 * L) :
    (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
          (productPolynomial R L d (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl) I J).coeff 0 =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  rw [matrix_single_vacuum_eq_fullMatchingSum]
  generalize ha : A.val.sort = a at hdegree hw ⊢
  generalize hb : B.val.sort = b at hdegree hw hcut ⊢
  exact product_residue_scalar_lists R L a b d hdegree hw I J hIJ hcut

theorem normalMatrix_mul {L : ℕ} (S T : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (normalMatrix R L S * normalMatrix R L T) I J =
      (Fock.basis R).repr
        (Fock.normalList R (plainList R L S)
          (Fock.normalList R (plainList R L T) (Fock.basis R J.val))) I.val := by
  classical
  rw [Matrix.mul_apply]
  simp only [normalMatrix]
  have hcomp := KernelRectangle.coefficientMatrix_comp_projection (Fock.basis R)
    (fun I : Index L => I.val) (Fock.normalList R (plainList R L T))
    (Fock.normalList R (plainList R L S)) I J
  have hfixed := finiteProjection_normalList R T (Fock.basis R J.val)
    (finiteProjection_basis R J.val (Finset.mem_powerset.mp J.property))
  change (Fock.basis R).repr (Fock.normalList R (plainList R L S)
    (finiteProjection R L (Fock.normalList R (plainList R L T) (Fock.basis R J.val)))) I.val = _ at hcomp
  rw [hfixed] at hcomp
  rw [hcomp]
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

theorem kernel_normalMatrix {L : ℕ} (S : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (dualSign J.val : R) * (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L))
        (colourIndex I.val J.val) = normalMatrix R L S I J := by
  rw [normalList_kernel_coefficient]
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
    simpa only [Int.cast_mul, Int.cast_one] using h
  change (dualSign J.val : R) * ((dualSign J.val : R) * _) = _
  rw [← mul_assoc, hs, one_mul]
  rfl

theorem normalLists_kernel_coefficient {L : ℕ}
    (S T : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S)
          (Fock.normalList R (TwoColour.colouredList R L T) (TwoColour.kernel R L)))
        (colourIndex I.val J.val) =
      (dualSign J.val : R) * (normalMatrix R L S * normalMatrix R L T) I J := by
  rw [normalList_kernel_coevaluation, normalMatrix_mul]
  simp only [map_sum, map_smul, normalList_leftInclusion_mul_right,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    leftInclusion_right_coefficient]
  simp [Finset.mem_powerset.mp J.property]

theorem normalMatrix_scaled {L : ℕ} (A I J : Index L) :
    normalMatrix (LaurentPolynomial R) L
        ((A.val.sort.map Sum.inl).map (sourceCoefficients R L)) I J =
      scaledMatrix R L A I J := by
  rw [← kernel_normalMatrix, normal_remainder_kernel]
  simp only [List.map_map, Function.comp_def, sourceSymbol, scaledMatrix]

theorem normalMatrix_unscaled {L : ℕ} (B I J : Index L) :
    normalMatrix (LaurentPolynomial R) L
        ((B.val.sort.map Sum.inr).map (sourceCoefficients R L)) I J =
      LaurentPolynomial.C (matrix R L (Pi.single B 1) I J) := by
  rw [← kernel_normalMatrix, normal_remainder_kernel]
  simpa only [List.map_map, Function.comp_def, sourceSymbol] using
    unscaledMatrix_eq_constant R L B I J

theorem sourceEnergy_sort (I : Finset ℕ) : sourceEnergy I.sort = doubledEnergy I := by
  simpa only [sourceEnergy, Matching.weight, doubledEnergy, id_eq, Finset.sort_toFinset] using
    (List.sum_toFinset (fun m : ℕ => 2 * m + 1) (I.sort_nodup (· ≤ ·))).symm

theorem productPolynomial_normalMatrix (L d : ℕ) (A B : List SourceIndex) (I J : Index L) :
    productPolynomial R L d A B I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (normalMatrix (LaurentPolynomial R) L (A.map (sourceCoefficients R L)) *
            normalMatrix (LaurentPolynomial R) L (B.map (sourceCoefficients R L))) I J) := by
  change (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (colourBasis (LaurentPolynomial R)).repr
      (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
        (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
          (TwoColour.kernel (LaurentPolynomial R) L))) (colourIndex I.val J.val) = _
  rw [normalSource_list, normalSource_list, normalLists_kernel_coefficient]
  ring

theorem forward_productPolynomial_matrix (L d : ℕ) (A B I J : Index L) :
    productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr) I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (scaledMatrix R L A * constantMatrix R L B) I J) := by
  rw [productPolynomial_normalMatrix]
  simp only [Matrix.mul_apply, normalMatrix_scaled, normalMatrix_unscaled, constantMatrix]

theorem reverse_productPolynomial_matrix (L d : ℕ) (A B I J : Index L) :
    productPolynomial R L d (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl) I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J) := by
  rw [productPolynomial_normalMatrix]
  simp only [Matrix.mul_apply, normalMatrix_scaled, normalMatrix_unscaled, constantMatrix]

theorem kernel_coefficient_identity {L : ℕ} (I J : Index L) :
    (dualSign J.val : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I.val J.val) =
      if I = J then 1 else 0 := by
  have h := kernel_normalMatrix R (L := L) [] I J
  simp only [TwoColour.colouredList, List.map_nil, Fock.normalList_nil,
    LinearMap.id_apply, normalMatrix, plainList, Module.Basis.repr_self_apply] at h
  have he : J.val = I.val ↔ I = J := by
    constructor
    · intro h
      exact Subtype.ext h.symm
    · intro h
      subst J
      rfl
  simpa only [he] using h

theorem weighted_matrix_residue (L : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val)
    (hcut : doubledEnergy I.val + sourceEnergy B.val.sort ≤ 2 * L) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0 -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0 =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0
  let ε : R := (dualSign J.val : R)
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  let k : R := (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I.val J.val)
  let l : R := matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B
  have h := product_residue_scalar R L A B d hdegree hw I.val J.val hIJ hcut
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) := by simp
  rw [hC, constantTerm_C_mul, constantTerm_C_mul] at h
  change ε * a - u • (ε * b) = k * l at h
  have he := congrArg (fun z : R => ε * z) h
  have hs : ε * ε = 1 := by
    simpa only [ε, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  have hk : ε * k = if I = J then 1 else 0 := kernel_coefficient_identity R I J
  change a - u • b = (if I = J then (1 : R) else 0) * l
  simp only [Units.smul_def, zsmul_eq_mul] at he ⊢
  have hleft : ε * (ε * a - (((u : ℤ) : R) * (ε * b))) =
      (ε * ε) * (a - ((u : ℤ) : R) * b) := by ring
  have hright : ε * (k * l) = (ε * k) * l := by ring
  rw [hleft, hs, one_mul, hright, hk] at he
  exact he

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_SpectralWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MetricKMedian.PCP.PortGraph.relabel_step _root_.OAI.MetricKMedian.PCP.PortGraph.square_step _root_.OAI.MetricKMedian.PCP.PortGraph.zigzag_step _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPSpectralWalk

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

section FiniteEnergy
variable {S T : Type} [Fintype S] [Fintype T]

theorem energy_nonneg (f : S → ℝ) : 0 ≤ energy f :=
  expect_nonneg (fun _ _ => sq_nonneg _)

theorem pairing_sq_le (f g : S → ℝ) : pairing f g ^ 2 ≤ energy f * energy g :=
  expect_mul_sq_le_sq_mul_sq _ _ _

theorem energy_center [Nonempty S] (f : S → ℝ) :
    energy (fun s => f s - 𝔼 t, f t) = energy f - (𝔼 t, f t)^2 := by
  unfold energy
  simp_rw [sub_sq]
  rw [expect_add_distrib, expect_sub_distrib]
  simp only [← expect_mul, ← mul_expect, Fintype.expect_const]
  ring

end FiniteEnergy

namespace PortGraph
variable {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
variable (G : PortGraph V D)

omit [Fintype V] in
theorem adjacency_const (a : ℝ) : G.adjacency (fun _ => a) = fun _ => a := by
  funext v
  exact Fintype.expect_const a

theorem adjacency_mean (f : V → ℝ) : (𝔼 v, G.adjacency f v) = 𝔼 v, f v := by
  change (𝔼 v, 𝔼 d, f (G.step v d)) = _
  rw [← expect_prod (fun p : V × D => f (G.step p.1 p.2))]
  have h := Fintype.expect_equiv G.rotate
    (fun p : V × D => f (G.step p.1 p.2)) (fun p : V × D => f p.1)
    (fun _ => rfl)
  rw [h, expect_prod]
  simp only [Fintype.expect_const]

omit [Nonempty D] in
theorem adjacency_selfAdjoint (f g : V → ℝ) :
    pairing f (G.adjacency g) = pairing (G.adjacency f) g := by
  unfold pairing adjacency
  simp_rw [mul_expect, expect_mul]
  rw [← expect_prod (fun p : V × D => f p.1 * g (G.step p.1 p.2)),
    ← expect_prod (fun p : V × D => f (G.step p.1 p.2) * g p.1)]
  apply Fintype.expect_equiv G.rotate
  intro p
  change f p.1 * g (G.step p.1 p.2) =
    f (G.step (G.step p.1 p.2) (G.back p.1 p.2)) * g (G.step p.1 p.2)
  rw [step_back]

theorem propagate_mean (n : ℕ) (f : V → ℝ) :
    (𝔼 v, G.propagate n f v) = 𝔼 v, f v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [propagate_succ, adjacency_mean, ih]

theorem propagate_contract {ρ : ℝ} (hG : G.Contracts ρ) (n : ℕ)
    (f : V → ℝ) (hf : (𝔼 v, f v) = 0) :
    energy (G.propagate n f) ≤ ρ^(2*n) * energy f := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      energy (G.propagate (n+1) f) ≤ ρ^2 * energy (G.propagate n f) :=
        hG _ ((G.propagate_mean n f).trans hf)
      _ ≤ ρ^2 * (ρ^(2*n) * energy f) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ρ^(2*(n+1)) * energy f := by rw [show 2*(n+1)=2+2*n by omega, pow_add]; ring

end PortGraph
end MetricKMedian.PCP

end Inline_PCPSpectralWalk

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Walsh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MetricKMedian.PCP.Walsh.cayley_step _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPWalsh

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace Walsh
lemma sign_add (b c : Bit) : sign (b+c)=sign b*sign c := by
  rcases bit_cases b with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;> simp [CharTwo.add_self_eq_zero, sign]

variable {I : Type} [Fintype I]
lemma character_comm (b x : BitVector I) : character b x=character x b := by
  unfold character dot
  simp_rw [mul_comm]
lemma character_add (b x y : BitVector I) : character b (x+y)=character b x*character b y := by
  unfold character
  rw [dot_add_right, sign_add]
lemma character_add_left (a b x : BitVector I) :
    character (a+b) x=character a x*character b x := by
  unfold character
  rw [dot_add_left,sign_add]

variable [DecidableEq I]

lemma orthogonal (a b : BitVector I) :
    (𝔼 x, character a x * character b x) = if a=b then 1 else 0 := by
  simp_rw [← character_add_left]
  rw [character_mean]
  congr 1
  rw [add_eq_zero_iff_eq_neg]
  have hb : -b=b := funext (fun i => CharTwo.neg_eq (b i))
  rw [hb]

lemma dual_orthogonal (x y : BitVector I) :
    (𝔼 b, character b x * character b y) = if x=y then 1 else 0 := by
  simp_rw [character_comm (x := x),character_comm (x := y)]
  exact orthogonal x y

lemma inversion (f : BitVector I → ℝ) (x : BitVector I) :
    (∑ b, coefficient f b * character b x) = f x := by
  classical
  unfold coefficient pairing
  simp_rw [expect_mul]
  rw [← expect_sum_comm]
  have he (y : BitVector I) :
      (∑ b, f y * character b y * character b x) =
        f y * ((Fintype.card (BitVector I):ℝ) * if y=x then 1 else 0) := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    congr 1
    have hh := dual_orthogonal y x
    rw [Fintype.expect_eq_sum_div_card] at hh
    have hn : (Fintype.card (BitVector I):ℝ) ≠ 0 := by positivity
    exact (div_eq_iff hn).mp hh |>.trans (mul_comm _ _)
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq' univ x (fun y => f y * (Fintype.card (BitVector I):ℝ))]
  simp only [mem_univ,ite_true, if_true]
  have hn : (Fintype.card (BitVector I):ℝ) ≠ 0 := by positivity
  exact mul_div_cancel_right₀ _ hn

theorem parseval (f : BitVector I → ℝ) : energy f=∑ b, coefficient f b ^ 2 := by
  unfold energy
  calc
    (𝔼 x, f x^2) = 𝔼 x, f x * ∑ b, coefficient f b * character b x := by
      apply expect_congr rfl
      intro x _
      rw [inversion]
      ring
    _ = ∑ b, 𝔼 x, coefficient f b * (f x * character b x) := by
      simp_rw [mul_sum, show ∀ x b, f x*(coefficient f b*character b x)=
        coefficient f b*(f x*character b x) by intros; ring]
      rw [expect_sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro b _
      rw [← mul_expect]
      change coefficient f b*coefficient f b=coefficient f b^2
      ring

end Walsh
end MetricKMedian.PCP

end Inline_PCPWalsh

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Cayley
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPCayley

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace Walsh
variable {I D : Type} [Fintype I] [DecidableEq I]

variable [Fintype D] [Nonempty D]

omit [DecidableEq I] [Nonempty D] in
lemma adjacency_character (g : D → BitVector I) (b : BitVector I) :
    (cayley g).adjacency (character b) = fun v => character b v * bias g b := by
  funext v
  unfold PortGraph.adjacency
  simp_rw [cayley_step,character_add]
  rw [← mul_expect]
  rfl

omit [Nonempty D] in
lemma coefficient_adjacency (g : D → BitVector I) (f : BitVector I → ℝ) (b : BitVector I) :
    coefficient ((cayley g).adjacency f) b=coefficient f b*bias g b := by
  unfold coefficient
  rw [← PortGraph.adjacency_selfAdjoint,adjacency_character]
  unfold pairing
  simp_rw [← mul_assoc]
  rw [← expect_mul]

omit [Nonempty D] in
theorem cayley_contracts (g : D → BitVector I) (ρ : ℝ)
    (hbias : ∀ b, b≠0 → |bias g b| ≤ ρ) : (cayley g).Contracts ρ := by
  intro f hf
  rw [parseval,parseval,mul_sum]
  apply sum_le_sum
  intro b _
  rw [coefficient_adjacency]
  by_cases hb : b=0
  · subst b
    rw [coefficient_zero,hf]
    simp
  · have h := hbias b hb
    have hr : 0 ≤ ρ := (abs_nonneg _).trans h
    have hs : bias g b ^ 2 ≤ ρ^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (bias g b)) h 2
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (coefficient f b))]

end Walsh
end MetricKMedian.PCP

end Inline_PCPCayley

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_GraphProducts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPGraphProducts

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace PortGraph
variable {V D S : Type}

variable [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

omit [Fintype V] [Nonempty V] [Nonempty D] in
lemma square_adjacency (G : PortGraph V D) (f : V → ℝ) :
    G.square.adjacency f=G.adjacency (G.adjacency f) := by
  funext v
  unfold adjacency
  simp_rw [square_step]
  exact expect_prod _

omit [Nonempty V] in
theorem square_contracts (G : PortGraph V D) {ρ : ℝ} (h : G.Contracts ρ) :
    G.square.Contracts (ρ^2) := by
  intro f hf
  rw [square_adjacency]
  have hh := G.propagate_contract h 2 f hf
  simpa only [propagate_succ,propagate_zero,show 2*2=4 by decide,← pow_mul] using hh

omit [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

variable [Fintype S] [Nonempty S]

omit [Nonempty S] in
lemma zigzag_adjacency (G : PortGraph V D) (H : PortGraph D S) (f : V × D → ℝ) :
    (G.zigzag H).adjacency f=cloud H (permute G (cloud H f)) := by
  funext p
  unfold adjacency cloud permute
  simp_rw [zigzag_step]
  rw [expect_prod]
  rfl

end PortGraph
end MetricKMedian.PCP

end Inline_PCPGraphProducts

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_L2
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPL2

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

section
variable {S : Type} [Fintype S]

lemma l2_nonneg (f : S → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _
lemma l2_sq (f : S → ℝ) : l2 f ^ 2=energy f := Real.sq_sqrt (energy_nonneg f)

lemma pairing_le_l2 (f g : S → ℝ) : pairing f g ≤ l2 f*l2 g := by
  have h := pairing_sq_le f g
  have hf := l2_sq f
  have hg := l2_sq g
  have hp := mul_nonneg (l2_nonneg f) (l2_nonneg g)
  rw [← hf,← hg,← mul_pow] at h
  nlinarith

lemma energy_add (f g : S → ℝ) :
    energy (fun x => f x+g x)=energy f+energy g+2*pairing f g := by
  unfold energy pairing
  have he (x : S) : (f x+g x)^2=f x^2+g x^2+2*(f x*g x) := by ring
  simp_rw [he]
  rw [expect_add_distrib,expect_add_distrib,← mul_expect]

lemma l2_add (f g : S → ℝ) : l2 (fun x => f x+g x) ≤ l2 f+l2 g := by
  have h := pairing_le_l2 f g
  have he := l2_sq (fun x => f x+g x)
  rw [energy_add,← l2_sq f,← l2_sq g] at he
  have hn := l2_nonneg (fun x => f x+g x)
  have hf := l2_nonneg f
  have hg := l2_nonneg g
  nlinarith

lemma l2_le_of_energy_le {a : ℝ} (ha : 0 ≤ a) (f g : S → ℝ)
    (h : energy f ≤ a^2*energy g) : l2 f ≤ a*l2 g := by
  rw [← l2_sq f,← l2_sq g,← mul_pow] at h
  have hp := mul_nonneg ha (l2_nonneg g)
  nlinarith [l2_nonneg f]

lemma l2_mono (f g : S → ℝ) (h : energy f ≤ energy g) : l2 f ≤ l2 g :=
  Real.sqrt_le_sqrt h

lemma mean_sq_le_energy [Nonempty S] (f : S → ℝ) : (𝔼 x, f x)^2 ≤ energy f := by
  have h := pairing_sq_le (fun _ : S => (1:ℝ)) f
  simpa [pairing,energy] using h

end

namespace PortGraph
variable {V D : Type} [Fintype V] [Fintype D]
variable (G : PortGraph V D)

lemma energy_adjacency_le [Nonempty D] (f : V → ℝ) : energy (G.adjacency f) ≤ energy f := by
  unfold energy
  calc
    (𝔼 v, G.adjacency f v^2) ≤ 𝔼 v, 𝔼 d, f (G.step v d)^2 :=
      expect_le_expect (fun v _ => mean_sq_le_energy (fun d => f (G.step v d)))
    _ = _ := G.adjacency_mean (fun v => f v^2)

lemma l2_contracts {ρ : ℝ} (hρ : 0 ≤ ρ) (hG : G.Contracts ρ) (f : V → ℝ)
    (hf : (𝔼 v, f v)=0) : l2 (G.adjacency f) ≤ ρ*l2 f :=
  l2_le_of_energy_le hρ _ _ (hG f hf)

end PortGraph
end MetricKMedian.PCP

end Inline_PCPL2

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Cloud
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPCloud

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace PortGraph
variable {V D S : Type} [Fintype V] [Fintype D] [Nonempty D]
  [Fintype S] [Nonempty S]

lemma lift_energy (f : V → ℝ) : energy (lift (D := D) f)=energy f := by
  unfold energy lift
  rw [expect_prod]
  simp only [Fintype.expect_const]

lemma lift_l2 (f : V → ℝ) : l2 (lift (D := D) f)=l2 f := by unfold l2; rw [lift_energy]

omit [Nonempty D] in
lemma average_mean (f : V × D → ℝ) : (𝔼 v, average f v) = 𝔼 p, f p :=
  (expect_prod f).symm

lemma average_energy (f : V × D → ℝ) : energy (average f) ≤ energy f := by
  unfold energy
  rw [expect_prod]
  apply expect_le_expect
  intro v _
  exact mean_sq_le_energy (fun d => f (v,d))

omit [Fintype V] in
lemma residual_mean (f : V × D → ℝ) (v : V) : (𝔼 d, residual f (v,d))=0 := by
  simp only [residual,lift,average]
  rw [expect_sub_distrib,Fintype.expect_const]
  ring

lemma residual_energy (f : V × D → ℝ) : energy (residual f)=energy f-energy (average f) := by
  unfold energy
  rw [expect_prod]
  have he (v : V) : (𝔼 d, residual f (v,d)^2)= (𝔼 d, f (v,d)^2)-(average f v)^2 :=
    energy_center (fun d => f (v,d))
  simp_rw [he]
  rw [expect_sub_distrib,← expect_prod (fun p : V × D => f p^2)]

lemma residual_energy_le (f : V × D → ℝ) : energy (residual f) ≤ energy f := by
  rw [residual_energy]
  linarith [energy_nonneg (average f)]

lemma average_l2 (f : V × D → ℝ) : l2 (average f) ≤ l2 f :=
  Real.sqrt_le_sqrt (average_energy f)
lemma residual_l2 (f : V × D → ℝ) : l2 (residual f) ≤ l2 f :=
  l2_mono _ _ (residual_energy_le f)

omit [Fintype V] [Nonempty D] in
lemma decompose (f : V × D → ℝ) : (fun p => lift (average f) p+residual f p)=f := by
  funext p
  unfold residual
  ring

omit [Fintype V] [Fintype D] [Nonempty D] [Nonempty S] in
lemma cloud_add (H : PortGraph D S) (f g : V × D → ℝ) :
    cloud H (fun p => f p+g p)=fun p => cloud H f p+cloud H g p := by
  funext p
  unfold cloud adjacency
  rw [expect_add_distrib]

omit [Fintype V] [Fintype D] [Nonempty D] in
lemma cloud_lift (H : PortGraph D S) (f : V → ℝ) : cloud H (lift f)=lift f := by
  funext p
  change (𝔼 _s : S, f p.1)=f p.1
  exact Fintype.expect_const _

omit [Fintype V] [Nonempty D] in
lemma cloud_decompose (H : PortGraph D S) (f : V × D → ℝ) :
    cloud H f=fun p => lift (average f) p+cloud H (residual f) p := by
  calc
    _ = cloud H (fun p => lift (average f) p+residual f p) := congrArg (cloud H) (decompose f).symm
    _ = _ := by rw [cloud_add,cloud_lift]

omit [Nonempty S] in
lemma cloud_residual_energy (H : PortGraph D S) {ρ : ℝ} (hH : H.Contracts ρ)
    (f : V × D → ℝ) : energy (cloud H (residual f)) ≤ ρ^2*energy (residual f) := by
  unfold energy
  rw [expect_prod,expect_prod,mul_expect]
  apply expect_le_expect
  intro v _
  exact hH (fun d => residual f (v,d)) (residual_mean f v)

omit [Nonempty S] in
lemma cloud_residual_l2 (H : PortGraph D S) {ρ : ℝ} (hρ : 0 ≤ ρ) (hH : H.Contracts ρ)
    (f : V × D → ℝ) : l2 (cloud H (residual f)) ≤ ρ*l2 (residual f) :=
  l2_le_of_energy_le hρ _ _ (cloud_residual_energy H hH f)

omit [Nonempty D] in
lemma cloud_energy_le (H : PortGraph D S) (f : V × D → ℝ) : energy (cloud H f) ≤ energy f := by
  unfold energy
  rw [expect_prod,expect_prod]
  apply expect_le_expect
  intro v _
  exact H.energy_adjacency_le (fun d => f (v,d))

omit [Nonempty D] in
lemma cloud_l2_le (H : PortGraph D S) (f : V × D → ℝ) : l2 (cloud H f) ≤ l2 f :=
  l2_mono _ _ (cloud_energy_le H f)

omit [Fintype V] [Fintype D] [Nonempty D] in
lemma permute_add (G : PortGraph V D) (f g : V × D → ℝ) :
    permute G (fun p => f p+g p)=fun p => permute G f p+permute G g p := rfl

omit [Nonempty D] in
lemma permute_energy (G : PortGraph V D) (f : V × D → ℝ) : energy (permute G f)=energy f := by
  unfold energy permute
  exact Fintype.expect_equiv G.rotate _ _ (fun _ => rfl)

omit [Nonempty D] in
lemma permute_l2 (G : PortGraph V D) (f : V × D → ℝ) : l2 (permute G f)=l2 f := by
  unfold l2
  rw [permute_energy]

omit [Fintype V] [Nonempty D] in
lemma average_permute_lift (G : PortGraph V D) (f : V → ℝ) :
    average (permute G (lift f))=G.adjacency f := rfl

end PortGraph
end MetricKMedian.PCP

end Inline_PCPCloud

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_GraphRelabel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPGraphRelabel

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

lemma energy_comp_equiv {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W) (f : W → ℝ) :
    energy (f ∘ e)=energy f := by
  unfold energy
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

namespace PortGraph
variable {V D W E : Type}

variable [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
  [Fintype W] [Nonempty W] [Fintype E] [Nonempty E]

omit [Fintype V] [Nonempty V] [Nonempty D] [Fintype W] [Nonempty W] [Nonempty E] in
lemma relabel_adjacency (G : PortGraph V D) (e : V ≃ W) (d : D ≃ E) (f : W → ℝ) :
    ((G.relabel e d).adjacency f) ∘ e=G.adjacency (f ∘ e) := by
  funext v
  unfold adjacency
  simp only [Function.comp_apply,relabel_step,Equiv.symm_apply_apply]
  exact (Fintype.expect_equiv d (fun s : D => f (e (G.step v s)))
    (fun s : E => f (e (G.step v (d.symm s)))) (by intro s; rw [Equiv.symm_apply_apply])).symm

omit [Nonempty V] [Nonempty D] [Nonempty W] [Nonempty E] in
theorem relabel_contracts (G : PortGraph V D) (e : V ≃ W) (d : D ≃ E) {ρ : ℝ}
    (hG : G.Contracts ρ) : (G.relabel e d).Contracts ρ := by
  intro f hf
  have hm : (𝔼 v, (f ∘ e) v)=0 :=
    (Fintype.expect_equiv e (f ∘ e) f (fun _ => rfl)).trans hf
  have h := hG (f ∘ e) hm
  rw [energy_comp_equiv e f] at h
  rw [← energy_comp_equiv e ((G.relabel e d).adjacency f),relabel_adjacency]
  exact h

end PortGraph
end MetricKMedian.PCP

end Inline_PCPGraphRelabel

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_SmallBias
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPSmallBias

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace Walsh
variable {I : Type} [Fintype I] [DecidableEq I]

theorem baseGraph_contracts : baseGraph.Contracts (1/10) :=
  cayley_contracts baseGenerators (1/10) (Classical.choose_spec exists_base_generators)

end Walsh
end MetricKMedian.PCP

end Inline_PCPSmallBias

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Zigzag
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MetricKMedian.PCP.PortGraph.relabel_step _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPZigzag

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace PortGraph
variable {V D S : Type} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
  [Fintype S] [Nonempty S]

omit [Fintype V] [Nonempty V] [Nonempty D] in
lemma zigzag_decomposition (G : PortGraph V D) (H : PortGraph D S) (f : V × D → ℝ) :
    (G.zigzag H).adjacency f = fun p =>
      lift (G.adjacency (average f)) p +
      cloud H (residual (permute G (lift (average f)))) p +
      cloud H (permute G (cloud H (residual f))) p := by
  rw [zigzag_adjacency,cloud_decompose H f,permute_add,cloud_add]
  rw [cloud_decompose H (permute G (lift (average f))),average_permute_lift]

omit [Nonempty V] in
theorem zigzag_contracts (G : PortGraph V D) (H : PortGraph D S) {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hG : G.Contracts ρ) (hH : H.Contracts σ) :
    (G.zigzag H).Contracts (ρ+2*σ) := by
  intro f hf
  have hfmean : (𝔼 v, average f v)=0 := (average_mean f).trans hf
  have hfirst : l2 (lift (D := D) (G.adjacency (average f))) ≤ ρ*l2 f := by
    rw [lift_l2]
    exact (G.l2_contracts hρ hG _ hfmean).trans (mul_le_mul_of_nonneg_left (average_l2 f) hρ)
  have havg : l2 (permute G (lift (average f))) ≤ l2 f := by
    rw [permute_l2,lift_l2]
    exact average_l2 f
  have hsecond : l2 (cloud H (residual (permute G (lift (average f))))) ≤ σ*l2 f :=
    (cloud_residual_l2 H hσ hH _).trans (mul_le_mul_of_nonneg_left
      ((residual_l2 _).trans havg) hσ)
  have hthird : l2 (cloud H (permute G (cloud H (residual f)))) ≤ σ*l2 f := by
    calc
      _ ≤ l2 (permute G (cloud H (residual f))) := cloud_l2_le H _
      _ = l2 (cloud H (residual f)) := permute_l2 G _
      _ ≤ σ*l2 (residual f) := cloud_residual_l2 H hσ hH f
      _ ≤ σ*l2 f := mul_le_mul_of_nonneg_left (residual_l2 f) hσ
  have hout : l2 ((G.zigzag H).adjacency f) ≤ (ρ+2*σ)*l2 f := by
    rw [zigzag_decomposition]
    have h1 := l2_add
      (fun p => lift (G.adjacency (average f)) p+
        cloud H (residual (permute G (lift (average f)))) p)
      (cloud H (permute G (cloud H (residual f))))
    have h2 := l2_add (lift (D := D) (G.adjacency (average f)))
      (cloud H (residual (permute G (lift (average f)))))
    linarith
  have hsq := pow_le_pow_left₀ (l2_nonneg ((G.zigzag H).adjacency f)) hout 2
  simpa only [mul_pow,l2_sq] using hsq

omit [Nonempty V] in
theorem square_zigzag_half (G : PortGraph V D) (H : PortGraph (D × D) S)
    (hG : G.Contracts (1/2)) (hH : H.Contracts (1/10)) :
    (G.square.zigzag H).Contracts (1/2) := by
  have h := zigzag_contracts G.square H (by positivity : (0:ℝ) ≤ (1/2)^2)
    (by norm_num : (0:ℝ) ≤ 1/10) (square_contracts G hG) hH
  intro f hf
  have hh := h f hf
  have hn := energy_nonneg f
  norm_num at hh
  nlinarith

end PortGraph
end MetricKMedian.PCP

end Inline_PCPZigzag

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_ExpanderFamily
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPExpanderFamily

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace ExpanderFamily

lemma growth_gt_one : 1 < growth := by norm_num [growth]

lemma base_contracts : base.Contracts (1/10) :=
  Walsh.baseGraph.relabel_contracts baseVertexEquiv (Equiv.refl SmallPort) Walsh.baseGraph_contracts

lemma graph_contracts : ∀ n, (graph n).Contracts (1/2) := by
  intro n
  induction n with
  | zero =>
    let : Subsingleton (Vertex 0) := inferInstanceAs (Subsingleton Unit)
    intro f hf
    have he : f=fun _ => 0 := by
      funext v
      have hc : (𝔼 w, f w)=f v := by
        have hh : f=fun _ => f v := funext (fun w => congrArg f (Subsingleton.elim w v))
        rw [hh,Fintype.expect_const]
      exact hc.symm.trans hf
    rw [he,PortGraph.adjacency_const]
    simp [energy]
  | succ n ih => exact PortGraph.square_zigzag_half (graph n) base ih base_contracts

lemma card_branch : Fintype.card Branch=growth := by
  simp only [Fintype.card_prod,Fintype.card_fin,growth]
  ring

lemma card_vertex (n : ℕ) : Fintype.card (Vertex n)=growth^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Vertex n × Branch)=growth^(n+1)
    rw [Fintype.card_prod,ih,card_branch,pow_succ]

lemma padding_lower (n : ℕ) : n+1 ≤ Fintype.card (Vertex (level n)) := by
  rw [card_vertex]
  exact Nat.le_of_lt (Nat.lt_pow_succ_log_self growth_gt_one (n+1))

lemma padding_upper (n : ℕ) : Fintype.card (Vertex (level n)) ≤ growth*(n+1) := by
  rw [card_vertex,level,pow_succ]
  have h := Nat.pow_log_le_self growth (Nat.succ_ne_zero n)
  exact (Nat.mul_le_mul_right growth h).trans_eq (Nat.mul_comm _ _)

end ExpanderFamily
end MetricKMedian.PCP

end Inline_PCPExpanderFamily

end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PortMatching
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching ports with prescribed transition counts

In the replacement construction of Section 5.3 of *VP and VNP differ over
every field*, vertex `v` gets `Q` ports. Its ports are indexed by a
destination `w` and an arc number in `Fin (a v w)`. Reversing an arc
keeps this number, so symmetry of the multiplicity matrix gives an
involution, with the ports for self-transitions fixed individually.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ℕ}

/-- A symmetric matrix of natural arc multiplicities with row sums `Q` is
realized by an involution on `Q` ports at each vertex. -/
theorem exists_portMatching (a : V → V → ℕ)
    (hsym : ∀ v w, a v w = a w v) (hrow : ∀ v, ∑ w, a v w = Q) :
    ∃ σ : Equiv.Perm (V × Fin Q), Function.Involutive σ ∧
      (∀ v w, (Finset.univ.filter (fun k : Fin Q ↦ (σ (v, k)).1 = w)).card = a v w) ∧
      (∀ p, (σ p).1 = p.1 → σ p = p) := by
  let label (v : V) : (Σ w, Fin (a v w)) ≃ Fin Q :=
    Fintype.equivFinOfCardEq (by simpa using hrow v)
  let reverse (p : V × Fin Q) : V × Fin Q :=
    let e := (label p.1).symm p.2
    (e.1, label e.1 ⟨p.1, Fin.cast (hsym p.1 e.1) e.2⟩)
  have edge (v w : V) (i : Fin (a v w)) :
      reverse (v, label v ⟨w, i⟩) = (w, label w ⟨v, Fin.cast (hsym v w) i⟩) := by
    exact congrArg (fun e : Σ u, Fin (a v u) ↦
      (e.1, label e.1 ⟨v, Fin.cast (hsym v e.1) e.2⟩)) ((label v).symm_apply_apply _)
  have hinv : Function.Involutive reverse := by
    rintro ⟨v, k⟩
    obtain ⟨⟨w, i⟩, rfl⟩ := (label v).surjective k
    simp [edge]
  let σ : Equiv.Perm (V × Fin Q) := ⟨reverse, reverse, hinv, hinv⟩
  refine ⟨σ, hinv, ?_, ?_⟩
  · intro v w
    rw [Finset.card_filter]
    calc
      _ = ∑ e : Σ u, Fin (a v u), if e.1 = w then 1 else 0 :=
        Fintype.sum_equiv (label v).symm _ _ (fun _ ↦ rfl)
      _ = ∑ u, if u = w then a v u else 0 := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : u = w <;> simp [h]
      _ = a v w := by simp
  · rintro ⟨v, k⟩
    obtain ⟨⟨w, i⟩, rfl⟩ := (label v).surjective k
    change (reverse _).1 = v → reverse _ = _
    rw [edge]
    intro h
    change w = v at h
    subst w
    rfl

variable {K : Type*} [Fintype K] [DecidableEq K]

omit [Fintype V] [Fintype K] in
theorem replacementArcs_symmetric (H : K → K → ℕ) (hs : ∀ i j, H i j = H j i)
    (σ : Equiv.Perm (V × K)) (hi : Function.Involutive σ) (h : ℕ) (p q : V × K) :
    replacementArcs H σ h p q = replacementArcs H σ h q p := by
  have hmatch : q = σ p ↔ p = σ q := ⟨fun e ↦ by rw [e, hi], fun e ↦ by rw [e, hi]⟩
  simp only [replacementArcs, hmatch, hs p.2 q.2, eq_comm (a := q.1) (b := p.1)]

/-- Each vertex in the replacement has the original degree `2 * h`. -/
theorem replacementArcs_degree (H : K → K → ℕ) (h : ℕ) (hrow : ∀ i, ∑ j, H i j = h)
    (σ : Equiv.Perm (V × K)) (p : V × K) : ∑ q, replacementArcs H σ h p q = 2 * h := by
  simp only [replacementArcs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, if_true, Nat.two_mul]
  congr 1
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ v, if v = p.1 then h else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = p.1 <;> simp [hv, hrow]
    _ = h := by simp

omit [Fintype V] in
theorem layerArcs_symmetric (G : V → V → ℕ) (hs : ∀ i j, G i j = G j i)
    (b : ℕ) (p q : V × Bool) : layerArcs G b p q = layerArcs G b q p := by
  obtain ⟨u, i⟩ := p
  obtain ⟨v, j⟩ := q
  cases i <;> cases j <;> simp [layerArcs, hs u v, eq_comm (a := v) (b := u)]

omit [Fintype V] in
theorem layerArcs_no_loops (G : V → V → ℕ) (b : ℕ) (p : V × Bool) : layerArcs G b p p = 0 := by
  cases p with
  | mk v i => cases i <;> rfl

theorem layerArcs_degree (G : V → V → ℕ) (b : ℕ) (hrow : ∀ u, ∑ v, G u v = b)
    (p : V × Bool) : ∑ q, layerArcs G b p q = 2 * b := by
  rw [Fintype.sum_prod_type]
  simp [layerArcs, Finset.sum_add_distrib, hrow, Nat.two_mul]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RegularArcGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loop-free regular multigraphs represented by paired arcs

Theorem 5.1 counts the oriented arcs of a multigraph, with equal
multiplicities in both directions. Each vertex has one arc per port.
Reversal pairs the arcs at opposite ends of each undirected edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

namespace RegularArcGraph

variable {V : Type*} {b : ℕ} (G : RegularArcGraph V b)

/-- Group the sum of any arc cost by its ordered pair of endpoints. -/
theorem sum_cost [Fintype V] [DecidableEq V] (c : V → V → ℝ) :
    (∑ p : V × Fin b, c p.1 (G.reverse p).1) = ∑ u, ∑ v, (G.multiplicity u v : ℝ) * c u v := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  have term (v : V) : (G.multiplicity u v : ℝ) * c u v =
      ∑ k : Fin b, if (G.reverse (u, k)).1 = v then c u v else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, multiplicity]
  simp_rw [term]
  rw [Finset.sum_comm]
  simp

end RegularArcGraph

/-- Realize a symmetric zero-diagonal matrix with constant row sum by a regular graph. -/
theorem exists_regularArcGraph {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}
    (M : V → V → ℕ) (hsym : ∀ u v, M u v = M v u) (hrow : ∀ u, ∑ v, M u v = b)
    (hdiag : ∀ u, M u u = 0) :
    ∃ G : RegularArcGraph V b, ∀ u v, G.multiplicity u v = M u v := by
  obtain ⟨σ, hσ, hcount, _⟩ := exists_portMatching M hsym hrow
  refine ⟨⟨σ, hσ, ?_⟩, hcount⟩
  rintro ⟨u, k⟩ hk
  have hempty : (Finset.univ.filter (fun l : Fin b ↦ (σ (u, l)).1 = u)) = ∅ := by
    apply Finset.card_eq_zero.mp
    exact (hcount u u).trans (hdiag u)
  have hmem : k ∈ Finset.univ.filter (fun l : Fin b ↦ (σ (u, l)).1 = u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  simp only [hempty, Finset.notMem_empty] at hmem

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireTensor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_diagonal_fin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_diagonal_zero _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multipartite tensors and local restrictions

Finite coefficient arrays implement the restriction preorder of Section 2 of
*VP and VNP differ over every field*. Each party has its own finite basis. A
local restriction independently applies one matrix at each party. The ordinary
sum of arrays in the same bases differs from the direct sum, which uses separate
local coordinate blocks at every party.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

variable {k : Type u} {J : Type v}

section DirectSum
variable [Fintype J] [CommSemiring k]

/-- Merging corresponding coordinates of the two blocks realizes the
ordinary sum as a restriction of the direct sum. -/
theorem directSum_restricts_add {B : J → Type w} [b : ∀ j, Fintype (B j)] (T U : Array k B) :
    Restricts (directSum (Tensor.mk B b T) (Tensor.mk B b U)) (Tensor.mk B b (T + U)) := by
  classical
  let L (j : J) (c : B j) (p : B j ⊕ B j) : k := if c = p.elim id id then 1 else 0
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (C := B) (Tensor.mk B b T) (Tensor.mk B b U) L).trans ?_
  change applyLocal (fun j (c x : B j) ↦ if c = x then 1 else 0) T +
      applyLocal (fun j (c x : B j) ↦ if c = x then 1 else 0) U = T + U
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

end DirectSum

end WireTensor

namespace WireTensor


section WireArithmetic

variable {k : Type u} {J : Type v}

section Wires

variable [Fintype J] [CommSemiring k]

/-- Sending each copy of the unit to the matching pair of endpoint basis
vectors produces a wire of the same dimension. -/
theorem diagonal_restricts_wire (a b : J) (I : Type*) [Fintype I] :
    Restricts (diagonal (k := k) I) (wire a b I) := by
  classical
  let L (j : J) (z : (j = a → I) × (j = b → I)) (i : I) : k :=
    if (∀ h, z.1 h = i) ∧ (∀ h, z.2 h = i) then 1 else 0
  refine ⟨L, ?_⟩
  funext z
  simp only [applyLocal, diagonal, wire, L, Fintype.prod_boole]
  rw [Finset.sum_eq_single (fun _ ↦ (z a).1 rfl)]
  · have he : (∀ j, (∀ h : j = a, (z j).1 h = (z a).1 rfl) ∧
                (∀ h : j = b, (z j).2 h = (z a).1 rfl)) ↔ (z a).1 rfl = (z b).2 rfl := by
      constructor
      · exact fun h ↦ ((h b).2 rfl).symm
      · intro h j
        exact ⟨by rintro rfl; rfl, by rintro rfl; exact h.symm⟩
    have hc : ∃ i : I, ∀ _ : J, (z a).1 rfl = i := ⟨_, fun _ ↦ rfl⟩
    simp only [hc, ite_true, if_true, mul_one, he]
  · intro x _ hx
    split_ifs with hloc hdiag
    · obtain ⟨i, hi⟩ := hdiag
      exact False.elim (hx (funext (fun j ↦ (hi j).trans ((hi a).symm.trans ((hloc a).1 rfl).symm))))
    all_goals simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Wires

end WireArithmetic

end WireTensor


universe z

namespace WireTensor

variable {k J R : Type*} [CommSemiring k] [Fintype J] [Fintype R]

private theorem prod_at [DecidableEq J] (a : J) (f : ∀ j, j = a → k) :
    ∏ j, (if h : j = a then f j h else 1) = f a rfl := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

open scoped Classical in
/-- Any matrix factorization across a cut of the terminal roles can be realized
by terminal-to-center wires plus a rank wire between the two centers. Roles and
centers may coincide as parties. Used for both shifted cuts in Lemma 3.2. -/
theorem cutFactorization_restricts (place : R → J) (side : R → Bool) (center : Bool → J)
    (B : R → Type z) [∀ r, Fintype (B r)] (K : Type z) [Fintype K]
    (F : ((r : R) → side r = false → B r) → K → k)
    (G : ((r : R) → side r = true → B r) → K → k) :
    Restricts (wireNetwork (cutSource place center) (cutTarget side center) (cutBasis B K))
      (placedTensor place B (fun x ↦ ∑ z, F (fun r _ ↦ x r) z * G (fun r _ ↦ x r) z)) := by
  classical
  let _ : DecidableEq (Option R) := Classical.decEq _
  let a := cutSource place center
  let b := cutTarget side center
  let I := cutBasis B K
  let L (j : J) (u : (r : R) → j = place r → B r)
      (w : (wireNetwork (k := k) a b I).Basis j) : k :=
    (∏ r, if h : j = place r then (if u r h = w.1 (some r) h then (1 : k) else 0) else 1) *
    (if h : j = center false then
      F (fun r hr ↦ w.2 (some r) (h.trans (congrArg center hr).symm)) (w.1 none h) else 1) *
    (if h : j = center true then
      G (fun r hr ↦ w.2 (some r) (h.trans (congrArg center hr).symm)) (w.2 none h) else 1)
  refine ⟨L, ?_⟩
  funext u
  refine (applyLocal_wireNetwork a b I L u).trans ?_
  let f := fun x : (e : Option R) → I e ↦ ∏ j, L j (u j) (edgeAssignment a b x j)
  change (∑ x, f x) = _
  calc
    _ = ∑ p, f (cutBasisEquiv B K p) := ((cutBasisEquiv B K).sum_comp f).symm
    _ = _ := ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  let out := fun r ↦ u (place r) r rfl
  have hp (x : (r : R) → B r) : f (cutBasisEquiv B K (z, x)) =
      (if out = x then 1 else 0) * F (fun r _ ↦ x r) z * G (fun r _ ↦ x r) z := by
    dsimp only [f, L, edgeAssignment, cutBasisEquiv, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm]
    simp_rw [prod_at]
    simp [Fintype.prod_boole, out, ← funext_iff]
  change (∑ x, f (cutBasisEquiv B K (z, x))) = _
  simp_rw [hp]
  simp [ite_mul, out]

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireSpectrum
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_unit _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Ordinary addition of arrays in common bases is subadditive at a spectral point. -/
theorem value_add_le {B : J → Type} [b : ∀ j, Fintype (B j)] (T U : Array k B) :
    F.value (.mk B b (T + U)) ≤ F.value (.mk B b T) + F.value (.mk B b U) :=
  (F.monotone (directSum_restricts_add T U)).trans_eq (F.value_directSum _ _)

end SpectralPoint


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

/-- The spectral value of a matrix factorization is bounded by the product of the
wire values between terminals and centers and the wire between centers. -/
theorem value_cutFactorization_le {R : Type} [Fintype R]
    (place : R → J) (side : R → Bool) (center : Bool → J)
    (B : R → Type) [∀ r, Fintype (B r)] (K : Type) [Fintype K]
    (L : ((r : R) → side r = false → B r) → K → k)
    (M : ((r : R) → side r = true → B r) → K → k) :
    F.value (placedTensor place B (fun x ↦ ∑ z, L (fun r _ ↦ x r) z * M (fun r _ ↦ x r) z)) ≤
      F.value (wire (center false) (center true) K) *
        ∏ r, F.value (wire (place r) (center (side r)) (B r)) := by
  have h := F.monotone (cutFactorization_restricts place side center B K L M)
  rw [F.value_wireNetwork, Fintype.prod_option] at h
  exact h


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

end SpectralPoint

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralRealizable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite configurations of spectral wire distances

A configuration of labelled points is realized up to scale when the distances
between labels are a single positive multiple of their distances in a spectral
wire pseudometric. Several labels may designate the same tensor party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- The choice of units for the distance matrix does not affect realizability. -/
theorem RealizableUpToScale.smul {k ι : Type*} [Field k] {d : ι → ι → ℝ}
    (h : RealizableUpToScale k d) {c : ℝ} (hc : 0 < c) :
    RealizableUpToScale k (fun i j => c * d i j) := by
  obtain ⟨w⟩ := h
  refine ⟨{ Parties := w.Parties, spectrum := w.spectrum, label := w.label,
            scale := c * w.scale, scale_pos := mul_pos hc w.scale_pos, distances := ?_ }⟩
  intro i j
  rw [w.distances, mul_assoc]

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireGeodesic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fractional points in the spectral wire geometry

Corollary 2.5 and Section 4 of *VP and VNP differ over every field* use
the metric characterization of a point at a specified fraction along a
segment. The six-point transport inequality makes such a point unique in a
metric space and controls its dependence on both endpoints.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {X : Type*} [PseudoMetricSpace X]

theorem AtFraction.dist_eq_zero_of_transport (h : FractionTransport X)
    {x y z w : X} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : AtFraction x y t z) (hw : AtFraction x y t w) : dist z w = 0 := by
  have bound := h ht ht' hz hw
  simp only [dist_self, mul_zero, add_zero] at bound
  exact le_antisymm bound dist_nonneg

/-- Metric separation gives uniqueness at every fraction. -/
theorem atFraction_unique {Y : Type*} [MetricSpace Y] (h : FractionTransport Y)
    {x y z w : Y} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : AtFraction x y t z) (hw : AtFraction x y t w) : z = w :=
  dist_eq_zero.mp (hz.dist_eq_zero_of_transport h ht ht' hw)

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_Barycenter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Barycenters in the spectral wire geometry

Section 5.3 of *VP and VNP differ over every field* smooths a configuration by
taking barycenters along the rows of a stochastic matrix. In a complete space
satisfying the CAT(0) inequality (4.2), every finite probability distribution
admits a barycenter with the squared-distance variance bound used in that step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter Topology

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

private theorem energy_segment (h : HasCATZeroSegments X) (mass : ι → ℝ)
    (points : ι → X) (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1)
    (x y : X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ w : X, weightedSquaredDistance mass points w ≤
      (1 - t) * weightedSquaredDistance mass points x +
        t * weightedSquaredDistance mass points y - t * (1 - t) * dist x y ^ 2 := by
  obtain ⟨w, hw⟩ := h x y t ht ht'
  refine ⟨w, ?_⟩
  calc
    _ ≤ ∑ i, ((1 - t) * (mass i * dist (points i) x ^ 2) +
        t * (mass i * dist (points i) y ^ 2) - mass i * (t * (1 - t) * dist x y ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      convert mul_le_mul_of_nonneg_left (hw (points i)) (hpos i) using 1
      all_goals try with_reducible_and_instances rfl
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
      rfl

/-- Existence and the variance inequality from Section 5.3. At every test
point the energy exceeds its minimum by at least the squared displacement. -/
theorem exists_barycenter_variance [CompleteSpace X] [Nonempty X] (h : HasCATZeroSegments X)
    (mass : ι → ℝ) (points : ι → X) (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1) :
    ∃ b : X, ∀ z : X, weightedSquaredDistance mass points b + dist b z ^ 2 ≤
      weightedSquaredDistance mass points z := by
  let E := weightedSquaredDistance mass points
  have hE : Continuous E := by unfold E weightedSquaredDistance; fun_prop
  let m := sInf (Set.range E)
  have hbdd : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hpos i) (sq_nonneg _))
  have hlow (z : X) : m ≤ E z := csInf_le hbdd ⟨z, rfl⟩
  obtain ⟨a, _, ha, ha'⟩ := exists_seq_tendsto_sInf (Set.range_nonempty E) hbdd
  choose u hu using ha'
  have hcauchy : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hnear : ∀ᶠ n in atTop, a n < m + ε ^ 2 / 4 :=
      ha.eventually_lt_const (by change m < m + ε ^ 2 / 4; linarith [sq_pos_of_pos hε])
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨w, hw⟩ := energy_segment h mass points hpos hsum (u i) (u j) (1 / 2)
      (by norm_num) (by norm_num)
    change E w ≤ _ * E (u i) + _ * E (u j) - _ at hw
    rw [hu i, hu j] at hw
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    linarith only [hw, hlow w, hN i hi, hN j hj]
  obtain ⟨b, hub⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huE : E ∘ u = a := funext hu
  have hb : E b = m := tendsto_nhds_unique (hE.continuousAt.tendsto.comp hub)
    (show Tendsto (E ∘ u) atTop (𝓝 m) by rw [huE]; exact ha)
  refine ⟨b, fun z => ?_⟩
  change E b + dist b z ^ 2 ≤ E z
  by_contra! hgap
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (sub_pos.mpr hgap) (dist b z ^ 2)
  let t := min δ 1
  have ht : 0 < t := lt_min hδ zero_lt_one
  have hsmall : dist b z ^ 2 * t < E b + dist b z ^ 2 - E z :=
    (mul_le_mul_of_nonneg_left (min_le_left δ 1) (sq_nonneg _)).trans_lt hδ'
  obtain ⟨w, hw⟩ := energy_segment h mass points hpos hsum b z t ht.le (min_le_right _ _)
  change E w ≤ _ * E b + _ * E z - _ at hw
  have hneg : E z - E b - (1 - t) * dist b z ^ 2 < 0 := by linarith only [hsmall]
  have hbw : E b ≤ E w := hb.trans_le (hlow w)
  nlinarith only [mul_neg_of_pos_of_neg ht hneg, hw, hbw]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CubeExclusion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Enlarging a class of targets by the real line

In Section 5.1 of *VP and VNP differ over every field*, uniform exclusion
passes to every larger cube by restriction to a face. In dimension at least
two the real line can then be included among the targets. Every triple on
the real line satisfies a closed polynomial identity on its distances, while
three corners of a Euclidean square violate that identity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open Set
open scoped symmDiff

universe u

variable {κ : Type*} (X : κ → Type u) [∀ k, PseudoMetricSpace (X k)]

theorem withRealLine_hasCATZeroSegments (hcat : ∀ k, SpectralGeometry.HasCATZeroSegments (X k)) :
    ∀ k, SpectralGeometry.HasCATZeroSegments (withRealLine X k) := by
  intro k
  cases k with
  | some k => exact hcat k
  | none =>
    intro x y t _ _
    refine ⟨ULift.up ((1 - t) * x.down + t * y.down), fun z => ?_⟩
    change dist z.down ((1 - t) * x.down + t * y.down) ^ 2 ≤
      (1 - t) * dist z.down x.down ^ 2 + t * dist z.down y.down ^ 2 -
        t * (1 - t) * dist x.down y.down ^ 2
    simp only [Real.dist_eq, sq_abs]
    exact le_of_eq (by ring)

end Grassmann

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WalkEnergy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Barycentric smoothing of a finite walk

Section 5.3 of *VP and VNP differ over every field* bounds the squared-distance
Poincaré constant of the Cesàro average of powers of a lazy walk. All energies
here multiply the paper's averages by the number of vertices. This common
factor cancels in the Poincaré inequality.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]

private theorem variance_row_le (A : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (x : ℕ → ι → X)
    (hvar : ∀ h i z, rowVariance A x h i + dist (x (h + 1) i) z ^ 2 ≤
      ∑ j, A i j * dist (x h j) z ^ 2)
    (h : ℕ) (i : ι) (z : X) :
    accumulatedVariance A x h i + dist (x h i) z ^ 2 ≤
      ∑ j, (A ^ h) i j * dist (x 0 j) z ^ 2 := by
  induction h generalizing i with
  | zero => simp [accumulatedVariance, Matrix.one_apply, ite_mul]
  | succ h ih =>
    have hprev := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      mul_le_mul_of_nonneg_left (ih j) (hn i j)
    simp_rw [mul_add, Finset.sum_add_distrib] at hprev
    have hrew : (∑ j, A i j * ∑ k, (A ^ h) j k * dist (x 0 k) z ^ 2) =
        ∑ k, (A ^ (h + 1)) i k * dist (x 0 k) z ^ 2 := by
      rw [pow_succ']
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hrew] at hprev
    unfold accumulatedVariance
    linarith only [hvar h i z, hprev]

omit [DecidableEq ι] in
private theorem sum_accumulatedVariance (A : Matrix ι ι ℝ) (hcol : ∀ j, ∑ i, A i j = 1)
    (x : ℕ → ι → X) (h : ℕ) :
    ∑ i, accumulatedVariance A x h i = ∑ g ∈ Finset.range h, ∑ i, rowVariance A x g i := by
  induction h with
  | zero => simp [accumulatedVariance]
  | succ h ih =>
    simp only [accumulatedVariance, Finset.sum_add_distrib, Finset.sum_range_succ]
    rw [Finset.sum_comm (f := fun i j ↦ A i j * accumulatedVariance A x h j)]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
    rw [ih, add_comm]

/-- Repeated conditioning using the variance inequality in each row. The edge
energy of an `h`-step stationary walk pays for the displacement of its barycentric
iterate and for all the intermediate row variances (Section 5.3, page 18). -/
theorem walkEnergy_ge_variances (A : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (hcol : ∀ j, ∑ i, A i j = 1) (x : ℕ → ι → X)
    (hvar : ∀ h i z, rowVariance A x h i + dist (x (h + 1) i) z ^ 2 ≤
      ∑ j, A i j * dist (x h j) z ^ 2) (h : ℕ) :
    (∑ i, dist (x h i) (x 0 i) ^ 2) + (∑ g ∈ Finset.range h, ∑ i, rowVariance A x g i) ≤
      walkEnergy (A ^ h) (x 0) := by
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    variance_row_le A hn x hvar h i (x 0 i)
  rwa [Finset.sum_add_distrib, sum_accumulatedVariance A hcol, add_comm] at hb

/-- Comparison through each row's center for the lazy stochastic matrix in §5.3. -/
theorem walkEnergy_le_four_localEnergy (P : Matrix ι ι ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (y b : ι → X) :
    (∑ i, ∑ j, P i j * dist (y i) (y j) ^ 2) ≤
      4 * ∑ i, ∑ j, (((if i = j then 1 else 0) + P i j) / 2) *
        dist (b i) (y j) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have triangle (j : ι) :
      dist (y i) (y j) ^ 2 ≤ 2 * (dist (b i) (y i) ^ 2 + dist (b i) (y j) ^ 2) := by
    have h := dist_triangle (y i) (b i) (y j)
    rw [dist_comm (y i) (b i)] at h
    have hs := pow_le_pow_left₀ dist_nonneg h 2
    nlinarith [sq_nonneg (dist (b i) (y i) - dist (b i) (y j))]
  calc
    _ ≤ ∑ j, P i j * (2 * (dist (b i) (y i) ^ 2 + dist (b i) (y j) ^ 2)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (triangle j) (hP i j)
    _ = 2 * (dist (b i) (y i) ^ 2 + ∑ j, P i j * dist (b i) (y j) ^ 2) := by
      simp_rw [show ∀ j, P i j * (2 * (dist (b i) (y i) ^ 2 + dist (b i) (y j) ^ 2)) =
        2 * (P i j * dist (b i) (y i) ^ 2 + P i j * dist (b i) (y j) ^ 2) by
          intro j; ring]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hrow, one_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      simp_rw [show ∀ j, 4 * (((if i = j then 1 else 0) + P i j) / 2 *
          dist (b i) (y j) ^ 2) = 2 * ((if i = j then dist (b i) (y j) ^ 2 else 0) +
          P i j * dist (b i) (y j) ^ 2) by intro j; split_ifs <;> ring]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp

omit [DecidableEq ι] in
/-- Comparison of pairwise squared distances through an intermediate configuration in §5.3. -/
theorem pairVariance_le_displacement_variance (x y : ι → X) :
    (∑ i, ∑ j, dist (x i) (x j) ^ 2) ≤
      3 * (2 * (Fintype.card ι : ℝ) * (∑ i, dist (x i) (y i) ^ 2) +
        ∑ i, ∑ j, dist (y i) (y j) ^ 2) := by
  have pointwise (i j : ι) :
      dist (x i) (x j) ^ 2 ≤ 3 * (dist (x i) (y i) ^ 2 + dist (x j) (y j) ^ 2 +
        dist (y i) (y j) ^ 2) := by
    have h₁ := dist_triangle (x i) (y i) (x j)
    have h₂ := dist_triangle (y i) (y j) (x j)
    rw [dist_comm (y j) (x j)] at h₂
    have h := pow_le_pow_left₀ dist_nonneg (h₁.trans (add_le_add_right h₂ _)) 2
    nlinarith [sq_nonneg (dist (x i) (y i) - dist (x j) (y j)),
      sq_nonneg (dist (x i) (y i) - dist (y i) (y j)),
      sq_nonneg (dist (x j) (y j) - dist (y i) (y j))]
  calc
    _ ≤ ∑ i, ∑ j, 3 * (dist (x i) (y i) ^ 2 + dist (x j) (y j) ^ 2 +
        dist (y i) (y j) ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pointwise i j
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring

/-- Index selection in the CAT(0) walk averaging argument of Section 5.3.
The first half of the walk lengths pays for all the displacements. Each walk
in the second half pays for every energy in the first half. -/
theorem exists_walk_energy_le_average {n : ℕ} (hn : 0 < n) (D E W : ℕ → ℝ)
    (hD : ∀ g, 0 ≤ D g) (hE : ∀ g, 0 ≤ E g) (hzero : D 0 = 0)
    (hwalk : ∀ h, D (h + 1) + ∑ k ∈ Finset.range (h + 1), E k ≤ W (h + 1)) :
    ∃ g < n, D g + (n : ℝ) * E g ≤
      (∑ h ∈ Finset.range (2 * n), W (h + 1)) / n := by
  have hshift := Finset.sum_range_succ' D n
  rw [Finset.sum_range_succ, hzero, add_zero] at hshift
  have hnext : ∑ g ∈ Finset.range n, D (g + 1) ≤ ∑ g ∈ Finset.range n, W (g + 1) := by
    apply Finset.sum_le_sum
    intro g _
    linarith only [hwalk g, Finset.sum_nonneg (s := Finset.range (g + 1)) (fun k _ ↦ hE k)]
  have hfirst : ∑ g ∈ Finset.range n, D g ≤ ∑ g ∈ Finset.range n, W (g + 1) := by
    linarith only [hshift, hnext, hD n]
  have henergy (g : ℕ) : ∑ k ∈ Finset.range n, E k ≤ W (n + g + 1) := by
    have hsub : ∑ k ∈ Finset.range n, E k ≤ ∑ k ∈ Finset.range (n + g + 1), E k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun k _ _ ↦ hE k)
    linarith only [hsub, hwalk (n + g), hD (n + g + 1)]
  have hsecond : (n : ℝ) * (∑ k ∈ Finset.range n, E k) ≤
      ∑ g ∈ Finset.range n, W (n + g + 1) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range n) (fun g _ ↦ henergy g))
  let total := ∑ h ∈ Finset.range (2 * n), W (h + 1)
  have hsum : ∑ g ∈ Finset.range n, (D g + (n : ℝ) * E g) ≤ total := by
    dsimp only [total]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul,
      Finset.sum_range_add (fun h ↦ W (h + 1)) n n]
    exact add_le_add hfirst hsecond
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean : ∑ _g ∈ Finset.range n, total / n = total := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hn'.ne']
  obtain ⟨g, hg, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hn.ne')
    (hsum.trans_eq hmean.symm)
  exact ⟨g, Finset.mem_range.mp hg, h⟩

/-- The scalar estimate converting the selected walk bound to the amplified
Poincaré coefficient `max 12 (48 * γ / t)` in Section 5.3. -/
theorem walk_poincare_coefficient {D E S t γ : ℝ} (ht : 0 < t) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hmean : D + (t / 2) * E ≤ 2 * S) :
    3 * (2 * D + 4 * γ * E) ≤ max 12 (48 * γ / t) * S := by
  let M := max 12 (48 * γ / t)
  have hleft : 12 ≤ M := le_max_left _ _
  have hright : 48 * γ ≤ M * t := (div_le_iff₀ ht).mp (le_max_right _ _)
  calc
    3 * (2 * D + 4 * γ * E) = 6 * D + (12 * γ) * E := by ring
    _ ≤ (M / 2) * D + (M * t / 4) * E :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hleft]) hD)
        (mul_le_mul_of_nonneg_right (by linarith only [hright]) hE)
    _ = (M / 2) * (D + (t / 2) * E) := by ring
    _ ≤ (M / 2) * (2 * S) := mul_le_mul_of_nonneg_left hmean (by linarith only [hleft])
    _ = M * S := by ring

private theorem walkEnergy_cesaro (A : Matrix ι ι ℝ) (t : ℕ) (x : ι → X) :
    walkEnergy (cesaroWalk A t) x = (∑ h ∈ Finset.range t, walkEnergy (A ^ (h + 1)) x) / t := by
  unfold walkEnergy cesaroWalk
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ i, ∑ h ∈ Finset.range t, ∑ j, (A ^ (h + 1)) i j * dist (x j) (x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The averaging estimate in Section 5.3. The Cesàro average of the first `2n`
lazy powers has a Poincaré bound independent of `γ` once the number of powers
is proportional to `γ`. Symmetry of the original matrix may be replaced by
stationarity of the uniform measure, expressed by its column sums. -/
theorem cesaroWalk_hasPoincareBound [Nonempty ι] [CompleteSpace X] [Nonempty X]
    (hcat : HasCATZeroSegments X) (P : Matrix ι ι ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (hbound : HasPoincareBound X P γ) {n : ℕ} (hn : 0 < n) :
    HasPoincareBound X (cesaroWalk (lazyWalk P) (2 * n)) (max 12 (48 * γ / (2 * n))) := by
  let A := lazyWalk P
  have ha (i j : ι) : 0 ≤ A i j := by
    unfold A lazyWalk
    split_ifs <;> linarith only [hP i j]
  have harow (i : ι) : ∑ j, A i j = 1 := by
    simp [A, lazyWalk, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hrow]
    norm_num
  have hacol (j : ι) : ∑ i, A i j = 1 := by
    simp [A, lazyWalk, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hcol]
    norm_num
  choose center hc using fun (p : ι → X) (i : ι) ↦
    exists_barycenter_variance hcat (A i) p (ha i) (harow i)
  intro x₀
  let x : ℕ → ι → X := fun k ↦ Nat.rec x₀ (fun _ p ↦ center p) k
  have hvar (g : ℕ) (i : ι) (z : X) : rowVariance A x g i + dist (x (g+1) i) z ^ 2 ≤
      ∑ j, A i j * dist (x g j) z ^ 2 := hc (x g) i z
  let D (g : ℕ) := ∑ i, dist (x g i) (x 0 i) ^ 2
  let E (g : ℕ) := ∑ i, rowVariance A x g i
  let W (h : ℕ) := walkEnergy (A ^ h) (x 0)
  have hD (g : ℕ) : 0 ≤ D g := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE (g : ℕ) : 0 ≤ E g := Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha i j) (sq_nonneg _)
  have hDzero : D 0 = 0 := by simp [D]
  obtain ⟨g, _, hmean⟩ := exists_walk_energy_le_average hn D E W hD hE hDzero
    (fun h ↦ walkEnergy_ge_variances A ha hacol x hvar (h+1))
  have hlocal : walkEnergy P (x g) ≤ 4 * E g := by
    simpa only [walkEnergy, E, rowVariance, A, lazyWalk, dist_comm] using
      walkEnergy_le_four_localEnergy P hP hrow (x g) (x (g+1))
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnext := pairVariance_le_displacement_variance (x 0) (x g)
  simp only [dist_comm (x 0 _) (x g _)] at hnext
  have hratio : (∑ i, ∑ j, dist (x 0 i) (x 0 j) ^ 2) / Fintype.card ι ≤
      3 * (2 * D g + 4 * γ * E g) := by
    apply (div_le_iff₀ hcard).mpr
    have hmid := (div_le_iff₀ hcard).mp (hbound (x g))
    have hres := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlocal hγ) hcard.le
    dsimp only [D]
    linarith only [hnext, hmid, hres]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpay : D g + (2 * (n : ℝ) / 2) * E g ≤ 2 * walkEnergy (cesaroWalk A (2*n)) (x 0) := by
    rw [walkEnergy_cesaro]
    push_cast
    change D g + 2 * (n : ℝ) / 2 * E g ≤ 2 * ((∑ h ∈ Finset.range (2 * n), W (h + 1)) / (2 * n))
    first | (convert hmean using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans (hmean.trans (le_of_eq (by ring)))
  exact hratio.trans (walk_poincare_coefficient (by positivity : 0 < 2 * (n : ℝ))
    (hD g) (hE g) hpay)

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CloudReplacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cloud replacement in the bounded-degree amplification

Section 5.3 of *VP and VNP differ over every field* replaces each old vertex
with a copy of a fixed port graph. Half the steps stay in the cloud and half
follow a matching on the ports. The matching realizes an averaged walk on the
old vertices. The estimates below use the same normalization as `walkEnergy`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open scoped BigOperators

variable {V K X : Type*} [Fintype V] [Fintype K] [PseudoMetricSpace X]

private theorem sq_dist_le_three_segments (a b c d : X) :
    dist a d ^ 2 ≤ 3 * (dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2) := by
  have h := (dist_triangle a b d).trans (add_le_add_right (dist_triangle b c d) _)
  have hs := pow_le_pow_left₀ dist_nonneg h 2
  nlinarith [sq_nonneg (dist a b - dist b c), sq_nonneg (dist b c - dist c d),
    sq_nonneg (dist c d - dist a b)]

/-- The energy between the centers of matched clouds is bounded by the matching energy
and twice the squared displacement to a port's center (§5.3). -/
theorem cloudMatchingEnergy_le (σ : Equiv.Perm (V × K)) (x : V × K → X) (y : V → X) :
    (∑ p : V × K, dist (y p.1) (y (σ p).1) ^ 2) ≤
      3 * (2 * (∑ p : V × K, dist (x p) (y p.1) ^ 2) +
        ∑ p : V × K, dist (x p) (x (σ p)) ^ 2) := by
  calc
    _ ≤ ∑ p : V × K, 3 * (dist (x p) (y p.1) ^ 2 + dist (x p) (x (σ p)) ^ 2 +
        dist (x (σ p)) (y (σ p).1) ^ 2) := by
      apply Finset.sum_le_sum
      intro p _
      simpa only [dist_comm (y p.1) (x p)] using
        sq_dist_le_three_segments (y p.1) (x p) (x (σ p)) (y (σ p).1)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [Equiv.sum_comp σ (fun p : V × K => dist (x p) (y p.1) ^ 2)]
      ring

private theorem cloudWalk_energy [DecidableEq V] [DecidableEq K]
    (H : Matrix K K ℝ) (σ : Equiv.Perm (V × K)) (x : V × K → X) :
    walkEnergy (cloudWalk H σ) x =
      ((∑ v, walkEnergy H (fun k ↦ x (v,k))) + ∑ p, dist (x p) (x (σ p)) ^ 2) / 2 := by
  have row (p : V × K) :
      (∑ q : V × K, (if p.1 = q.1 then H p.2 q.2 else 0) * dist (x q) (x p) ^ 2) =
      ∑ k, H p.2 k * dist (x (p.1, k)) (x p) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp
  simp only [walkEnergy, cloudWalk, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, row]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true]
  congr 1
  · rw [Fintype.sum_prod_type]
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [dist_comm]

private theorem portWalk_energy [DecidableEq V] [Nonempty K]
    (σ : Equiv.Perm (V × K)) (y : V → X) :
    (Fintype.card K : ℝ) * walkEnergy (portWalk σ) y =
      ∑ p, dist (y p.1) (y (σ p).1) ^ 2 := by
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [walkEnergy, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  have term (w : V) : (Fintype.card K : ℝ) * (portWalk σ v w * dist (y w) (y v) ^ 2) =
      ∑ k : K, if (σ (v, k)).1 = w then dist (y v) (y w) ^ 2 else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, portWalk, dist_comm (y w) (y v)]
    field_simp
  simp_rw [term]
  rw [Finset.sum_comm]
  simp

private theorem cloudCenters [Nonempty K] (H : Matrix K K ℝ)
    {β : ℝ} (hH : HasPoincareBound X H β) (x : V × K → X) :
    ∃ y : V → X, (∑ p : V × K, dist (x p) (y p.1) ^ 2) ≤
      β * ∑ v, walkEnergy H (fun k ↦ x (v,k)) := by
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have each (v : V) : ∃ k : K, (∑ l : K, dist (x (v,l)) (x (v,k)) ^ 2) ≤
        β * walkEnergy H (fun l ↦ x (v,l)) := by
    have hbound := (div_le_iff₀ hK).mp (hH (fun l ↦ x (v,l)))
    rw [Finset.sum_comm] at hbound
    have hs : (∑ k : K, ∑ l : K, dist (x (v,l)) (x (v,k)) ^ 2) ≤
        ∑ _k : K, β * walkEnergy H (fun l ↦ x (v,l)) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_comm (Fintype.card K : ℝ)] using hbound
    obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
    exact ⟨k, hk⟩
  choose k hk using each
  refine ⟨fun v ↦ x (v,k v), ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦ hk v

private theorem lifted_pair_sum (y : V → X) :
    (∑ p : V × K, ∑ q : V × K, dist (y p.1) (y q.1) ^ 2) =
      (Fintype.card K : ℝ) ^ 2 * ∑ i : V, ∑ j : V, dist (y i) (y j) ^ 2 := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The cloud graph amplifies a bound on the induced walk between clouds
using the bound on the internal port graph. -/
theorem cloudWalk_hasPoincareBound [DecidableEq V] [DecidableEq K] [Nonempty V] [Nonempty K]
    (H : Matrix K K ℝ) (σ : Equiv.Perm (V × K))
    {β δ : ℝ} (hβ : 1 ≤ β) (hδ : 0 ≤ δ) (hH : HasPoincareBound X H β)
    (hS : HasPoincareBound X (portWalk σ) δ) :
    HasPoincareBound X (cloudWalk H σ) (12 * β * (1 + 3 * δ)) := by
  intro x
  obtain ⟨y, hy⟩ := cloudCenters H hH x
  let I := ∑ v, walkEnergy H (fun k ↦ x (v,k))
  let M := ∑ p, dist (x p) (x (σ p)) ^ 2
  let D := ∑ p : V × K, dist (x p) (y p.1) ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hD : D ≤ β * I := hy
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hcomp := pairVariance_le_displacement_variance x (fun p : V × K ↦ y p.1)
  simp only [lifted_pair_sum, Fintype.card_prod, Nat.cast_mul] at hcomp
  have hsmall := (div_le_iff₀ hV).mp (hS y)
  have hmatch := cloudMatchingEnergy_le σ x y
  rw [← portWalk_energy] at hmatch
  change (Fintype.card K : ℝ) * walkEnergy (portWalk σ) y ≤ 3 * (2 * D + M) at hmatch
  have hmacro :
      (Fintype.card K : ℝ) ^ 2 * (∑ i, ∑ j, dist (y i) (y j) ^ 2) ≤
        (Fintype.card V : ℝ) * Fintype.card K * (δ * (3 * (2 * D + M))) := by
    calc
      _ ≤ (Fintype.card K : ℝ) ^ 2 *
          ((δ * walkEnergy (portWalk σ) y) * Fintype.card V) :=
        mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ = ((Fintype.card V : ℝ) * Fintype.card K * δ) *
          ((Fintype.card K : ℝ) * walkEnergy (portWalk σ) y) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hmatch (mul_nonneg (mul_nonneg hV.le hK.le) hδ) using 1
        all_goals try with_reducible_and_instances rfl
        ring
  have coeff : 3 * (2 * D + δ * (3 * (2 * D + M))) ≤
      12 * β * (1 + 3 * δ) * ((I + M) / 2) := by
    have hD' := mul_le_mul_of_nonneg_left hD (show 0 ≤ 6 + 18 * δ by linarith)
    have hc : 9 * δ ≤ 6 * β + 18 * β * δ := by
      nlinarith only [hβ, hδ, mul_nonneg (sub_nonneg.mpr hβ) hδ]
    nlinarith only [hD', mul_le_mul_of_nonneg_right hc hM]
  rw [cloudWalk_energy, Fintype.card_prod, Nat.cast_mul]
  apply (div_le_iff₀ (mul_pos hV hK)).mpr
  change _ ≤ _ * ((I + M) / 2) * ((Fintype.card V : ℝ) * Fintype.card K)
  calc
    _ ≤ 3 * (2 * ((Fintype.card V : ℝ) * Fintype.card K) * D +
        (Fintype.card K : ℝ) ^ 2 * (∑ i, ∑ j, dist (y i) (y j) ^ 2)) := hcomp
    _ ≤ 3 * (2 * ((Fintype.card V : ℝ) * Fintype.card K) * D +
        (Fintype.card V : ℝ) * Fintype.card K * (δ * (3 * (2 * D + M)))) := by linarith only [hmacro]
    _ = (3 * (2 * D + δ * (3 * (2 * D + M)))) *
        ((Fintype.card V : ℝ) * Fintype.card K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coeff (mul_nonneg hV.le hK.le)

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_GraphRounding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rounding a symmetric stochastic matrix to a regular multigraph

At the end of Section 5.2 of *VP and VNP differ over every field*, arc
multiplicities are rounded up from half the desired degree times each
transition probability. The missing arcs are loops. The normalized walk
of the resulting multigraph preserves at least half of every edge energy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Uniformly choosing one of the `h` outgoing arcs gives a stochastic row. -/
theorem normalizeArcs_row_sum (M : Matrix ι ι ℕ) {h : ℕ} (hh : 0 < h)
    (i : ι) (hrow : ∑ j, M i j = h) : ∑ j, normalizeArcs M h i j = 1 := by
  simp [normalizeArcs, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hrow, hh.ne']

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LayerWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loop removal at bounded Poincaré cost

Section 5.3 of *VP and VNP differ over every field* removes loops from a
regular graph by doubling its vertex set. Each step moves to the opposite
layer, choosing equally between an old edge and a vertical edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]

omit [Fintype V] in
/-- Dividing the doubled graph's integer multiplicities by its degree gives
the crossing/vertical transition kernel. -/
theorem layerArcs_normalize (G : V → V → ℕ) {b : ℕ} (hb : 0 < b) (p q : V × Bool) :
    (layerArcs G b p q : ℝ) / (2 * b) =
      layerWalk (fun u v ↦ (G u v : ℝ) / b) p q := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  simp only [layerArcs, layerWalk]
  split_ifs <;> push_cast <;> field_simp <;> ring

private theorem layerWalk_energy (P : Matrix V V ℝ) (hs : ∀ u v, P u v = P v u)
    (x : V × Bool → X) :
    walkEnergy (layerWalk P) x = crossEnergy P x false + verticalEnergy x := by
  have hc : crossEnergy P x true = crossEnergy P x false := by
    unfold crossEnergy
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by
      simp only [Bool.not_true, Bool.not_false]
      rw [hs w v, dist_comm]
  have row (v : V) (i : Bool) :
      ∑ q, layerWalk P (v, i) q * dist (x q) (x (v, i)) ^ 2 =
        ((∑ w, P v w * dist (x (w, !i)) (x (v, i)) ^ 2) +
          dist (x (v, !i)) (x (v, i)) ^ 2) / 2 := by
    rw [Fintype.sum_prod_type]
    simp only [layerWalk, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true,
      div_mul_eq_mul_div, add_mul, one_mul, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [walkEnergy, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [row, ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
  rw [show (∑ v, dist (x (v, false)) (x (v, true)) ^ 2) = verticalEnergy x from
    Finset.sum_congr rfl fun v _ ↦ by rw [dist_comm]]
  change (crossEnergy P x true + crossEnergy P x false +
    (verticalEnergy x + verticalEnergy x)) / 2 = _
  rw [hc]
  ring

omit [DecidableEq V] in
private theorem firstLayer_energy_le (P : Matrix V V ℝ) (hn : ∀ v w, 0 ≤ P v w)
    (hcol : ∀ w, ∑ v, P v w = 1) (x : V × Bool → X) :
    walkEnergy P (fun v ↦ x (v, false)) ≤ 2 * (crossEnergy P x false + verticalEnergy x) := by
  have edge (v w : V) :
      dist (x (w, false)) (x (v, false)) ^ 2 ≤
        2 * (dist (x (w, true)) (x (v, false)) ^ 2 + dist (x (w, true)) (x (w, false)) ^ 2) := by
    have h := dist_triangle (x (w, false)) (x (w, true)) (x (v, false))
    rw [dist_comm (x (w, false)) (x (w, true))] at h
    have h' := pow_le_pow_left₀ dist_nonneg h 2
    nlinarith [sq_nonneg (dist (x (w, true)) (x (v, false)) - dist (x (w, true)) (x (w, false)))]
  have hc : (∑ v, ∑ w, P v w * dist (x (w, true)) (x (w, false)) ^ 2) = verticalEnergy x := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, one_mul, verticalEnergy]
  calc
    _ ≤ ∑ v, ∑ w, 2 * (P v w * dist (x (w, true)) (x (v, false)) ^ 2 +
        P v w * dist (x (w, true)) (x (w, false)) ^ 2) := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro w _
      have h := mul_le_mul_of_nonneg_left (edge v w) (hn v w)
      linarith only [h]
    _ = _ := by simp only [← Finset.mul_sum, Finset.sum_add_distrib, hc, crossEnergy, Bool.not_false]

/-- The loopless double cover of a symmetric stochastic walk inherits a
uniform Poincaré constant. The estimate applies to every metric target. -/
theorem layerWalk_hasPoincareBound [Nonempty V] (P : Matrix V V ℝ)
    (hn : ∀ v w, 0 ≤ P v w) (hs : ∀ v w, P v w = P w v) (hcol : ∀ w, ∑ v, P v w = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (hP : HasPoincareBound X P γ) :
    HasPoincareBound X (layerWalk P) (6 + 12 * γ) := by
  intro x
  let y (p : V × Bool) := x (p.1, false)
  have disp : (∑ p, dist (x p) (y p) ^ 2) = verticalEnergy x := by
    rw [Fintype.sum_prod_type]
    simp [y, verticalEnergy]
  have pairs : (∑ p, ∑ q, dist (y p) (y q) ^ 2) =
      4 * (∑ v, ∑ w, dist (x (v, false)) (x (w, false)) ^ 2) := by
    simp only [Fintype.sum_prod_type, y, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
    ring
  have hCard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hCard' : (Fintype.card (V × Bool) : ℝ) = 2 * Fintype.card V := by
    simp [mul_comm]
  have hvar := pairVariance_le_displacement_variance x y
  rw [disp, pairs, hCard'] at hvar
  have hold := (div_le_iff₀ hCard).mp (hP (fun v ↦ x (v, false)))
  have he := firstLayer_energy_le P hn hcol x
  have hnCross : 0 ≤ crossEnergy P x false :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hn _ _) (sq_nonneg _)
  rw [hCard', layerWalk_energy P hs x]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hvar, hold, mul_nonneg hCard.le hnCross,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hγ) hCard.le]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PortDenominator
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral multiplicities of a lazy Cesàro walk

In Section 5.3 of *VP and VNP differ over every field*, the normalized
adjacency matrix of a symmetric `b`-regular multigraph is made lazy and its
first `t` positive powers are averaged. To realize this matrix on `Q` ports
per vertex, multiply each entry by `Q`. The resulting natural counts are
obtained from walks in the original multigraph with `b` extra loops at each
vertex. The proof works over both the rationals and the reals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_pow_row (B : Matrix V V ℕ) {d : ℕ} (hB : ∀ u, ∑ v, B u v = d)
    (h : ℕ) (u : V) : ∑ v, (B ^ h) u v = d ^ h := by
  induction h with
  | zero => simp [Matrix.one_apply]
  | succ h ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hB]
    rw [← Finset.sum_mul, ih]

/-- The Section 5.3 lazy transition matrix and its Cesàro average give
symmetric natural port multiplicities with row sums `Q` whenever the common
denominator `t * (2*b)^t` divides `Q`. The rational and real specializations
use the same integer witness. -/
theorem exists_cesaroPortCounts (K : Type*) [Field K] [CharZero K]
    (G : Matrix V V ℕ) {b t Q : ℕ} (hb : 0 < b) (ht : 0 < t)
    (hsym : ∀ u v, G u v = G v u) (hrow : ∀ u, ∑ v, G u v = b)
    (hdiv : t * (2 * b) ^ t ∣ Q) :
    let A : Matrix V V K := fun u v ↦ ((if u = v then 1 else 0) + G u v / (b : K)) / 2
    let S : Matrix V V K := fun u v ↦ (∑ h ∈ Finset.range t, (A ^ (h + 1)) u v) / t
    ∃ a : Matrix V V ℕ, (∀ u v, a u v = a v u) ∧ (∀ u, ∑ v, a u v = Q) ∧
      ∀ u v, (a u v : K) = Q * S u v := by
  intro A S
  obtain ⟨k, rfl⟩ := hdiv
  let d := 2 * b
  let B : Matrix V V ℕ := fun u v ↦ (if u = v then b else 0) + G u v
  have hBrow (u : V) : ∑ v, B u v = d := by simp [B, d, Finset.sum_add_distrib, hrow, two_mul]
  have hBsym : B.IsSymm := Matrix.IsSymm.ext fun u v ↦ by
    simp only [B, hsym v u, @eq_comm _ v u]
  have hpow (h : ℕ) (hl : h ≤ t) : d ^ (t - h) * d ^ h = d ^ t := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  let a : Matrix V V ℕ := fun u v ↦ k * ∑ h ∈ Finset.range t,
    d ^ (t - (h + 1)) * (B ^ (h + 1)) u v
  refine ⟨a, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [a]
    congr 1
    exact Finset.sum_congr rfl fun h _ ↦ congrArg _ ((hBsym.pow _).apply v u)
  · intro u
    dsimp only [a]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_pow_row B hBrow]
    rw [Finset.sum_congr rfl (fun h hh ↦ hpow (h + 1) (Finset.mem_range.mp hh))]
    simp [d, mul_comm k]
  · have hbK : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have htK : (t : K) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have hmap : B.map (Nat.castRingHom K) = (d : K) • A := by
      ext u v
      change (((if u = v then b else 0) + G u v : ℕ) : K) =
        ((2 * b : ℕ) : K) * (((if u = v then 1 else 0) + G u v / (b : K)) / 2)
      split_ifs <;> push_cast <;> field_simp
      simp
    have hcast (h : ℕ) (u v : V) : ((B ^ h) u v : K) = (d : K) ^ h * (A ^ h) u v := by
      change ((B ^ h).map (Nat.castRingHom K)) u v = _
      rw [Matrix.map_pow, hmap, smul_pow, Matrix.smul_apply, smul_eq_mul]
    intro u v
    dsimp only [a, S]
    push_cast
    simp_rw [hcast, ← mul_assoc]
    have hpowK (h : ℕ) (hh : h ∈ Finset.range t) :
        (d : K) ^ (t - (h + 1)) * (d : K) ^ (h + 1) = (d : K) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hh)]
    rw [Finset.sum_congr rfl (fun h hh ↦ congrArg (· * (A ^ (h + 1)) u v) (hpowK h hh)),
      ← Finset.mul_sum]
    simp only [d, Nat.cast_mul, Nat.cast_ofNat]
    field_simp

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PortWalkRealization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing a lazy Cesàro walk by a matching

Section 5.3 of *VP and VNP differ over every field* takes one matching step
at a uniform port to implement the averaged old walk exactly. Combining
integer walk counts with port reversal gives the transition matrix itself.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One involution implements the mixture of the first `t` positive powers
of the lazy walk of a symmetric regular graph. Self-transitions use fixed ports. -/
theorem exists_cesaroPortMatching (G : Matrix V V ℕ) {b t Q : ℕ}
    (hb : 0 < b) (ht : 0 < t) (hQ : 0 < Q)
    (hs : ∀ v w, G v w = G w v) (hrow : ∀ v, ∑ w, G v w = b)
    (hdiv : t * (2 * b) ^ t ∣ Q) :
    ∃ σ : Equiv.Perm (V × Fin Q), Function.Involutive σ ∧
      portWalk σ = cesaroWalk (lazyWalk (fun v w ↦ (G v w : ℝ) / b)) t ∧
      (∀ p, (σ p).1 = p.1 → σ p = p) := by
  obtain ⟨a, hasym, harow, hcounts⟩ := exists_cesaroPortCounts ℝ G hb ht hs hrow hdiv
  obtain ⟨σ, hinv, hfiber, hfix⟩ := exists_portMatching a hasym harow
  refine ⟨σ, hinv, ?_, hfix⟩
  ext v w
  rw [portWalk, hfiber, Fintype.card_fin]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hQ.ne')).mpr
  rw [mul_comm]
  exact hcounts v w

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CloudIteration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating cloud replacement at a fixed degree

Section 5.3 of *VP and VNP differ over every field* iterates the replacement
starting at a single vertex. All targets in the given family share the same
sequence of integer adjacency matrices. For a port graph with bound `β ≥ 1`,
the explicit bound `444 * β` is preserved when `t ≥ 1776 * β`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V K X : Type*} [Fintype V] [Fintype K] [PseudoMetricSpace X]

/-- Poincaré bounds are independent of vertex labels. -/
theorem hasPoincareBound_equiv (e : V ≃ K) (P : Matrix V V ℝ) {γ : ℝ}
    (hP : HasPoincareBound X P γ) :
    HasPoincareBound X (fun i j ↦ P (e.symm i) (e.symm j)) γ := by
  intro x
  have hpair :
      (∑ i : V, ∑ j : V, dist (x (e i)) (x (e j)) ^ 2) =
        ∑ i : K, ∑ j : K, dist (x i) (x j) ^ 2 := by
    apply Fintype.sum_equiv e
    intro i
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hedge :
      walkEnergy P (fun i ↦ x (e i)) =
        walkEnergy (fun i j ↦ P (e.symm i) (e.symm j)) x := by
    unfold walkEnergy
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    simp
  simpa only [hpair, Fintype.card_congr e, hedge] using hP (fun i ↦ x (e i))

omit [Fintype V] [Fintype K] in
/-- Normalizing the integer replacement by its degree gives the equal mixture
of internal moves and matching moves. -/
theorem normalize_replacementArcs [DecidableEq V] [DecidableEq K] (H : Matrix K K ℕ)
    (σ : Equiv.Perm (V × K)) {h : ℕ} (hh : 0 < h) :
    normalizeArcs (replacementArcs H σ h) (2 * h) = cloudWalk (normalizeArcs H h) σ := by
  ext p q
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  simp only [normalizeArcs, replacementArcs, cloudWalk, Nat.cast_mul, Nat.cast_ofNat,
    eq_comm (a := q.1) (b := p.1), eq_comm (a := q) (b := σ p)]
  split_ifs <;> push_cast <;> field_simp <;> ring

variable {T : Type*} (Y : T → Type*) [∀ a, PseudoMetricSpace (Y a)]
  [∀ a, CompleteSpace (Y a)] [∀ a, Nonempty (Y a)]

/-- One amplification step on integral regular multigraphs. The matching,
hence the resulting graph, works simultaneously for every target. -/
theorem exists_cloudStep [DecidableEq V] [Nonempty V] {Q h n : ℕ}
    (hQ : 0 < Q) (hh : 0 < h) (hn : 0 < n)
    (H : Matrix (Fin Q) (Fin Q) ℕ) (hHs : ∀ i j, H i j = H j i)
    (hHr : ∀ i, ∑ j, H i j = h)
    (G : Matrix V V ℕ) (hGs : ∀ i j, G i j = G j i)
    (hGr : ∀ i, ∑ j, G i j = 2 * h)
    {β : ℝ} (hβ : 1 ≤ β) (ht : 1776 * β ≤ 2 * (n : ℝ))
    (hdiv : (2 * n) * (2 * (2 * h)) ^ (2 * n) ∣ Q)
    (hcat : ∀ a, HasCATZeroSegments (Y a))
    (hH : ∀ a, HasPoincareBound (Y a) (normalizeArcs H h) β)
    (hG : ∀ a, HasPoincareBound (Y a) (normalizeArcs G (2 * h)) (444 * β)) :
    ∃ G' : Matrix (V × Fin Q) (V × Fin Q) ℕ, (∀ i j, G' i j = G' j i) ∧
      (∀ i, ∑ j, G' i j = 2 * h) ∧
      ∀ a, HasPoincareBound (Y a) (normalizeArcs G' (2 * h)) (444 * β) := by
  let : NeZero Q := ⟨hQ.ne'⟩
  have hb : 0 < 2 * h := by omega
  have hn' : 0 < 2 * n := by omega
  let P := normalizeArcs G (2 * h)
  obtain ⟨σ, hi, port, _⟩ := exists_cesaroPortMatching G hb hn' hQ hGs hGr hdiv
  refine ⟨replacementArcs H σ h, replacementArcs_symmetric H hHs σ hi h,
    replacementArcs_degree H h hHr σ, ?_⟩
  intro a
  rw [normalize_replacementArcs H σ hh]
  have hpos (v w : V) : 0 ≤ P v w := by unfold P normalizeArcs; positivity
  have hrow (v : V) : ∑ w, P v w = 1 := normalizeArcs_row_sum G hb v (hGr v)
  have hcol (w : V) : ∑ v, P v w = 1 := by
    have sym (v : V) : P v w = P w v := by simp only [P, normalizeArcs, hGs v w]
    simp only [sym]
    exact hrow w
  have hbound := cesaroWalk_hasPoincareBound (hcat a) P hpos hrow hcol
    (show 0 ≤ 444 * β by linarith only [hβ]) (hG a) hn
  have hmax : max 12 (48 * (444 * β) / (2 * (n : ℝ))) = 12 := by
    apply max_eq_left
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [ht])
  rw [hmax] at hbound
  have hS : HasPoincareBound (Y a) (portWalk σ) 12 := port ▸ hbound
  convert cloudWalk_hasPoincareBound (normalizeArcs H h) σ hβ (by norm_num : (0 : ℝ) ≤ 12)
    (hH a) hS using 1
  all_goals try with_reducible_and_instances rfl
  ring

/-- Starting with a single vertex and `2h` loops, repeated cloud replacement
gives orders `Q^j`, keeping both degree and Poincaré bound independent of `j`. -/
theorem exists_iteratedCloudGraph {Q h n : ℕ} (hQ : 0 < Q) (hh : 0 < h) (hn : 0 < n)
    (H : Matrix (Fin Q) (Fin Q) ℕ) (hHs : ∀ i j, H i j = H j i)
    (hHr : ∀ i, ∑ j, H i j = h) {β : ℝ} (hβ : 1 ≤ β)
    (ht : 1776 * β ≤ 2 * (n : ℝ)) (hdiv : (2 * n) * (2 * (2 * h)) ^ (2 * n) ∣ Q)
    (hcat : ∀ a, HasCATZeroSegments (Y a))
    (hH : ∀ a, HasPoincareBound (Y a) (normalizeArcs H h) β) (j : ℕ) :
    ∃ G : Matrix (Fin (Q ^ j)) (Fin (Q ^ j)) ℕ, (∀ u v, G u v = G v u) ∧
      (∀ u, ∑ v, G u v = 2 * h) ∧
      ∀ a, HasPoincareBound (Y a) (normalizeArcs G (2 * h)) (444 * β) := by
  induction j with
  | zero =>
    refine ⟨fun _ _ ↦ 2 * h, fun _ _ ↦ rfl, ?_, ?_⟩
    · intro _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul]
    intro a x
    have hall (i j : Fin (Q ^ 0)) : i = j := by
      have hi := i.isLt
      have hj := j.isLt
      simp only [pow_zero] at hi hj
      exact Fin.ext (by omega)
    have hd (i j : Fin (Q ^ 0)) : dist (x i) (x j) = 0 := by rw [hall i j, dist_self]
    simp only [walkEnergy, hd, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero,
      zero_div, le_refl]
  | succ j ih =>
    obtain ⟨G, hs, hr, hg⟩ := ih
    let : NeZero (Q ^ j) := ⟨(pow_pos hQ j).ne'⟩
    obtain ⟨G', hs', hr', hg'⟩ :=
      exists_cloudStep Y hQ hh hn H hHs hHr G hs hr hβ ht hdiv hcat hH hg
    let e : (Fin (Q ^ j) × Fin Q) ≃ Fin (Q ^ (j + 1)) :=
      Fintype.equivFinOfCardEq (by simp [pow_succ])
    refine ⟨fun u v ↦ G' (e.symm u) (e.symm v), fun _ _ ↦ hs' _ _, ?_, ?_⟩
    · intro u
      exact (Equiv.sum_comp e.symm (G' (e.symm u))).trans (hr' (e.symm u))
    · exact fun a ↦ hasPoincareBound_equiv e _ (hg' a)

/-- The double cover of each iterated graph has no loops and has a common
Poincaré bound for the entire target family. Its order and degree are twice
those of the iterated graph. -/
theorem exists_looplessCloudGraph {Q h n : ℕ} (hQ : 0 < Q) (hh : 0 < h) (hn : 0 < n)
    (H : Matrix (Fin Q) (Fin Q) ℕ) (hHs : ∀ i j, H i j = H j i)
    (hHr : ∀ i, ∑ j, H i j = h) {β : ℝ} (hβ : 1 ≤ β)
    (ht : 1776 * β ≤ 2 * (n : ℝ)) (hdiv : (2 * n) * (2 * (2 * h)) ^ (2 * n) ∣ Q)
    (hcat : ∀ a, HasCATZeroSegments (Y a))
    (hH : ∀ a, HasPoincareBound (Y a) (normalizeArcs H h) β) (j : ℕ) :
    ∃ G : Matrix (Fin (2 * Q ^ j)) (Fin (2 * Q ^ j)) ℕ, (∀ u v, G u v = G v u) ∧
      (∀ u, ∑ v, G u v = 4 * h) ∧ (∀ u, G u u = 0) ∧
      ∀ a, HasPoincareBound (Y a) (normalizeArcs G (4 * h)) (6 + 12 * (444 * β)) := by
  obtain ⟨G, hs, hr, hb⟩ := exists_iteratedCloudGraph Y hQ hh hn H hHs hHr hβ ht hdiv hcat hH j
  let : NeZero (Q ^ j) := ⟨(pow_pos hQ j).ne'⟩
  let e : (Fin (Q ^ j) × Bool) ≃ Fin (2 * Q ^ j) := Fintype.equivFinOfCardEq (by simp [mul_comm])
  let G' := layerArcs G (2 * h)
  refine ⟨fun u v ↦ G' (e.symm u) (e.symm v), fun _ _ ↦ layerArcs_symmetric G hs _ _ _,
    ?_, fun _ ↦ layerArcs_no_loops G _ _, ?_⟩
  · intro u
    rw [Equiv.sum_comp e.symm (G' (e.symm u))]
    exact (layerArcs_degree G _ hr _).trans (by omega)
  · intro a
    let P := normalizeArcs G (2 * h)
    have hnP (i j) : 0 ≤ P i j := by unfold P normalizeArcs; positivity
    have hsP (i j) : P i j = P j i := by simp only [P, normalizeArcs, hs i j]
    have hcP (j) : ∑ i, P i j = 1 := by
      simp only [fun i ↦ hsP i j]
      exact normalizeArcs_row_sum G (by omega) j (hr j)
    have hnorm : normalizeArcs G' (4 * h) = layerWalk P := by
      ext p q
      change (layerArcs G (2 * h) p q : ℝ) / (4 * h : ℕ) =
        layerWalk (fun u v ↦ (G u v : ℝ) / (2 * h : ℕ)) p q
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      simpa only [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
        using layerArcs_normalize G (show 0 < 2 * h by omega) p q
    apply hasPoincareBound_equiv e (normalizeArcs G' (4 * h))
    rw [hnorm]
    exact layerWalk_hasPoincareBound P hnP hsP hcP (by linarith only [hβ]) (hb a)

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ExpanderOrders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arbitrarily large dyadic graph orders

Section 5.3 of *VP and VNP differ over every field* iterates a fixed port graph
and then removes loops by doubling. A real line in the target class forces
each resulting multigraph to be connected.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {T : Type*} (Y : T → Type*) [∀ a, PseudoMetricSpace (Y a)]
  [∀ a, CompleteSpace (Y a)] [∀ a, Nonempty (Y a)]

/-- A port graph of dyadic order and degree yields connected, loopless
multigraphs of unbounded dyadic order, with one degree and one Poincaré
bound for all orders and targets. -/
theorem exists_expander_orders {s e n : ℕ} (hs : 0 < s) (hn : 0 < n)
    (H : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℕ) (hHs : ∀ i j, H i j = H j i)
    (hHr : ∀ i, ∑ j, H i j = 2 ^ e) {β : ℝ} (hβ : 1 ≤ β)
    (ht : 1776 * β ≤ 2 * (n : ℝ))
    (hdiv : (2 * n) * (2 * (2 * 2 ^ e)) ^ (2 * n) ∣ 2 ^ s)
    (hcat : ∀ a, HasCATZeroSegments (Y a))
    (hH : ∀ a, HasPoincareBound (Y a) (normalizeArcs H (2 ^ e)) β)
    (realTarget : T) (embed : ℝ → Y realTarget)
    (h_embed : ∀ a b, dist (embed a) (embed b) = dist a b) (minimum : ℕ) :
    ∃ o : ℕ, minimum ≤ 2 ^ o ∧
      ∃ G : Matrix (Fin (2 ^ o)) (Fin (2 ^ o)) ℕ, (∀ i j, G i j = G j i) ∧
        (∀ i, G i i = 0) ∧ (∀ i, ∑ j, G i j = 2 ^ (e + 2)) ∧
        (∀ i j, Relation.ReflTransGen (fun a b ↦ 0 < G a b) i j) ∧
        ∀ a, HasPoincareBound (Y a) (normalizeArcs G (2 ^ (e + 2))) (6 + 12 * (444 * β)) := by
  have order : 2 * (2 ^ s) ^ minimum = 2 ^ (s * minimum + 1) := by
    rw [pow_succ, pow_mul, Nat.mul_comm]
  have degree : 4 * 2 ^ e = 2 ^ (e + 2) := by
    rw [pow_add, Nat.mul_comm, show (2 : ℕ) ^ 2 = 4 by decide]
  have hmin : minimum ≤ 2 ^ (s * minimum + 1) := by
    apply minimum.lt_two_pow_self.le.trans
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_le_mul_right minimum (show 1 ≤ s from hs)
    omega
  have doubled := exists_looplessCloudGraph Y (by positivity) (by positivity) hn
    H hHs hHr hβ ht hdiv hcat hH minimum
  rw [order, degree] at doubled
  obtain ⟨G, hsymm, hregular, hloop, hbound⟩ := doubled
  refine ⟨s * minimum + 1, hmin, G, hsymm, hloop, hregular, ?_, hbound⟩
  let P := normalizeArcs G (2 ^ (e + 2))
  have hsep : 0 < dist (embed 0) (embed 1) := by rw [h_embed]; norm_num [Real.dist_eq]
  have nonnegP (i j) : 0 ≤ P i j := by unfold P normalizeArcs; positivity
  have symmP (i j) : P i j = P j i := by simp only [P, normalizeArcs, hsymm i j]
  intro i j
  apply Relation.ReflTransGen.mono _ i j <|
    reachable_of_poincare (embed 0) (embed 1) hsep P nonnegP symmP (hbound realTarget) i j
  intro a b hab
  have hpos : (0 : ℝ) < G a b := (div_pos_iff_of_pos_right (by positivity)).mp hab
  exact_mod_cast hpos

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpanningStar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_diagonal_fin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_diagonal_zero _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diameter of a spectral configuration on all parties

A star joining a central party to every party restricts to the all-parties
diagonal. The loop at the central party has spectral wire distance zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

open scoped NNReal

variable {k : Type u} {J : Type v} [Fintype J]

/-- At each party keep the basis vectors whose incident wire labels are all
the output coordinate. Along a spanning star these restrictions impose the
all-parties diagonal. -/
theorem starNetwork_restricts_diagonal [CommSemiring k] {E : Type*} [Fintype E]
    (center : J) (leaf : E → J) (hcover : Function.Surjective leaf)
    (I : Type w) [Fintype I] :
    Restricts (wireNetwork (k := k) (fun _ ↦ center) leaf (fun _ ↦ I)) (diagonal I) := by
  classical
  let W := wireNetwork (k := k) (fun _ : E ↦ center) leaf (fun _ ↦ I)
  let select (j : J) (i : I) : W.Basis j := ⟨fun _ _ ↦ i, fun _ _ ↦ i⟩
  refine ⟨_, (applyLocal_pullback select W.coeff).trans ?_⟩
  funext x
  simp only [W, select, wireNetwork, diagonal]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨x center, fun j ↦ by obtain ⟨e, rfl⟩ := hcover j; exact (h e).symm⟩
  · rintro ⟨i, hi⟩ e
    exact (hi center).trans (hi (leaf e)).symm

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)

/-- The total wire distance along the spanning star is at least one. -/
theorem one_le_sum_wireDistance (center : J) : 1 ≤ ∑ j, F.wireDistance center j := by
  have : Nonempty J := ⟨center⟩
  let leaf := (Fintype.equivFin J).symm
  have h := F.monotone (starNetwork_restricts_diagonal (k := k) center leaf leaf.surjective (Fin 2))
  rw [F.value_diagonal_fin, F.value_wireNetwork] at h
  have hprod : (2 : ℝ) ≤ ∏ i, F.wireDimension center (leaf i) 2 := by
    change (2 : ℝ) ≤ ∏ i, (F.value (wire center (leaf i) (Fin 2)) : ℝ)
    exact_mod_cast h
  have hpos (j : J) : 0 < F.wireDimension center j 2 :=
    zero_lt_one.trans_le (F.one_le_wireDimension center j (by decide))
  have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hprod
  rw [Real.log_prod fun i _ ↦ (hpos (leaf i)).ne',
    leaf.sum_comp (fun j ↦ Real.log (F.wireDimension center j 2))] at hlog
  simp only [wireDistance, ← Finset.sum_div]
  exact (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

include F in
/-- A nonempty party set admitting a spectral point has at least two parties.
For a singleton, the star sum would vanish. -/
theorem nontrivial_parties [Nonempty J] : Nontrivial J := by
  by_contra! h
  have : Subsingleton J := h
  let center : J := Classical.ofNonempty
  have hzero (j : J) : F.wireDistance center j = 0 := by
    rw [Subsingleton.elim center j, F.wireDistance_self]
  simpa only [hzero, Finset.sum_const_zero, not_le.mpr zero_lt_one] using
    F.one_le_sum_wireDistance center

/-- The sharp normalization bound for the diameter of any configuration whose
labels cover all parties. -/
theorem inv_card_sub_one_le_wire_diameter {ι : Type*} [Fintype ι] [Nonempty ι]
    (label : ι → J) (hlabel : Function.Surjective label) (hcard : 1 < Fintype.card J) :
    1 / ((Fintype.card J : ℝ) - 1) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2)) := by
  classical
  let c : ι := Classical.ofNonempty
  let center := label c
  let diam := Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
  have hdist (j : J) : F.wireDistance center j ≤ diam := by
    obtain ⟨i, rfl⟩ := hlabel j
    exact Finset.le_sup' (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
      (Finset.mem_univ (c, i))
  have hpos : (0 : ℝ) < Fintype.card J - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  apply (div_le_iff₀ hpos).mpr
  calc
    1 ≤ ∑ j, F.wireDistance center j := F.one_le_sum_wireDistance center
    _ = ∑ j ∈ Finset.univ.erase center, F.wireDistance center j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ center), F.wireDistance_self, add_zero]
    _ ≤ ∑ _j ∈ Finset.univ.erase center, diam := Finset.sum_le_sum fun j _ ↦ hdist j
    _ = diam * ((Fintype.card J : ℝ) - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ center),
        Finset.card_univ, mul_comm]

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectrumCompactness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness of the tensor spectrum

Section 2 of *VP and VNP differ over every field* uses the topology of
pointwise convergence on spectral points. Their defining equations and
restriction inequalities cut out a closed subset of a product of compact
intervals. The upper endpoints are the coordinate rank bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

open scoped NNReal
open Set

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- The defining conditions of spectral points are closed under pointwise limits. -/
theorem isClosed_range_value : IsClosed (range (value (k := k) (J := J))) := by
  let A := Tensor.{u,v,0} k J
  have hrange : range (value (k := k) (J := J)) =
      {f : A → ℝ≥0 | (∀ Y X, Restricts Y X → f X ≤ f Y) ∧ f unit = 1 ∧
        (∀ T, T.coeff = 0 → f T = 0) ∧
        (∀ T U, f (directSum T U) = f T + f U) ∧
        (∀ T U, f (tensorProduct T U) = f T * f U)} := by
    ext f
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨fun _ _ h ↦ F.monotone h, F.value_unit, F.value_zero,
        F.value_directSum, F.value_tensorProduct⟩
    · rintro ⟨hm, hu, hz, hs, hp⟩
      exact ⟨⟨f, fun {Y X} ↦ hm Y X, hu, hz, hs, hp⟩, rfl⟩
  rw [hrange]
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun Y ↦ isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply X) (continuous_apply Y)).inter ?_
  refine (isClosed_eq (continuous_apply unit) continuous_const).inter ?_
  refine (isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply T) continuous_const).inter ?_
  exact (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
    (continuous_apply (directSum T U)) ((continuous_apply T).add (continuous_apply U))).inter
    (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
      (continuous_apply (tensorProduct T U)) ((continuous_apply T).mul (continuous_apply U)))

/-- The spectrum of tensors on a finite nonempty party set is compact for the
topology of pointwise convergence. -/
theorem isCompact_range_value [Nonempty J] : IsCompact (range (value (k := k) (J := J))) := by
  let bound (T : Tensor.{u,v,0} k J) : ℝ≥0 := ↑(∏ j, Fintype.card (T.Basis j) : ℕ)
  have hc := isCompact_pi_infinite (fun T ↦ isCompact_Icc (a := (0 : ℝ≥0)) (b := bound T))
  apply hc.of_isClosed_subset isClosed_range_value
  rintro _ ⟨F, rfl⟩ T
  exact ⟨zero_le, F.value_le_basis_product T⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ConfigurationLimits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Limits of scaled finite spectral configurations

The compactness step in Lemma 2.3 uses a positive lower bound on the diameter
of a normalized configuration. For a fixed set of `k ≥ 2` used parties, the
spanning-tree estimate supplies the lower bound `1 / (k - 1)`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Set
open scoped Topology

/-- A nonzero coordinatewise limit of scaled configurations is realized by a
point of the same compact spectrum at a positive scale. The coordinates can
be the ordered pairs of a finite label set. -/
theorem exists_scaled_configuration_limit {ι K : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace K] {spectrum : Set K} (hcompact : IsCompact spectrum)
    (wire : K → ι → ℝ) (hwire : ∀ i, Continuous (fun k ↦ wire k i))
    {x : ℕ → K} {r : ℕ → ℝ} (hx : ∀ m, x m ∈ spectrum) (hr : ∀ m, 0 ≤ r m)
    {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty (wire (x m)))
    {v : ι → ℝ} (hv : v ≠ 0)
    (hlim : ∀ i, Tendsto (fun m ↦ r m * wire (x m) i) atTop (𝓝 (v i))) :
    ∃ k ∈ spectrum, ∃ t : ℝ, 0 < t ∧ ∀ i, t * wire k i = v i := by
  classical
  let diameter (y : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  have hdiam : Tendsto (fun m ↦ diameter (fun i ↦ r m * wire (x m) i)) atTop
      (𝓝 (diameter v)) :=
    Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ ↦ hlim i
  obtain ⟨U, hU⟩ := hdiam.bddAbove_range
  have hscale (m : ℕ) : r m ∈ Icc 0 (U / δ) := by
    obtain ⟨i, hi, hiδ⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp (hnorm m)
    refine ⟨hr m, (le_div_iff₀ hδ).2 ?_⟩
    calc
      r m * δ ≤ r m * wire (x m) i := mul_le_mul_of_nonneg_left hiδ (hr m)
      _ ≤ diameter (fun j ↦ r m * wire (x m) j) := Finset.le_sup' (fun j ↦ r m * wire (x m) j) hi
      _ ≤ U := hU ⟨m, rfl⟩
  let realize (p : K × ℝ) : ι → ℝ := fun i ↦ p.2 * wire p.1 i
  have hrealize : Continuous realize := continuous_pi fun i ↦
    continuous_snd.mul ((hwire i).comp continuous_fst)
  have hclosed : IsClosed (realize '' (spectrum ×ˢ Icc 0 (U / δ))) :=
    ((hcompact.prod isCompact_Icc).image hrealize).isClosed
  have hmem := hclosed.mem_of_tendsto (tendsto_pi_nhds.mpr hlim) <|
    Eventually.of_forall fun m ↦ ⟨(x m, r m), ⟨hx m, hscale m⟩, rfl⟩
  obtain ⟨⟨k, t⟩, ⟨hk, ht⟩, heq⟩ := hmem
  refine ⟨k, hk, t, lt_of_le_of_ne ht.1 ?_, fun i ↦ congrFun heq i⟩
  rintro rfl
  apply hv
  funext i
  simpa [realize] using congrFun heq.symm i

end Spectral

namespace WireTensor.SpectralPoint

open Filter Set
open scoped NNReal Topology

universe u v

variable {k : Type u} [Field k] {J : Type v} [Fintype J] [Nonempty J]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A nonzero coordinatewise limit of normalized configurations on fixed
parties is realized on the same parties. Labels may repeat. -/
theorem exists_wire_configuration_limit (label : ι → J) (F : ℕ → SpectralPoint k J)
    {r : ℕ → ℝ} (hr : ∀ m, 0 ≤ r m) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ (F m).wireDistance (label i.1) (label i.2)))
    {d : ι × ι → ℝ} (hd : d ≠ 0)
    (hlim : ∀ i : ι × ι, Tendsto (fun m ↦ r m * (F m).wireDistance (label i.1) (label i.2))
      atTop (𝓝 (d i))) :
    ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
      t * G.wireDistance (label i.1) (label i.2) = d i := by
  let extended (g : Tensor.{u,v,0} k J → ℝ≥0) (i : ι × ι) :=
    Real.logb 2 (max 1 (g (wire (label i.1) (label i.2) (Fin 2)) : ℝ))
  have hcontinuous (i : ι × ι) : Continuous (extended · i) := by
    let W := wire (k := k) (label i.1) (label i.2) (Fin 2)
    have hW : Continuous (fun g : Tensor.{u,v,0} k J → ℝ≥0 ↦ (g W : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_apply W)
    exact (continuous_const.max hW).logb
      fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'
  have hdist (G : SpectralPoint k J) (i : ι × ι) :
      extended G.value i = G.wireDistance (label i.1) (label i.2) := by
    change Real.logb 2 (max 1 (G.wireDimension (label i.1) (label i.2) 2)) = _
    rw [max_eq_right (G.one_le_wireDimension _ _ (by decide))]
    rfl
  obtain ⟨_, ⟨G, rfl⟩, t, ht, hGt⟩ := VPVNP.Spectral.exists_scaled_configuration_limit
    (isCompact_range_value (k := k) (J := J)) extended hcontinuous
    (x := fun m ↦ (F m).value) (fun m ↦ mem_range_self (F m)) hr hδ
    (by simpa only [hdist] using hnorm) hd (by simpa only [hdist] using hlim)
  exact ⟨G, t, ht, by simpa only [hdist] using hGt⟩

omit [Fintype ι] in
/-- After normalization on the used parties, there are finitely many label
patterns. One pattern occurs along an infinite subsequence, so its spectrum
realizes the nonzero limiting configuration. -/
theorem realizes_limit_of_finite_patterns [Finite ι] {P : Type*} [Finite P] (parties : P → Type v)
    [∀ p, Fintype (parties p)] (labels : ∀ p, ι → parties p)
    (hcover : ∀ p, Function.Surjective (labels p)) {d : ι × ι → ℝ} (hd : d ≠ 0)
    (seq : ℕ → ι × ι → ℝ) (hseq : ∃ᶠ m in atTop, ∃ p, Realizes k (labels p) (seq m))
    (hlim : ∀ i, Tendsto (fun m ↦ seq m i) atTop (𝓝 (d i))) :
    ∃ p, Realizes k (labels p) d := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := frequently_exists.mp hseq
  obtain ⟨φ, hφ, hreal⟩ := extraction_of_frequently_atTop hp
  choose G r hr heq using hreal
  have : Nonempty (parties p) := ⟨labels p Classical.ofNonempty⟩
  have hsub (i : ι × ι) : Tendsto
      (fun m ↦ r m * (G m).wireDistance (labels p i.1) (labels p i.2)) atTop (𝓝 (d i)) :=
    ((hlim i).comp hφ.tendsto_atTop).congr fun m ↦ (heq m i).symm
  have hcard := Fintype.one_lt_card_iff_nontrivial.mpr (G 0).nontrivial_parties
  have hden : 0 < (Fintype.card (parties p) : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  exact ⟨p, exists_wire_configuration_limit (labels p) G (fun m ↦ (hr m).le)
    (one_div_pos.mpr hden) (fun m ↦ (G m).inv_card_sub_one_le_wire_diameter _ (hcover p) hcard)
    hd hsub⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralRelabel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relabeling the parties of a spectral point

In Lemma 2.3 of *VP and VNP differ over every field*, the parties used by a
fixed pattern of labels are identified across different realizations. A
bijection of party sets transports all local restrictions and both tensor
operations, so it gives a spectral point with the corresponding wire distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v v' w

namespace WireTensor

variable {k : Type u} {J : Type v} {R : Type v'}

section
variable [CommSemiring k] [Fintype J] [Fintype R]

omit [Fintype R] in
private theorem relabelTensor_wire (e : J ≃ R) (a b : J) (I : Type w) [Fintype I] :
    Restricts (relabelTensor e (wire (k := k) (e a) (e b) I)) (wire a b I) ∧
    Restricts (wire (k := k) a b I) (relabelTensor e (wire (e a) (e b) I)) := by
  let q (j a : J) : (j = a → I) ≃ (e j = e a → I) :=
    { toFun := fun f h ↦ f (e.injective h)
      invFun := fun f h ↦ f (congrArg e h)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex (fun j ↦ (q j a).prodCongr (q j b))
  intro x
  let B (r : R) := (r = e a → I) × (r = e b → I)
  let y (j : J) : B (e j) := (q j a (x j).1, q j b (x j).2)
  classical
  change (if (x a).1 rfl = (x b).2 rfl then (1 : k) else 0) =
    if (Equiv.piCongrLeft B e y (e a)).1 rfl = (Equiv.piCongrLeft B e y (e b)).2 rfl then 1 else 0
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  rfl
end

namespace SpectralPoint
variable [Field k] [Fintype J] [Fintype R]

/-- Wire distances follow the party labels under a bijection. -/
theorem wireDistance_relabel (F : SpectralPoint k J) (e : R ≃ J) (a b : R) :
    (F.relabel e).wireDistance a b = F.wireDistance (e a) (e b) := by
  have h := relabelTensor_wire (k := k) e.symm (e a) (e b) (Fin 2)
  simp only [Equiv.symm_apply_apply] at h
  exact congrArg (fun v : NNReal ↦ Real.log v / Real.log 2) (F.value_eq_of_mutual h)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SubpartyNormalization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_le_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalizing a spectral point on fewer parties

Lemma 2.3 of *VP and VNP differ over every field* embeds tensors on the used
parties by trivial legs outside them. Raising the old values to the reciprocal
of the embedded diagonal exponent makes their direct sums additive and thus
defines a spectral point on the smaller set.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {I : Type v} {O : Type w} [Field k] [Fintype I] [Nonempty I]
  [Fintype O] (F : SpectralPoint k (I ⊕ O))

omit [Nonempty I] in
/-- Keeping an old wire and adding trivial legs agrees with the same wire
between the included endpoints. -/
private theorem trivialExtension_wire (a b : I) (D : Type) [Fintype D] :
    Restricts (trivialExtension O (wire (k := k) a b D)) (wire (.inl a) (.inl b) D) ∧
    Restricts (wire (.inl a) (.inl b) D) (trivialExtension O (wire (k := k) a b D)) := by
  let e (j : I ⊕ O) :
      (wire (k := k) (Sum.inl a) (Sum.inl b) D).Basis j ≃
        (trivialExtension O (wire (k := k) a b D)).Basis j :=
    match j with
    | .inl i =>
      { toFun := fun x ↦ ⟨fun h ↦ x.1 (congrArg Sum.inl h), fun h ↦ x.2 (congrArg Sum.inl h)⟩
        invFun := fun x ↦ ⟨fun h ↦ x.1 (Sum.inl.inj h), fun h ↦ x.2 (Sum.inl.inj h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    | .inr o =>
      { toFun := fun _ ↦ .unit
        invFun := fun _ ↦ ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
        left_inv := fun x ↦ Prod.ext (funext fun h ↦ nomatch h) (funext fun h ↦ nomatch h)
        right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro c
  rfl

/-- Each wire on the used parties is a restriction of their local diagonal. -/
theorem wireDistance_le_subpartyExponent (a b : I) :
    F.wireDistance (.inl a) (.inl b) ≤ F.subpartyExponent := by
  have hval : F.wireDimension (.inl a) (.inl b) 2 ≤ F.embeddedValue 2 := by
    change (F.value (wire (.inl a) (.inl b) (Fin 2)) : ℝ) ≤
      F.value (trivialExtension O (diagonal (Fin 2)))
    rw [← F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2))]
    exact F.monotone (trivialExtension_restricts (diagonal_restricts_wire a b (Fin 2)))
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : 1 < (2 : ℝ))).le
  exact Real.log_le_log (zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide))) hval

/-- All wire distances are scaled by the same positive reciprocal diagonal
exponent upon passing to the smaller spectrum. -/
theorem subpartyNormalization_wireDistance (hpos : 0 < F.subpartyExponent) (a b : I) :
    (F.subpartyNormalization hpos).wireDistance a b =
      F.wireDistance (.inl a) (.inl b) / F.subpartyExponent := by
  change Real.log ((F.subpartyNormalization hpos).value (wire a b (Fin 2))) / Real.log 2 =
    (Real.log (F.value (wire (.inl a) (.inl b) (Fin 2))) / Real.log 2) / F.subpartyExponent
  rw [subpartyNormalization_value, F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2)),
    NNReal.coe_rpow, Real.log_rpow]
  · ring
  · exact zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide : 0 < 2))

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ConfigurationClosure
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closure of finite wire configurations under coordinatewise limits

Any assignment of the finite label set to ambient parties factors through a
surjection onto a numbered set of used parties. Their numbering may vary, but
there are only finitely many possible numbers and maps. Separating the used
parties from their complement allows the spectrum to be normalized on them.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open Filter Set
open scoped Topology

private theorem exists_party_pattern {ι J : Type*} [Fintype ι] (f : ι → J) :
    ∃ p : PartyPattern ι, ∃ e : (Fin p.1.val ⊕ ((Set.range f)ᶜ : Set J)) ≃ J,
      ∀ i, e (.inl (p.2.1 i)) = f i := by
  classical
  let used := Set.range f
  let : Fintype used := Fintype.ofFinite used
  let e := Fintype.equivFin used
  let g := e ∘ Set.rangeFactorization f
  have hg : Function.Surjective g := e.surjective.comp Set.rangeFactorization_surjective
  have hcard : Fintype.card used ≤ Fintype.card ι :=
    Fintype.card_le_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  refine ⟨⟨⟨Fintype.card used, by omega⟩, g, hg⟩,
    (Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.Set.sumCompl used), ?_⟩
  intro i
  simp [g, used]

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

private theorem normalize_realization {d : ι → ι → ℝ} (w : WireRealization k d)
    {a b : ι} (hab : d a b ≠ 0) :
    ∃ p : PartyPattern ι, SpectralPoint.Realizes k p.2.1 (fun i ↦ d i.1 i.2) := by
  classical
  obtain ⟨p, e, he⟩ := exists_party_pattern w.label
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  let : Fintype ((range w.label)ᶜ : Set w.Parties) := Fintype.ofFinite _
  let H := w.spectrum.relabel e
  have hwire (i j : ι) : H.wireDistance (.inl (p.2.1 i)) (.inl (p.2.1 j)) =
      w.spectrum.wireDistance (w.label i) (w.label j) := by
    rw [show H = w.spectrum.relabel e from rfl, w.spectrum.wireDistance_relabel, he, he]
  have hpos : 0 < H.subpartyExponent := by
    have hw : 0 < w.spectrum.wireDistance (w.label a) (w.label b) := by
      refine lt_of_le_of_ne (w.spectrum.wireDistance_nonneg _ _) ?_
      intro hz
      exact hab (by rw [w.distances, ← hz, mul_zero])
    rw [← hwire] at hw
    exact hw.trans_le (H.wireDistance_le_subpartyExponent _ _)
  refine ⟨p, H.subpartyNormalization hpos, w.scale * H.subpartyExponent,
    mul_pos w.scale_pos hpos, ?_⟩
  rintro ⟨i, j⟩
  dsimp only
  rw [H.subpartyNormalization_wireDistance hpos, hwire, w.distances]
  field_simp [hpos.ne']

omit [Fintype ι] in
/-- Lemma 2.3. A coordinatewise limit of realizable wire configurations on a
fixed finite label set is realizable at a common positive scale. -/
theorem RealizableUpToScale.limit [Finite ι] {d : ι → ι → ℝ} (seq : ℕ → ι → ι → ℝ)
    (hseq : ∀ m, RealizableUpToScale k (seq m))
    (hlim : ∀ i j, Tendsto (fun m ↦ seq m i j) atTop (𝓝 (d i j))) : RealizableUpToScale k d := by
  classical
  let := Fintype.ofFinite ι
  by_cases hzero : ∀ i j, d i j = 0
  · obtain ⟨w⟩ := hseq 0
    let center : w.Parties := Classical.ofNonempty
    exact ⟨{
      Parties := w.Parties
      spectrum := w.spectrum
      label := fun _ ↦ center
      scale := 1
      scale_pos := zero_lt_one
      distances := fun i j ↦ by rw [hzero, w.spectrum.wireDistance_self, mul_zero] }⟩
  obtain ⟨a, ha⟩ := not_forall.mp hzero
  obtain ⟨b, hab⟩ := not_forall.mp ha
  have : Nonempty ι := ⟨a⟩
  have hd : (fun i : ι × ι ↦ d i.1 i.2) ≠ 0 := fun h ↦ hab (congrFun h (a, b))
  have hpatterns : ∃ᶠ m in atTop, ∃ p : PartyPattern ι,
      SpectralPoint.Realizes k p.2.1 (fun i ↦ seq m i.1 i.2) := by
    apply ((hlim a b).eventually_ne hab).frequently.mono
    intro m hm
    obtain ⟨w⟩ := hseq m
    exact normalize_realization w hm
  obtain ⟨p, G, t, ht, heq⟩ := SpectralPoint.realizes_limit_of_finite_patterns
    (fun p : PartyPattern ι ↦ Fin p.1.val) (fun p ↦ p.2.1) (fun p ↦ p.2.2)
    hd (fun m i ↦ seq m i.1 i.2) hpatterns (fun i ↦ hlim i.1 i.2)
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  have : Nontrivial (Fin p.1.val) := G.nontrivial_parties
  exact ⟨{
    Parties := Fin p.1.val
    spectrum := G
    label := p.2.1
    scale := t
    scale_pos := ht
    distances := fun i j ↦ (heq (i, j)).symm }⟩

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ConfigurationCompletion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instCountableA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizable configurations in completions and limits of rescaled arrays

In Corollary 2.5 and Lemma 4.1 of *VP and VNP differ over every field*,
realizability of finite configurations passes to the metric completion.
Corollary 5.2 uses the same closedness to turn failure to realize the
distances of a cube into uniform exclusion over a class of metric spaces.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RealizableUpToScale

open Filter Set
open scoped Topology

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- The coordinatewise closed set of realizable distance matrices on a
fixed finite label set. -/
theorem isClosed : IsClosed {d : ι → ι → ℝ | RealizableUpToScale k d} :=
  IsSeqClosed.isClosed fun x _ hx hlim ↦ RealizableUpToScale.limit x hx
    fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j

end WireTensor.RealizableUpToScale

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_FractionalGeodesic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geodesics from unique fractional points

In Corollary 2.5 of *VP and VNP differ over every field*, fractional points are
characterized by their distances to the two endpoints. Uniqueness for every pair of
endpoints makes these fractional points a constant-speed geodesic.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [MetricSpace X]

/-- Unique fractional points determine a constant-speed segment between each pair. -/
theorem exists_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃ g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  choose g hg using fun t => (h a b t).exists
  have ordered (s t : unitInterval) (hst : (s : ℝ) ≤ t) :
      dist (g s) (g t) = ((t : ℝ) - s) * dist a b := by
    rcases lt_or_eq_of_le hst with hlt | heq
    · have ht : (t : ℝ) ≠ 0 := ne_of_gt (lt_of_le_of_lt s.property.1 hlt)
      let u : unitInterval := ⟨(s : ℝ) / t, unitInterval.div_mem s.property.1 t.property.1 hst⟩
      obtain ⟨z, hl, hr⟩ := (h a (g t) u).exists
      have hzleft : dist a z = (s : ℝ) * dist a b := by
        rw [hl, (hg t).1]
        change (s : ℝ) / t * ((t : ℝ) * _) = _
        field_simp
      have hzstep : dist z (g t) = ((t : ℝ) - s) * dist a b := by
        rw [hr, (hg t).1]
        change (1 - (s : ℝ) / t) * ((t : ℝ) * _) = _
        field_simp
      have hzright : dist z b = (1 - (s : ℝ)) * dist a b := by
        have upper := dist_triangle z (g t) b
        rw [hzstep, (hg t).2] at upper
        have lower := dist_triangle a z b
        rw [hzleft] at lower
        linarith only [upper, lower]
      rwa [(h a b s).unique ⟨hzleft, hzright⟩ (hg s)] at hzstep
    · have : s = t := Subtype.ext heq
      subst t
      simp
  refine ⟨g, ?_, ?_, fun s t => ?_⟩
  · exact (eq_of_dist_eq_zero (by simpa using (hg 0).1)).symm
  · exact eq_of_dist_eq_zero (by simpa using (hg 1).2)
  · rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [ordered s t hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    · rw [dist_comm, ordered t s hts, abs_of_nonneg (sub_nonneg.mpr hts)]

/-- A constant-speed segment is Lipschitz, hence continuous. -/
theorem continuous_of_constantSpeed (a b : X) {g : unitInterval → X}
    (h : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) : Continuous g := by
  apply (LipschitzWith.continuous (K := nndist a b))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (g s) (g t) ≤ dist a b * dist (s : ℝ) (t : ℝ)
  rw [h, Real.dist_eq, mul_comm]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RealizedTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport in spaces whose finite configurations are realized

Corollary 2.5 applies the spectral wire transport inequality to the four
endpoints and the two fractional points in one joint realization. Its
common positive scale cancels in both the fractional distances and the
transport bound.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {k : Type*} [Field k]

/-- The six-point wire inequality implies the same inequality in any space
whose finite configurations are spectral up to scale. -/
theorem fractionTransport_of_realizable {X : Type*} [PseudoMetricSpace X]
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hX : RealizableConfigurations k X) : FractionTransport X := by
  intro a b c d x y t ht₀ ht₁ hx hy
  let p : Fin 6 → X := ![a,b,c,d,x,y]
  obtain ⟨w⟩ := hX 6 p
  let D (i j : Fin 6) := w.spectrum.wireDistance (w.label i) (w.label j)
  have eqD (i j : Fin 6) : dist (p i) (p j) = w.scale * D i j := w.distances _ _
  have fract {i j z : Fin 6} (h : AtFraction (p i) (p j) t (p z)) :
      @AtFraction _ w.spectrum.wirePseudoMetric (w.label i) (w.label j) t (w.label z) := by
    obtain ⟨hl, hr⟩ := h
    rw [eqD, eqD] at hl hr
    constructor
    · exact mul_left_cancel₀ w.scale_pos.ne' (hl.trans (mul_left_comm _ _ _))
    · exact mul_left_cancel₀ w.scale_pos.ne' (hr.trans (mul_left_comm _ _ _))
  have bound := hwire w.Parties w.spectrum ht₀ ht₁
    (fract (i := 0) (j := 1) (z := 4) hx) (fract (i := 2) (j := 3) (z := 5) hy)
  change D 4 5 ≤ (1-t) * D 0 2 + t * D 1 3 at bound
  change dist (p 4) (p 5) ≤ (1-t) * dist (p 0) (p 2) + t * dist (p 1) (p 3)
  rw [eqD, eqD, eqD]
  calc
    _ ≤ w.scale * ((1-t) * D 0 2 + t * D 1 3) := mul_le_mul_of_nonneg_left bound w.scale_pos.le
    _ = _ := by ring

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ExteriorLevelRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjacent exterior dimensions

Appendix A, equation (A.2), of *VP and VNP differ over every field* chooses
three adjacent exterior powers of a `Q`-dimensional space. Rounding the real
level `(Q + 1) / (1 + x)` approximates the target adjacent-dimension ratios
`x` and `1 / x` within a factor of four, including the extreme levels.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace ExteriorLevelRates

theorem choose_up_mul (Q b : ℕ) :
    Q.choose (b + 1) * (b + 1) = (Q - b) * Q.choose b := by
  simpa only [Nat.mul_comm (Q.choose b)] using Nat.choose_succ_right_eq Q b

theorem choose_down_mul {Q b : ℕ} (hb : 0 < b) (hQ : b ≤ Q) :
    Q.choose (b - 1) * (Q - b + 1) = b * Q.choose b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simpa only [Nat.add_one_sub_one, show Q - (a + 1) + 1 = Q - a by omega,
    Nat.mul_comm (a + 1)] using (Nat.choose_succ_right_eq Q a).symm

/-- The exact upward dimension ratio in (A.2). -/
theorem choose_up_ratio {Q b : ℕ} (hQ : b ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q - b : ℕ) : ℝ) / (b + 1) := by
  have h : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hQ
  apply (div_eq_div_iff h.ne' (by positivity)).2
  exact_mod_cast choose_up_mul Q b

/-- The exact downward dimension ratio in (A.2). -/
theorem choose_down_ratio {Q b : ℕ} (hb : 0 < b) (hQ : b ≤ Q) :
    (Q.choose (b - 1) : ℝ) / Q.choose b = (b : ℝ) / (((Q - b : ℕ) : ℝ) + 1) := by
  have h : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hQ
  apply (div_eq_div_iff h.ne' (by positivity)).2
  exact_mod_cast choose_down_mul hb hQ

private theorem ratio_bounds {a b y z : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hy : b ≤ y) (hy' : y ≤ b + 1) (hz : a ≤ z) (hz' : z ≤ a + 1) :
    z / y / 4 ≤ a / (b + 1) ∧ a / (b + 1) ≤ z / y := by
  constructor
  · calc
      z / y / 4 = (z / 2) / (2 * y) := by ring
      _ ≤ a / (b + 1) := div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact div_le_div₀ (by linarith) hz (by linarith) hy'

/-- Both adjacent binomial ratios attain their target to within a factor of four. -/
theorem level_bounds {Q : ℕ} {x : ℝ} (hQ : 2 ≤ Q) (hlo : 1 / Q ≤ x) (hhi : x ≤ Q) :
    let b := level Q x
    let up := (Q.choose (b + 1) : ℝ) / Q.choose b
    let down := (Q.choose (b - 1) : ℝ) / Q.choose b
    1 ≤ b ∧ b < Q ∧ (x / 4 ≤ up ∧ up ≤ x) ∧ (x⁻¹ / 4 ≤ down ∧ down ≤ x⁻¹) := by
  let b := level Q x
  let y : ℝ := (Q + 1) / (1 + x)
  let z : ℝ := Q + 1 - y
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hden : 0 < 1 + x := by linarith
  have hy : 1 ≤ y := (le_div_iff₀ hden).2 (by linarith)
  have hyQ : y ≤ Q := by
    have := (div_le_iff₀ (show 0 < (Q : ℝ) by linarith)).1 hlo
    exact (div_le_iff₀ hden).2 (by nlinarith)
  have hb : 1 ≤ b := le_min ((Nat.one_le_floor_iff y).2 hy) (by omega)
  have hbQ : b < Q := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hby : (b : ℝ) ≤ y := by
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
  have hyb : y ≤ b + 1 := by
    by_cases h : ⌊y⌋₊ ≤ Q - 1
    · change y ≤ (min ⌊y⌋₊ (Q - 1) : ℕ) + (1 : ℝ)
      rw [min_eq_left h]
      exact (Nat.lt_floor_add_one y).le
    · change y ≤ (min ⌊y⌋₊ (Q - 1) : ℕ) + (1 : ℝ)
      rw [min_eq_right (by omega), Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
      linarith
  have ha : (1 : ℝ) ≤ (Q - b : ℕ) := by exact_mod_cast (show 1 ≤ Q - b by omega)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have haz : ((Q - b : ℕ) : ℝ) ≤ z := by
    rw [Nat.cast_sub hbQ.le]; dsimp [z] <;> linarith
  have hza : z ≤ ((Q - b : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hbQ.le]; dsimp [z] <;> linarith
  have hxy : z / y = x := by
    apply (div_eq_iff (by linarith : y ≠ 0)).2
    have h : y * (1 + x) = Q + 1 := div_mul_cancel₀ _ hden.ne'
    dsimp [z] <;> nlinarith
  have hinv : y / z = x⁻¹ := by rw [← hxy, inv_div]
  refine ⟨hb, hbQ, ?_, ?_⟩
  · rw [choose_up_ratio hbQ.le, ← hxy]
    exact ratio_bounds ha hb' hby hyb haz hza
  · rw [choose_down_ratio hb hbQ.le, ← hinv]
    exact ratio_bounds hb' ha haz hza hby hyb

private theorem log_bounds {q v r : ℝ} (hq : 1 < q) (h : q ^ v / 4 ≤ r ∧ r ≤ q ^ v) :
    v - Real.logb q 4 ≤ Real.logb q r ∧ Real.logb q r ≤ v := by
  have hq' : 0 < q := by linarith
  have hp := Real.rpow_pos_of_pos hq' v
  have hlow := Real.logb_le_logb_of_le hq (by positivity) h.1
  have hhigh := Real.logb_le_logb_of_le hq (lt_of_lt_of_le (by positivity) h.1) h.2
  rw [Real.logb_div hp.ne' (by norm_num), Real.logb_rpow hq' hq.ne'] at hlow
  rw [Real.logb_rpow hq' hq.ne'] at hhigh
  exact ⟨hlow, hhigh⟩

/-- The error in each *unnormalized* logarithm is at most `logb q 4` for every positive `n`. -/
theorem powerLevel_log_bounds {q n : ℕ} {s : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hs₀ : -1 ≤ s) (hs₁ : s ≤ 1) :
    let Q := q ^ n
    let b := powerLevel q s n
    let up := Real.logb q ((Q.choose (b + 1) : ℝ) / Q.choose b)
    let down := Real.logb q ((Q.choose (b - 1) : ℝ) / Q.choose b)
    1 ≤ b ∧ b < Q ∧
      (s * n - Real.logb q 4 ≤ up ∧ up ≤ s * n) ∧
      ((-s) * n - Real.logb q 4 ≤ down ∧ down ≤ (-s) * n) := by
  have hQ : 2 ≤ q ^ n := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hn)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlo := Real.rpow_le_rpow_of_exponent_le hq'.le (by nlinarith : -(n : ℝ) ≤ s * n)
  have hhi := Real.rpow_le_rpow_of_exponent_le hq'.le (by nlinarith : s * n ≤ (n : ℝ))
  rw [Real.rpow_neg hq₀.le, Real.rpow_natCast, ← Nat.cast_pow, ← one_div] at hlo
  rw [Real.rpow_natCast, ← Nat.cast_pow] at hhi
  obtain ⟨hb, hbQ, hup, hdown⟩ := level_bounds hQ hlo hhi
  refine ⟨hb, hbQ, log_bounds hq' hup, log_bounds hq' ?_⟩
  rwa [neg_mul, Real.rpow_neg hq₀.le]

/-- The three exterior dimensions used in (A.2) are all positive. -/
theorem choose_adjacent_pos {Q b : ℕ} (hb : 1 ≤ b) (hbQ : b < Q) :
    0 < Q.choose b ∧ 0 < Q.choose (b + 1) ∧ 0 < Q.choose (b - 1) :=
  ⟨Nat.choose_pos hbQ.le, Nat.choose_pos hbQ, Nat.choose_pos (by omega)⟩

end ExteriorLevelRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral wire geometry and compression estimates

In Theorem 4.2 of *VP and VNP differ over every field*, the unit cube's basis
vertices have total distance `√(j * (j - 1))` to their centroid, for a group
of size `j`. Equation (4.5) uses two such groups and charges the wire between
their centroids in proportion to its length `√(1/s + 1/t)`. Lemma 6.2 uses
the squared-distance CAT(0) inequality to reduce the weighted energy of the
six-party wire motif. Appendix A.3 obtains its endpoint-coupling bound by
splitting a two-row cost table and shrinking the range of its column gaps.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

theorem splitTable_le (M : EndpointTable) (branch i j : Bool) :
    splitTable M branch i j ≤ M i j := by
  cases branch <;> cases i <;> simp [splitTable]

theorem columnGap_split (M : EndpointTable) (branch j : Bool) :
    columnGap (splitTable M branch) j = if branch then min (columnGap M j) (gapMidpoint M)
      else max (columnGap M j) (gapMidpoint M) := by
  cases branch
  · simp only [columnGap, splitTable, Bool.false_eq_true, ↓reduceIte, ← max_sub_sub_left,
      sub_sub_cancel]
  · simp only [columnGap, splitTable, ↓reduceIte, ← min_sub_sub_right, add_sub_cancel_left]

theorem splitTable_gapDifference (M : EndpointTable) (branch : Bool) :
    columnGap (splitTable M branch) false - columnGap (splitTable M branch) true =
      (columnGap M false - columnGap M true) / 2 := by
  have hmid : ∀ a b : ℝ, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
    intro a b hab
    constructor <;> linarith
  rcases le_total (columnGap M false) (columnGap M true) with hab | hba
  · obtain ⟨ha, hb⟩ := hmid _ _ hab
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring
  · have ha : (columnGap M false + columnGap M true) / 2 ≤ columnGap M false := by linarith
    have hb : columnGap M true ≤ (columnGap M false + columnGap M true) / 2 := by linarith
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring

theorem leafTable_le (M : EndpointTable) (path : List Bool) (i j : Bool) :
    leafTable M path i j ≤ M i j := by
  induction path generalizing M with
  | nil => rfl
  | cons branch rest ih => exact (ih (splitTable M branch)).trans (splitTable_le M branch i j)

/-- At a leaf the difference of the two column gaps is exactly the initial difference
multiplied by one half per split. -/
theorem leafTable_gapDifference (M : EndpointTable) (path : List Bool) :
    columnGap (leafTable M path) false - columnGap (leafTable M path) true =
      (columnGap M false - columnGap M true) * (1 / 2) ^ path.length := by
  induction path generalizing M with
  | nil => simp [leafTable]
  | cons branch rest ih =>
    rw [leafTable, ih, splitTable_gapDifference, List.length_cons, pow_succ]
    ring

/-- The gap in each column stays in the initial interval at every stage. -/
theorem leafTable_columnGap_mem (M : EndpointTable) (path : List Bool) {t : ℝ}
    (h : ∀ j, |columnGap M j| ≤ t) (j : Bool) : |columnGap (leafTable M path) j| ≤ t := by
  induction path generalizing M with
  | nil => exact h j
  | cons branch rest ih =>
    apply ih
    intro k
    have h₀ := abs_le.mp (h false)
    have h₁ := abs_le.mp (h true)
    have hmid : -t ≤ gapMidpoint M ∧ gapMidpoint M ≤ t := by
      unfold gapMidpoint
      constructor <;> linarith
    have hk := abs_le.mp (h k)
    rw [columnGap_split, abs_le]
    cases branch <;> simp [hk.1, hk.2, hmid.1, hmid.2]

private theorem coupling_mass₀_le_one {u v : ℝ} (π : EndpointCoupling u v) :
    π.mass false false ≤ 1 := by
  linarith only [π.row₀, π.row₁, π.nonneg false true, π.nonneg true false, π.nonneg true true]

/-- Equal marginals force the signed difference of joint masses to be a multiple of the
alternating table. Only the difference of the two column gaps contributes to its cost. -/
theorem coupling_cost_sub {u v : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable) :
    ρ.cost M - π.cost M = (ρ.mass false false - π.mass false false) *
      (columnGap M false - columnGap M true) := by
  let e := ρ.mass false false - π.mass false false
  have h₀₁ : ρ.mass false true = π.mass false true - e := by dsimp [e]; linarith only [ρ.row₀, π.row₀]
  have h₁₀ : ρ.mass true false = π.mass true false - e := by dsimp [e]; linarith only [ρ.col₀, π.col₀]
  have h₁₁ : ρ.mass true true = π.mass true true + e := by linarith only [ρ.row₁, π.row₁, h₁₀]
  simp only [EndpointCoupling.cost, columnGap, h₀₁, h₁₀, h₁₁, e]
  ring

/-- The scalar coupling estimate at depth `path.length` in Appendix A.3. In particular
`ρ` can be the independent coupling, while `π` may be any coupling of the endpoints. -/
theorem coupling_leaf_bound {u v t : ℝ} (ρ π : EndpointCoupling u v)
    (M : EndpointTable) (h : ∀ j, |columnGap M j| ≤ t) (path : List Bool) :
    ρ.cost (leafTable M path) ≤ π.cost M + 2 * t * (1 / 2) ^ path.length := by
  have hmass : |ρ.mass false false - π.mass false false| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [coupling_mass₀_le_one π, coupling_mass₀_le_one ρ,
      π.nonneg false false, ρ.nonneg false false]
  have hgap : |columnGap M false - columnGap M true| ≤ 2 * t := by
    exact (abs_sub _ _).trans (by linarith only [h false, h true])
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ path.length := by positivity
  have hleaf : π.cost (leafTable M path) ≤ π.cost M := by
    have hw (i j : Bool) := mul_le_mul_of_nonneg_left (leafTable_le M path i j) (π.nonneg i j)
    unfold EndpointCoupling.cost
    linarith only [hw false false, hw false true, hw true false, hw true true]
  have habs : |ρ.cost (leafTable M path) - π.cost (leafTable M path)| ≤
      2 * t * (1 / 2) ^ path.length := by
    rw [coupling_cost_sub, leafTable_gapDifference, abs_mul, abs_mul, abs_of_nonneg hpow]
    calc _ ≤ 1 * (2 * t * (1 / 2) ^ path.length) :=
            mul_le_mul hmass (mul_le_mul_of_nonneg_right hgap hpow) (by positivity) (by norm_num)
         _ = _ := one_mul _
  linarith only [hleaf, (le_abs_self _).trans habs]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CouplingAmplification
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplification of the endpoint-coupling estimate

Appendix A.3 of *VP and VNP differ over every field* bounds a wire value by a
binary tree of exterior decompositions. The finite exterior level estimate
controls each child's table with no asymptotic error. After summing the leaves,
the wire dimension tends to infinity at fixed depth, and then the depth tends
to infinity.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace SpectralGeometry

/-- At the chosen level both normalized crossing factors obey their target bounds for
each finite wire dimension `q ≥ 2`. -/
theorem couplingLevel_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {N : EndpointTable} (hgap : ∀ j, |columnGap N j| ≤ t) :
    let b := couplingLevel q t N
    1 ≤ b ∧ b < q ∧
      ((q.choose (b + 1) : ℝ) / q.choose b) ^ t ≤ (q : ℝ) ^ gapMidpoint N ∧
      ((q.choose (b - 1) : ℝ) / q.choose b) ^ t ≤ (q : ℝ) ^ (-gapMidpoint N) := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_le_one.trans hq₁
  have hmid : -t ≤ gapMidpoint N ∧ gapMidpoint N ≤ t := by
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hgap false)
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hgap true)
    unfold gapMidpoint
    constructor <;> linarith
  have hlo := Real.rpow_le_rpow_of_exponent_le hq₁
    ((le_div_iff₀ ht).2 (by simpa only [neg_one_mul] using hmid.1) :
      (-1 : ℝ) ≤ gapMidpoint N / t)
  have hhi := Real.rpow_le_rpow_of_exponent_le hq₁
    ((div_le_iff₀ ht).2 (by simpa only [one_mul] using hmid.2) : gapMidpoint N / t ≤ 1)
  rw [Real.rpow_neg hq₀, Real.rpow_one, ← one_div] at hlo
  rw [Real.rpow_one] at hhi
  obtain ⟨hb, hbq, hu, hd⟩ := ExteriorLevelRates.level_bounds hq hlo hhi
  refine ⟨hb, hbq, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity) hu.2 ht.le
    rwa [← Real.rpow_mul hq₀, div_mul_cancel₀ _ ht.ne'] at h
  · rw [← Real.rpow_neg hq₀] at hd
    have h := Real.rpow_le_rpow (by positivity) hd.2 ht.le
    rwa [← Real.rpow_mul hq₀, neg_mul, div_mul_cancel₀ _ ht.ne'] at h

/-- The normalized endpoint bounds at both children of an Appendix A.3 split. -/
theorem split_endpoint_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {N F : EndpointTable} (hgap : ∀ j, |columnGap N j| ≤ t)
    (hF₀ : ∀ i j, 0 ≤ F i j) (hF : ∀ i j, F i j ≤ (q : ℝ) ^ N i j)
    {G : Bool → EndpointTable} (hG : ∀ branch i j, G branch i j ≤ F i j)
    (hplus : ∀ j, G true false j ≤
      ((q.choose (couplingLevel q t N + 1) : ℝ) / q.choose (couplingLevel q t N)) ^ t * F true j)
    (hminus : ∀ j, G false true j ≤
      ((q.choose (couplingLevel q t N - 1) : ℝ) / q.choose (couplingLevel q t N)) ^ t * F false j)
    (branch i j : Bool) : G branch i j ≤ (q : ℝ) ^ splitTable N branch i j := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_lt_one.trans_le hq₁
  have hm : Monotone (fun r : ℝ ↦ (q : ℝ) ^ r) :=
    fun _ _ h ↦ Real.rpow_le_rpow_of_exponent_le hq₁ h
  obtain ⟨_, _, hup, hdown⟩ := couplingLevel_bounds hq ht hgap
  have hsame := (hG branch i j).trans (hF i j)
  cases branch <;> cases i
  · exact hsame
  · change G false true j ≤ (q : ℝ) ^ min (N true j) (N false j - gapMidpoint N)
    rw [hm.map_min]
    refine le_min hsame ?_
    rw [sub_eq_add_neg, Real.rpow_add hq₀, mul_comm]
    exact (hminus j).trans (mul_le_mul hdown (hF false j) (hF₀ false j) (by positivity))
  · change G true false j ≤ (q : ℝ) ^ min (N false j) (N true j + gapMidpoint N)
    rw [hm.map_min]
    refine le_min hsame ?_
    rw [Real.rpow_add hq₀, mul_comm]
    exact (hplus j).trans (mul_le_mul hup (hF true j) (hF₀ true j) (by positivity))
  · exact hsame

/-- The cost table at an appended child agrees with one more split of the current table. -/
theorem leafTable_append_child (M : EndpointTable) (p : List Bool) (b : Bool) :
    leafTable M (p ++ [b]) = splitTable (leafTable M p) b := by
  induction p generalizing M with
  | nil => rfl
  | cons c p ih => exact ih (splitTable M c)

/-- Propagating normalized endpoint estimates from the root to any path of the given depth. -/
theorem endpoint_tree_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (a : ℕ)
    (M : EndpointTable) (hgap : ∀ j, |columnGap M j| ≤ t) (F : List Bool → EndpointTable)
    (hF₀ : ∀ p i j, 0 ≤ F p i j) (hroot : ∀ i j, F [] i j ≤ (q : ℝ) ^ M i j)
    (hsame : ∀ p : List Bool, p.length < a → ∀ b i j, F (p ++ [b]) i j ≤ F p i j)
    (hplus : ∀ p : List Bool, p.length < a → ∀ j,
      let b := couplingLevel q t (leafTable M p)
      F (p ++ [true]) false j ≤ ((q.choose (b + 1) : ℝ) / q.choose b) ^ t * F p true j)
    (hminus : ∀ p : List Bool, p.length < a → ∀ j,
      let b := couplingLevel q t (leafTable M p)
      F (p ++ [false]) true j ≤ ((q.choose (b - 1) : ℝ) / q.choose b) ^ t * F p false j) :
    ∀ p : List Bool, p.length ≤ a → ∀ i j, F p i j ≤ (q : ℝ) ^ leafTable M p i j := by
  intro p
  induction p using List.reverseRecOn with
  | nil => exact fun _ ↦ hroot
  | append_singleton p b ih =>
    intro hp i j
    have hp' : p.length < a := by simpa using hp
    rw [leafTable_append_child]
    exact split_endpoint_bounds hq ht (leafTable_columnGap_mem M p hgap) (hF₀ p) (ih hp'.le)
      (G := fun b ↦ F (p ++ [b])) (hsame p hp') (hplus p hp') (hminus p hp') b i j

/-- The independent endpoint estimate (A.4) passes to normalized values because
its exponents sum to one. Applies to any coupling with these marginals. -/
theorem normalized_endpoint_product_bound {u v q D W : ℝ} (ρ : EndpointCoupling u v)
    {F N : EndpointTable} (hq : 0 < q) (hD : 0 < D) (hF₀ : ∀ i j, 0 ≤ F i j)
    (hW : W ≤ ∏ i, ∏ j, (F i j) ^ ρ.mass i j) (hF : ∀ i j, F i j / D ≤ q ^ N i j) :
    W / D ≤ q ^ ρ.cost N := by
  have hmass : (∑ i, ∑ j, ρ.mass i j) = 1 := by
    simp only [Fintype.sum_bool]
    linarith only [ρ.row₀, ρ.row₁]
  have hcost : (∑ i, ∑ j, N i j * ρ.mass i j) = ρ.cost N := by
    simp only [Fintype.sum_bool, EndpointCoupling.cost] <;> ring
  have hprod (x : ℝ) (hx : 0 < x) (p : EndpointTable) :
      (∏ i, ∏ j, x ^ p i j) = x ^ (∑ i, ∑ j, p i j) := by
    simp_rw [Real.rpow_sum_of_pos hx]
  calc W / D ≤ (∏ i, ∏ j, (F i j) ^ ρ.mass i j) / D := div_le_div_of_nonneg_right hW hD.le
       _ = ∏ i, ∏ j, (F i j / D) ^ ρ.mass i j := by
         simp_rw [Real.div_rpow (hF₀ _ _) hD.le, Finset.prod_div_distrib]
         rw [hprod D hD, hmass, Real.rpow_one]
       _ ≤ ∏ i, ∏ j, (q ^ N i j) ^ ρ.mass i j := by
         apply Finset.prod_le_prod
         · exact fun i _ ↦ Finset.prod_nonneg fun j _ ↦
             Real.rpow_nonneg (div_nonneg (hF₀ i j) hD.le) _
         · intro i _
           apply Finset.prod_le_prod
           · exact fun j _ ↦ Real.rpow_nonneg (div_nonneg (hF₀ i j) hD.le) _
           · exact fun j _ ↦ Real.rpow_le_rpow (div_nonneg (hF₀ i j) hD.le) (hF i j) (ρ.nonneg i j)
       _ = q ^ ρ.cost N := by
         simp_rw [← Real.rpow_mul hq.le]
         rw [hprod q hq, hcost]

/-- A depth-`a` tree with subadditive parent values and uniformly bounded leaf values. -/
private theorem binary_tree_bound (a : ℕ) (E : List Bool → ℝ) (B : ℝ)
    (hsplit : ∀ p : List Bool, p.length < a → E p ≤ E (p ++ [true]) + E (p ++ [false]))
    (hleaf : ∀ p : List Bool, p.length = a → E p ≤ B) : E [] ≤ (2 : ℝ) ^ a * B := by
  have descend (r : ℕ) (p : List Bool) (h : p.length + r = a) : E p ≤ (2 : ℝ) ^ r * B := by
    induction r generalizing p with
    | zero => simpa only [pow_zero, one_mul] using hleaf p (by omega)
    | succ r ih =>
      have hchild (b : Bool) : E (p ++ [b]) ≤ (2 : ℝ) ^ r * B :=
        ih _ (by simp only [List.length_append, List.length_singleton]; omega)
      calc E p ≤ E (p ++ [true]) + E (p ++ [false]) := hsplit p (by omega)
           _ ≤ (2 : ℝ) ^ r * B + 2 ^ r * B := add_le_add (hchild true) (hchild false)
           _ = (2 : ℝ) ^ (r + 1) * B := by rw [pow_succ]; ring
  exact descend a [] (by simp)

/-- The root is at most `2 ^ a` times the common coupling bound for the leaves. -/
theorem coupling_tree_bound {u v t q : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable)
    (hgap : ∀ j, |columnGap M j| ≤ t) (hq : 1 ≤ q) (a : ℕ) (E : List Bool → ℝ)
    (hsplit : ∀ p : List Bool, p.length < a → E p ≤ E (p ++ [true]) + E (p ++ [false]))
    (hleaf : ∀ p : List Bool, p.length = a → E p ≤ q ^ ρ.cost (leafTable M p)) :
    E [] ≤ (2 : ℝ) ^ a * q ^ (π.cost M + 2 * t * (1 / 2) ^ a) := by
  apply binary_tree_bound a E _ hsplit
  intro p hp
  apply (hleaf p hp).trans (Real.rpow_le_rpow_of_exponent_le hq ?_)
  simpa only [hp] using coupling_leaf_bound ρ π M hgap p

/-- A fixed dyadic prefactor vanishes from the exponential rate as the power tends to infinity.
The remaining error tends to zero as the precision index increases. -/
theorem le_of_dyadic_amplification {d cost t : ℝ}
    (h : ∀ a n : ℕ, 1 ≤ n → ((2 : ℝ) ^ n) ^ d ≤
      (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ (cost + 2 * t * (1 / 2) ^ a)) :
    d ≤ cost := by
  let rate (a : ℕ) := cost + 2 * t * (1 / 2 : ℝ) ^ a
  have hfixed (a : ℕ) : d ≤ rate a := by
    have hlim : Tendsto (fun n : ℕ ↦ (a : ℝ) / n + rate a) atTop (𝓝 (rate a)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).add_const (rate a)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hpow : ((2 : ℝ) ^ n) ^ d ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ rate a := h a n hn
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast 2 a,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_le_rpow_left_iff (by norm_num)] at hpow
    apply (mul_le_mul_iff_right₀ hn_pos).mp
    rw [mul_add, mul_comm _ (_ / _), div_mul_cancel₀ _ hn_pos.ne']
    exact hpow
  have hlim : Tendsto rate atTop (𝓝 cost) := by
    have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [rate] using (hhalf.const_mul (2 * t)).const_add cost
  exact ge_of_tendsto' hlim hfixed

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ExteriorLevels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractVector_contractVector_self _root_.Lemmata.FockCircuits.Fock.contractVector_one _root_.Lemmata.FockCircuits.Fock.contractVector_single _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.coordinateDual_single _root_.Lemmata.FockCircuits.Fock.createVector_apply _root_.Lemmata.FockCircuits.Fock.createVector_createVector_self _root_.Lemmata.FockCircuits.Fock.createVector_single _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalList_cons _root_.Lemmata.FockCircuits.Fock.normalList_nil _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_coeff _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_single _root_.Lemmata.FockCircuits.Fock.wickDerivative_cons _root_.Lemmata.FockCircuits.Fock.wickDerivative_nil _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite exterior levels for wire relocation

The two summands in Appendix A.2 factor through the neighboring exterior
levels. The restricted creation and contraction matrices retain the integral
anticommutation identity in their ordered subset bases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.ExteriorLevels

open Lemmata.FockCircuits

theorem indexSet_injective {Q b : ℕ} : Function.Injective (@indexSet Q b) := by
  intro s t h
  exact Subtype.ext (Finset.map_injective Fin.valEmbedding h)

variable (R : Type*) [CommRing R]

private theorem level_expansion {Q b : ℕ} (x : Fock R)
    (hx : x = 0 ∨ ∃ (γ : Level Q b) (c : R), x = c • Fock.basis R (indexSet γ)) :
    ∑ γ : Level Q b, (Fock.basis R).repr x (indexSet γ) • Fock.basis R (indexSet γ) = x := by
  classical
  rcases hx with rfl | ⟨δ, c, rfl⟩
  · simp
  · rw [Finset.sum_eq_single δ]
    · simp
    · intro γ _ hγ
      simp [Ne.symm (indexSet_injective.ne hγ)]
    · simp

private theorem create_level {Q b : ℕ} (i : Fin Q) (α : Level Q b) :
    Fock.create R i (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q (b+1)) (c : R),
        Fock.create R i (Fock.basis R (indexSet α)) = c • Fock.basis R (indexSet γ) := by
  classical
  by_cases hi : i ∈ α.val
  · exact Or.inl (Fock.create_basis_of_mem R ((mem_indexSet α i).2 hi))
  · obtain ⟨ε, hε⟩ := Fock.create_basis_of_not_mem R (i := i.val) ((mem_indexSet α i).not.mpr hi)
    let γ : Level Q (b+1) := ⟨insert i α.val, by rw [Finset.card_insert_of_notMem hi, α.property]⟩
    have hγ : indexSet γ = insert i.val (indexSet α) := Finset.map_insert Fin.valEmbedding _ _
    exact Or.inr ⟨γ, (ε.val : R), by rw [hγ, hε, Units.smul_def, Int.cast_smul_eq_zsmul]⟩

private theorem contract_level {Q b : ℕ} (i : Fin Q) (α : Level Q b) :
    Fock.contract R i (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q (b-1)) (c : R),
        Fock.contract R i (Fock.basis R (indexSet α)) = c • Fock.basis R (indexSet γ) := by
  classical
  by_cases hi : i ∈ α.val
  · obtain ⟨ε, hε⟩ := Fock.contract_basis_of_mem R ((mem_indexSet α i).2 hi)
    let γ : Level Q (b-1) := ⟨α.val.erase i, by rw [Finset.card_erase_of_mem hi, α.property]⟩
    have hγ : indexSet γ = (indexSet α).erase i.val := by
      exact Finset.map_erase Fin.valEmbedding α.val i
    exact Or.inr ⟨γ, (ε.val : R), by rw [hγ, hε, Units.smul_def, Int.cast_smul_eq_zsmul]⟩
  · exact Or.inl (Fock.contract_basis_of_not_mem R ((mem_indexSet α i).not.mpr hi))

private theorem entry_comp {Q a b c : ℕ} (f g : Fock R →ₗ[R] Fock R)
    (β : Level Q c) (α : Level Q a)
    (hg : g (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q b) (r : R), g (Fock.basis R (indexSet α)) = r • Fock.basis R (indexSet γ)) :
    ∑ γ : Level Q b, entry R f β γ * entry R g γ α =
      entry R (f.comp g) β α := by
  let ev := ((Fock.basis R).coord (indexSet β)).comp f
  have hx := congrArg ev (level_expansion R _ hg)
  simp only [map_sum, map_smul, smul_eq_mul] at hx
  simpa only [entry, ev, LinearMap.comp_apply, Module.Basis.coord_apply, mul_comm] using hx

/-- Equation (A.1) in the bounded subset basis. The two intermediate sums
have `Q.choose (b+1)` and `Q.choose (b-1)` terms, respectively. -/
theorem matrix_car {Q b : ℕ} (i j : Fin Q) (β α : Level Q b) :
    (∑ γ : Level Q (b+1), entry R (Fock.contract R j) β γ * entry R (Fock.create R i) γ α) +
    (∑ γ : Level Q (b-1), entry R (Fock.create R i) β γ * entry R (Fock.contract R j) γ α) =
      if i = j ∧ β = α then 1 else 0 := by
  classical
  rw [entry_comp R _ _ _ _ (create_level R i α), entry_comp R _ _ _ _ (contract_level R j α)]
  have h := congrArg ((Fock.basis R).coord (indexSet β))
    (Fock.contract_create_add_create_contract R j i (Fock.basis R (indexSet α)))
  simp only [map_add, Module.Basis.coord_apply] at h
  unfold entry
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.single_apply, indexSet_injective.eq_iff, eq_comm]
  · simp [Ne.symm (Fin.val_injective.ne hij), hij]

/-- A single pair of integer matrix families gives (A.1) after base change
to any commutative ring, including fields of characteristic two. -/
theorem int_matrix_car {Q b : ℕ} (i j : Fin Q) (β α : Level Q b) :
    (∑ γ : Level Q (b+1), (entry ℤ (Fock.contract ℤ j) β γ : R) *
      (entry ℤ (Fock.create ℤ i) γ α : R)) +
    (∑ γ : Level Q (b-1), (entry ℤ (Fock.create ℤ i) β γ : R) *
      (entry ℤ (Fock.contract ℤ j) γ α : R)) =
      if i = j ∧ β = α then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (matrix_car ℤ i j β α)
  simpa only [map_add, map_sum, map_mul, apply_ite, map_one, map_zero, Int.coe_castRingHom] using h

/-- Contracting the old marked index against the two orders in (A.1) gives
the original coefficient at the new index times the identity wire. -/
theorem matrix_car_apply {Q b : ℕ} (T : Fin Q → R) (i : Fin Q) (β α : Level Q b) :
    (∑ j, T j * ∑ γ : Level Q (b+1),
      entry R (Fock.contract R j) β γ * entry R (Fock.create R i) γ α) +
    (∑ j, T j * ∑ γ : Level Q (b-1),
      entry R (Fock.create R i) β γ * entry R (Fock.contract R j) γ α) =
      if β = α then T i else 0 := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, matrix_car]
  by_cases h : β = α <;> simp [h]

end WireTensor.ExteriorLevels

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedTensor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local operations on marked tensor indices

In Appendix A, the same coefficient table can place its marked indices at
different parties. Each party retains its background basis while receiving one
factor for each marked role assigned to it. These local operations describe
the arrays in the two orders of the exterior-algebra splitting identity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w r

variable {k : Type u} {J : Type v} {R : Type r}

/-- Identity matrix on the background and new marked indices, and a local
pairing between the old marked index of the tensor and that of an operator. -/
theorem contract_marked_operator [Fintype J] [Fintype R] [CommSemiring k]
    (B : J → Type*) [∀ j, Fintype (B j)] (I : R → Type w) [∀ r, Fintype (I r)]
    (K : Type w) [Fintype K] (a : J) (place : R → J)
    (T : ((j : J) → B j) → K → k) (A : ((r : R) → I r) → K → k) :
    Restricts (tensorProduct (marked B K a T)
      (placedTensor (fun e ↦ e.elim a place) (cutBasis I K) (fun z ↦ A (fun r ↦ z (some r)) (z none))))
      (placedWith B I place (fun b y ↦ ∑ i, T b i * A y i)) := by
  classical
  let L (j : J) (out : B j × ((r : R) → j = place r → I r))
      (p : (B j × (j = a → K)) × ((e : Option R) → j = e.elim a place → cutBasis I K e)) : k :=
    if out.1 = p.1.1 ∧ (∀ r (h : j = place r), out.2 r h = p.2 (some r) h) ∧
      (∀ h : j = a, p.1.2 h = p.2 none h) then 1 else 0
  refine ⟨L, ?_⟩
  funext out
  let e₁ := markedEquiv B K a
  let e₂ := placedEquiv (cutBasis I K) (fun e ↦ e.elim a place)
  let e₃ : (K × ((r : R) → I r)) ≃ ((e : Option R) → cutBasis I K e) :=
    { toFun := fun xy e ↦ match e with | none => xy.1 | some r => xy.2 r
      invFun := fun x ↦ (x none, fun r ↦ x (some r))
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by funext e; cases e <;> rfl }
  let Y := tensorProduct (marked B K a T)
    (placedTensor (fun e ↦ e.elim a place) (cutBasis I K)
      (fun z ↦ A (fun r ↦ z (some r)) (z none)))
  let ei : ((((j : J) → B j) × K) × (K × ((r : R) → I r))) ≃ ((j : J) → Y.Basis j) :=
    (e₁.prodCongr (e₃.trans e₂)).trans (Equiv.arrowProdEquivProdArrow J _ _).symm
  let f (x : (j : J) → Y.Basis j) := (∏ j, L j (out j) (x j)) * Y.coeff x
  calc
    _ = ∑ x : (j : J) → Y.Basis j, f x := rfl
    _ = ∑ xy, f (ei xy) := (ei.sum_comp f).symm
    _ = _ := ?_
  let bg := fun j ↦ (out j).1
  let vals := fun r ↦ (out (place r)).2 r rfl
  have hh (b : (j : J) → B j) (k₁ k₂ : K) (y : (r : R) → I r) :
      f (ei ((b,k₁),(k₂,y))) =
        (if bg = b ∧ vals = y ∧ k₁ = k₂ then 1 else 0) * (T b k₁ * A y k₂) := by
    dsimp only [f, Y, tensorProduct, marked, placedTensor, L, ei, e₁, e₂, e₃, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.arrowProdEquivProdArrow, Equiv.symm, Equiv.coe_fn_mk, markedEquiv, placedEquiv]
    rw [Fintype.prod_boole]
    congr 2
    apply propext
    change (∀ j, (out j).1 = b j ∧ (∀ r (h : j = place r), (out j).2 r h = y r) ∧
      (∀ _h : j = a, k₁ = k₂)) ↔ _
    constructor
    · intro h
      exact ⟨funext (fun j ↦ (h j).1), funext (fun r ↦ (h (place r)).2.1 r rfl), (h a).2.2 rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩ j
      refine ⟨rfl, ?_, fun _ ↦ rfl⟩
      intro r h
      subst j
      rfl
  simp_rw [Fintype.sum_prod_type]
  simp_rw [hh]
  simp [ite_mul, ite_and, bg, vals, placedWith]

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedSplitIdentity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting a marked tensor times an identity wire

In Appendix A.2 the new marked index is placed at the intermediate party. The
column of the exterior operator stays at the first endpoint and its row at
the second. These three roles retain their own local factors even when their
parties coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe w

variable {J k : Type*}

open scoped Classical in
/-- Grouping the three indices of the marked tensor and the wire gives the
coefficient of the marked tensor times the row-column Kronecker delta. -/
theorem marked_wire_mutual [CommSemiring k] [Fintype J]
    (B : J → Type*) [∀ j, Fintype (B j)] (I H : Type w) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) :
    let X := tensorProduct (marked B I x T) (wire a b H)
    let Y := threeMarked B I H x a b
      (fun bg i β α ↦ T bg i * (if α = β then 1 else 0))
    Restricts X Y ∧ Restricts Y X := by
  let e (j : J) : (B j × ((r : Option Bool) → j = triplePlace x a b r → tripleBasis I H r)) ≃
      (B j × (j = x → I)) × ((j = a → H) × (j = b → H)) :=
    { toFun z := ((z.1, z.2 none), z.2 (some false), z.2 (some true))
      invFun p := (p.1.1, fun r ↦ match r with
        | none => p.1.2
        | some false => p.2.1
        | some true => p.2.2)
      left_inv z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext r
        rcases r with _ | (_ | _) <;> rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

open scoped Classical in
/-- The two contracted arrays dominate the product of the marked tensor and
its identity wire under direct sum. -/
theorem marked_split_restricts [CommSemiring k] [Fintype J]
    (B : J → Type*) [∀ j, Fintype (B j)] (I H : Type w) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) (P M : I → I → H → H → k)
    (h : ∀ i j β α, P i j β α + M i j β α = if i = j ∧ β = α then 1 else 0) :
    Restricts (directSum (splitMarkedTerm B I H x a b T P) (splitMarkedTerm B I H x a b T M))
      (tensorProduct (marked B I x T) (wire a b H)) := by
  let L := splitMarkedTerm B I H x a b T P
  let R := splitMarkedTerm B I H x a b T M
  let Y := threeMarked B I H x a b (fun bg i β α ↦ T bg i * (if α = β then 1 else 0))
  let LC : Array k L.Basis := L.coeff
  let RC : Array k L.Basis := R.coeff
  let YC : Array k L.Basis := Y.coeff
  have hsum : LC + RC = YC := by
    funext z
    let bg := fun j ↦ (z j).1
    let i : I := (z x).2 none rfl
    let α : H := (z a).2 (some false) rfl
    let β : H := (z b).2 (some true) rfl
    change (∑ j, T bg j * P i j β α) + (∑ j, T bg j * M i j β α) =
      T bg i * (if α = β then 1 else 0)
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, h]
    by_cases he : β = α <;> simp [he, eq_comm (a := α) (b := β)]
  refine (directSum_restricts_add LC RC).trans ?_
  rw [hsum]
  exact (marked_wire_mutual B I H x a b T).2

open scoped Classical in
/-- Applying the spectral point gives the subadditivity step of the relocation inequality. -/
theorem value_marked_wire_le_split [Field k] [Fintype J] (F : SpectralPoint k J)
    (B : J → Type) [∀ j, Fintype (B j)] (I H : Type) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) (P M : I → I → H → H → k)
    (h : ∀ i j β α, P i j β α + M i j β α = if i = j ∧ β = α then 1 else 0) :
    F.value (marked B I x T) * F.value (wire a b H) ≤
      F.value (splitMarkedTerm B I H x a b T P) + F.value (splitMarkedTerm B I H x a b T M) := by
  rw [← F.value_tensorProduct, ← F.value_directSum]
  exact F.monotone (marked_split_restricts B I H x a b T P M h)

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedSplitBound
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost of the two orders of a marked-index operator

Appendix A.2 places the exterior column and row at fixed endpoints, with an
old index and a newly exposed index. The two matrix orders pair these four
roles in opposite ways. Local restriction first realizes the factorization
and then contracts the old index against the background tensor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

variable {k J : Type*} [Field k] [Fintype J]

private theorem value_wire_card (F : SpectralPoint k J) (a b : J)
    (I : Type) [Fintype I] [Nonempty I] :
    (F.value (wire a b I) : ℝ) = (Fintype.card I : ℝ) ^ F.wireDistance a b := by
  rw [F.value_wire_equiv a b (Fintype.equivFin I)]
  exact F.value_wire_eq_rpow a b Fintype.card_pos

private theorem value_splitMarkedTerm_le_factor (F : SpectralPoint k J)
    (B : J → Type) [∀ j, Fintype (B j)] (I H K : Type) [Fintype I] [Fintype H] [Fintype K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (side : Option (Option Bool) → Bool) (center : Bool → J)
    (L : ((r : Option (Option Bool)) → side r = false → cutBasis (tripleBasis I H) I r) → K → k)
    (D : ((r : Option (Option Bool)) → side r = true → cutBasis (tripleBasis I H) I r) → K → k)
    (h : ∀ t : (r : Option (Option Bool)) → cutBasis (tripleBasis I H) I r,
      M (t (some none)) (t none) (t (some (some true))) (t (some (some false))) =
        ∑ z, L (fun r _ ↦ t r) z * D (fun r _ ↦ t r) z) :
    F.value (splitMarkedTerm B I H x a b T M) ≤
      F.value (marked B I old T) * (F.value (wire (center false) (center true) K) *
        ∏ r : Option (Option Bool), F.value (wire (r.elim old (triplePlace x a b))
          (center (side r)) (cutBasis (tripleBasis I H) I r))) := by
  let A (t : (r : Option Bool) → tripleBasis I H r) (j : I) :=
    M (t none) j (t (some true)) (t (some false))
  let op := placedTensor (fun r ↦ r.elim old (triplePlace x a b)) (cutBasis (tripleBasis I H) I)
    (fun t ↦ A (fun r ↦ t (some r)) (t none))
  have he : F.value (splitMarkedTerm B I H x a b T M) ≤ F.value (marked B I old T) * F.value op := by
    rw [← F.value_tensorProduct]
    exact F.monotone (contract_marked_operator B (tripleBasis I H) I old (triplePlace x a b) T A)
  refine he.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hh := F.value_cutFactorization_le (fun r ↦ r.elim old (triplePlace x a b)) side center
    (cutBasis (tripleBasis I H) I) K L D
  convert hh using 2
  all_goals try with_reducible_and_instances rfl
  apply congrArg _
  funext t
  exact h _

/-- The old index pairs with the row, and the new index pairs with the column. -/
theorem value_splitMarkedTerm_le_plus (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)]
    (I H K : Type) [Fintype I] [Fintype H] [Fintype K] [Nonempty I] [Nonempty H] [Nonempty K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (L D : I → H → K → k) (h : ∀ i j β α, M i j β α = ∑ z, L i α z * D j β z) :
    (F.value (splitMarkedTerm B I H x a b T M) : ℝ) ≤ F.value (marked B I old T) *
      ((Fintype.card K : ℝ) ^ F.wireDistance x old * (Fintype.card H : ℝ) ^ F.wireDistance a x *
        (Fintype.card H : ℝ) ^ F.wireDistance b old) := by
  let center := fun s : Bool ↦ if s then old else x
  have bound := value_splitMarkedTerm_le_factor F B I H K x a b old T M (operatorSide false) center
    (fun t ↦ L (t (some none) rfl) (t (some (some false)) rfl))
    (fun t ↦ D (t none rfl) (t (some (some true)) rfl))
    (fun t ↦ h _ _ _ _)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_bool] at bound
  change F.value _ ≤ F.value _ * (F.value (wire x old K) * (F.value (wire old old I) *
    (F.value (wire x x I) * (F.value (wire b old H) * F.value (wire a x H))))) at bound
  have bound' := NNReal.coe_le_coe.mpr bound
  simpa only [NNReal.coe_mul, value_wire_card, F.wireDistance_self, Real.rpow_zero,
    one_mul, mul_assoc, mul_left_comm, mul_comm] using bound'

/-- The old index pairs with the column, and the new index pairs with the row. -/
theorem value_splitMarkedTerm_le_minus (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)]
    (I H K : Type) [Fintype I] [Fintype H] [Fintype K] [Nonempty I] [Nonempty H] [Nonempty K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (L D : I → H → K → k) (h : ∀ i j β α, M i j β α = ∑ z, L j α z * D i β z) :
    (F.value (splitMarkedTerm B I H x a b T M) : ℝ) ≤ F.value (marked B I old T) *
      ((Fintype.card K : ℝ) ^ F.wireDistance old x * (Fintype.card H : ℝ) ^ F.wireDistance a old *
        (Fintype.card H : ℝ) ^ F.wireDistance b x) := by
  let center := fun s : Bool ↦ if s then x else old
  have bound := value_splitMarkedTerm_le_factor F B I H K x a b old T M (operatorSide true) center
    (fun t ↦ L (t none rfl) (t (some (some false)) rfl))
    (fun t ↦ D (t (some none) rfl) (t (some (some true)) rfl))
    (fun t ↦ h _ _ _ _)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_bool] at bound
  change F.value _ ≤ F.value _ * (F.value (wire old x K) * (F.value (wire old old I) *
    (F.value (wire x x I) * (F.value (wire b x H) * F.value (wire a old H))))) at bound
  have bound' := NNReal.coe_le_coe.mpr bound
  simpa only [NNReal.coe_mul, value_wire_card, F.wireDistance_self, Real.rpow_zero,
    one_mul, mul_assoc, mul_left_comm, mul_comm] using bound'

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedExteriorBound
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite exterior bound for a marked tensor

In Appendix A.2 the degree-`h` exterior identity gives two orders of the
creation and contraction operators. Placing the old marked index at opposite
endpoints bounds the two orders by wire costs through degrees `h+1` and `h-1`.
The matrices are the same integral matrices over every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open ExteriorLevels Lemmata.FockCircuits

/-- The finite, unpowered inequality underlying the relocation estimate in
Lemma A.1. The parties `x`, `a`, and `b` may coincide. -/
theorem value_marked_exterior_bound {k J : Type*} [Field k] [Fintype J]
    (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)] {Q h : ℕ}
    (hh : 1 ≤ h) (hQ : h < Q) (x a b : J) (T : ((j : J) → B j) → Fin Q → k) :
    (F.value (marked B (Fin Q) x T) : ℝ) * (Q.choose h : ℝ) ^ F.wireDistance a b ≤
      F.value (marked B (Fin Q) b T) * (Q.choose h : ℝ) ^ F.wireDistance a x *
        (Q.choose (h + 1) : ℝ) ^ F.wireDistance x b +
      F.value (marked B (Fin Q) a T) * (Q.choose (h - 1) : ℝ) ^ F.wireDistance a x *
        (Q.choose h : ℝ) ^ F.wireDistance x b := by
  classical
  have : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
  have level_nonempty (r : ℕ) (hr : r ≤ Q) : Nonempty (Level Q r) :=
    Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos hr)
  have : Nonempty (Level Q h) := level_nonempty h hQ.le
  have : Nonempty (Level Q (h + 1)) := level_nonempty _ hQ
  have : Nonempty (Level Q (h - 1)) := level_nonempty _ (by omega)
  let createUp (i : Fin Q) (α : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.create ℤ i) z α
  let contractDown (j : Fin Q) (β : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.contract ℤ j) β z
  let contractLow (j : Fin Q) (α : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.contract ℤ j) z α
  let createBack (i : Fin Q) (β : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.create ℤ i) β z
  let P i j β α := ∑ z, createUp i α z * contractDown j β z
  let M i j β α := ∑ z, contractLow j α z * createBack i β z
  have hcar (i j : Fin Q) (β α : Level Q h) : P i j β α + M i j β α =
      if i = j ∧ β = α then 1 else 0 := by
    simpa only [P, M, createUp, contractDown, contractLow, createBack, mul_comm] using
      int_matrix_car k i j β α
  have hsplit := NNReal.coe_le_coe.mpr
    (value_marked_wire_le_split F B (Fin Q) (Level Q h) x a b T P M (fun i j β α ↦ by
      by_cases he : i = j ∧ β = α <;> simpa only [he, ite_true, if_true, ite_false, if_false] using hcar i j β α))
  rw [NNReal.coe_mul, NNReal.coe_add, F.value_wire_equiv a b (Fintype.equivFin (Level Q h)),
    F.value_wire_eq_rpow a b Fintype.card_pos, card_level] at hsplit
  have hp := F.value_splitMarkedTerm_le_plus B (Fin Q) (Level Q h) (Level Q (h + 1))
    x a b b T P createUp contractDown (fun _ _ _ _ ↦ rfl)
  have hm := F.value_splitMarkedTerm_le_minus B (Fin Q) (Level Q h) (Level Q (h - 1))
    x a b a T M contractLow createBack (fun _ _ _ _ ↦ rfl)
  simpa only [card_level, F.wireDistance_self, F.wireDistance_comm b x, Real.rpow_zero,
    one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hsplit.trans (add_le_add hp hm)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedMove
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving one marked tensor index along an identity wire

Appendix A.2 of *VP and VNP differ over every field* bounds the cost of moving
an index of dimension `q` by `q ^ d(a,b)`. The local maps copy the background
indices, pass the wire endpoint at the destination to the output, and pair the
other endpoint with the marked index at its original party. These operations
also apply when both endpoints are at the same party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w

variable {k : Type u} {J : Type v} [Fintype J]

/-- An identity wire supplies a local restriction moving the marked index
from `b` to `a`, over any commutative semiring. -/
theorem marked_restricts_move [CommSemiring k] (B : J → Type*) [∀ j, Fintype (B j)]
    (I : Type*) [Fintype I] (a b : J) (T : ((j : J) → B j) → I → k) :
    Restricts (tensorProduct (marked B I b T) (wire a b I)) (marked B I a T) := by
  classical
  let L (j : J) (out : B j × (j = a → I))
      (p : (B j × (j = b → I)) × ((j = a → I) × (j = b → I))) : k :=
    if out.1 = p.1.1 ∧ (∀ h, out.2 h = p.2.1 h) ∧ (∀ h, p.1.2 h = p.2.2 h) then 1 else 0
  refine ⟨L, ?_⟩
  funext out
  let i := (out a).2 rfl
  let lift (j : J) : (B j × (j = b → I)) × ((j = a → I) × (j = b → I)) :=
    (((out j).1, fun _ ↦ i), (fun _ ↦ i, fun _ ↦ i))
  simp only [applyLocal, tensorProduct, marked, wire, L, Fintype.prod_boole]
  rw [Finset.sum_eq_single lift]
  · have h : ∀ j : J, (out j).1 = (lift j).1.1 ∧
        (∀ h : j = a, (out j).2 h = (lift j).2.1 h) ∧
        (∀ h : j = b, (lift j).1.2 h = (lift j).2.2 h) :=
      fun _ ↦ ⟨rfl, by rintro rfl; rfl, fun _ ↦ rfl⟩
    rw [ite_eq_left h, ite_eq_left (show (lift a).2.1 rfl = (lift b).2.2 rfl from rfl), mul_one, one_mul]
  · intro x _ hx
    split_ifs with hloc hw
    · exfalso
      apply hx
      have ha : (x a).2.1 rfl = i := ((hloc a).2.1 rfl).symm
      have hb : (x b).2.2 rfl = i := hw.symm.trans ha
      funext j
      refine Prod.ext (Prod.ext ((hloc j).1.symm) ?_) (Prod.ext ?_ ?_)
      · funext h
        subst j
        exact ((hloc b).2.2 rfl).trans hb
      · funext h
        subst j
        exact ha
      · funext h
        subst j
        exact hb
    all_goals simp
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)
variable (B : J → Type) [∀ j, Fintype (B j)] (I : Type) [Fintype I]
variable (a b : J) (T : ((j : J) → B j) → I → k)

/-- The wire's spectral value bounds the factor required to move a marked index. -/
theorem value_marked_le_wire_mul :
    F.value (marked B I a T) ≤ F.value (wire a b I) * F.value (marked B I b T) := by
  simpa only [F.value_tensorProduct, mul_comm] using F.monotone (marked_restricts_move B I a b T)

/-- The elementary index-moving bound of Appendix A.2. -/
theorem value_marked_move_le [Nonempty I] :
    (F.value (marked B I a T) : ℝ) ≤ (Fintype.card I : ℝ) ^ F.wireDistance a b *
      (F.value (marked B I b T) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (F.value_marked_le_wire_mul B I a b T)
  rw [NNReal.coe_mul, F.value_wire_equiv a b (Fintype.equivFin I),
    F.value_wire_eq_rpow a b Fintype.card_pos] at h
  exact h

/-- Vanishing of the marked tensor's spectral value is independent of the placement. -/
theorem value_marked_eq_zero_iff :
    F.value (marked B I a T) = 0 ↔ F.value (marked B I b T) = 0 := by
  constructor
  · intro h
    have H := F.value_marked_le_wire_mul B I b a T
    simpa [h] using H
  · intro h
    have H := F.value_marked_le_wire_mul B I a b T
    simpa [h] using H

/-- Moving a marked index between parties at zero wire distance preserves its value. -/
theorem value_marked_eq_of_dist_zero (hab : F.wireDistance a b = 0) :
    F.value (marked B I a T) = F.value (marked B I b T) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have hz (j : J) : F.value (marked B I j T) = 0 :=
      F.value_zero _ (funext fun x ↦ isEmptyElim ((x j).2 rfl))
    rw [hz, hz]
  · have h₁ := F.value_marked_move_le B I a b T
    have h₂ := F.value_marked_move_le B I b a T
    rw [F.wireDistance_comm b a, hab, Real.rpow_zero, one_mul] at h₂
    rw [hab, Real.rpow_zero, one_mul] at h₁
    exact NNReal.coe_injective (le_antisymm h₁ h₂)

/-- The placement of a one-dimensional marked index has no effect on its value. -/
theorem value_marked_eq_of_card_one (hI : Fintype.card I = 1) :
    F.value (marked B I a T) = F.value (marked B I b T) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (hI ▸ Nat.one_pos)
  have h₁ := F.value_marked_move_le B I a b T
  have h₂ := F.value_marked_move_le B I b a T
  simp only [hI, Nat.cast_one, Real.one_rpow, one_mul] at h₁ h₂
  exact NNReal.coe_injective (le_antisymm h₁ h₂)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedPowers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor powers of a marked index

In the proof of Lemma A.1, the same tensor power is placed at three different
parties. Regrouping the marked indices of its copies gives a single index of
dimension `q ^ n`, with the same coefficient table at each placement. The
rounded exterior levels then bound both terms of the split by the same geometric
mean to the power `n`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v}

variable [Field k] [Fintype J]

/-- The regrouped marked array and the product of the original tensors have
mutually invertible local changes of basis, including for the zeroth power. -/
theorem marked_power_mutual (B : J → Type) [∀ j, Fintype (B j)] (I : Type) [Fintype I]
    (a : J) (T : ((j : J) → B j) → I → k) (n : ℕ) :
    let P := marked (fun j ↦ Fin n → B j) (Fin n → I) a (markedPowerTable n T)
    let U := tensorFamilyProduct (fun _ : Fin n ↦ marked B I a T)
    Restricts P U ∧ Restricts U P := by
  let e (j : J) : (Fin n → B j × (j = a → I)) ≃ (Fin n → B j) × (j = a → Fin n → I) :=
    { toFun := fun x ↦ (fun t ↦ (x t).1, fun h t ↦ (x t).2 h)
      invFun := fun x t ↦ (x.1 t, fun h ↦ x.2 h t)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

/-- Spectral values of the regrouped marked table are the powers of the values
at the original placement. -/
theorem SpectralPoint.value_markedPower (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k)
    (n : ℕ) :
    F.value (marked (fun j ↦ Fin n → B j) (Fin n → I) a (markedPowerTable n T)) =
      F.value (marked B I a T) ^ n := by
  rw [F.value_eq_of_mutual (marked_power_mutual B I a T n), F.value_tensorFamilyProduct]
  simp

/-- Relabeling the marked index preserves the tensor up to invertible local
changes of basis. The background coordinates are arbitrary. -/
theorem marked_reindex_mutual (B : J → Type) [∀ j, Fintype (B j)] {I K : Type}
    [Fintype I] [Fintype K] (e : I ≃ K) (a : J) (T : ((j : J) → B j) → I → k) :
    Restricts (marked B I a T) (marked B K a (fun b i ↦ T b (e.symm i))) ∧
      Restricts (marked B K a (fun b i ↦ T b (e.symm i))) (marked B I a T) := by
  let f (j : J) : (B j × (j = a → K)) ≃ (B j × (j = a → I)) :=
    { toFun := fun x ↦ (x.1, fun h ↦ e.symm (x.2 h))
      invFun := fun x ↦ (x.1, fun h ↦ e (x.2 h))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  exact restricts_of_reindex f (fun _ ↦ rfl)

/-- The coefficient table with the marked tuples numbered from zero to `q ^ n - 1`
has the original spectral value to the `n`th power at every placement. -/
theorem SpectralPoint.value_markedPower_fin (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k)
    (n : ℕ) :
    F.value (marked (fun j ↦ Fin n → B j) (Fin (Fintype.card I ^ n)) a
      (fun b i ↦ markedPowerTable n T b ((markedPowerIndex I n).symm i))) =
        F.value (marked B I a T) ^ n := by
  rw [← F.value_eq_of_mutual (marked_reindex_mutual _ (markedPowerIndex I n) a (markedPowerTable n T))]
  exact F.value_markedPower B I a T n

open VPVNP.ExteriorLevelRates

/-- Moving the index in both directions puts the balancing exponent in the
interval of exponents attainable by exterior powers. -/
theorem relocation_log_bounds {q : ℕ} {y z t : ℝ} (hq : 2 ≤ q)
    (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (hzy : z ≤ (q : ℝ) ^ t * y) (hyz : y ≤ (q : ℝ) ^ t * z) :
    -1 ≤ Real.logb q (z / y) / t ∧ Real.logb q (z / y) / t ≤ 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have upper := (Real.logb_le_iff_le_rpow hq' (div_pos hz hy)).2 ((div_le_iff₀ hy).2 hzy)
  have lower := (Real.logb_le_iff_le_rpow hq' (div_pos hy hz)).2 ((div_le_iff₀ hz).2 hyz)
  rw [Real.logb_div hz.ne' hy.ne'] at upper ⊢
  rw [Real.logb_div hy.ne' hz.ne'] at lower
  exact ⟨(le_div_iff₀ ht).2 (by linarith), (div_le_iff₀ ht).2 (by linarith)⟩

/-- Compare a contribution from one endpoint to the target using its
logarithmic dimension bound. -/
private theorem exterior_term_le {q a d w e m : ℝ} {n : ℕ}
    (hq : 1 < q) (ha : 0 < a) (hd : 0 < d) (hw : 0 < w) (he : 0 ≤ e)
    (hlog : Real.logb q d ≤ m * n)
    (hbal : Real.logb q a + e * m = Real.logb q w) :
    a ^ n * d ^ e ≤ w ^ n := by
  by_contra! h
  have hstrict := (Real.logb_lt_logb_iff hq (pow_pos hw n)
    (mul_pos (pow_pos ha n) (Real.rpow_pos_of_pos hd _))).2 h
  rw [Real.logb_mul (pow_ne_zero _ ha.ne') (Real.rpow_pos_of_pos hd _).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hd, ← hbal] at hstrict
  nlinarith only [hstrict, mul_le_mul_of_nonneg_left hlog he]

/-- The positive powers and the two adjacent binomial ratios imply the
geometric interpolation inequality for the marked tensor. -/
theorem relocation_of_power_bounds {q : ℕ} {x y z u t : ℝ} (hq : 2 ≤ q)
    (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hs₀ : -1 ≤ Real.logb q (z / y) / t) (hs₁ : Real.logb q (z / y) / t ≤ 1)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ b : ℕ, 1 ≤ b → b < q ^ n →
      x ^ n ≤ y ^ n * (((q ^ n).choose (b + 1) : ℝ) / (q ^ n).choose b) ^ ((1 - u) * t) +
        z ^ n * (((q ^ n).choose (b - 1) : ℝ) / (q ^ n).choose b) ^ (u * t)) :
    x ≤ z ^ (1 - u) * y ^ u := by
  let w := z ^ (1 - u) * y ^ u
  let s := Real.logb q (z / y) / t
  have hw : 0 < w := mul_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hy _)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hst : t * s = Real.logb q z - Real.logb q y := by
    dsimp [s]
    rw [Real.logb_div hz.ne' hy.ne']
    field_simp
  have hwlog : Real.logb q w = (1 - u) * Real.logb q z + u * Real.logb q y := by
    dsimp [w]
    rw [Real.logb_mul (Real.rpow_pos_of_pos hz _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hz, Real.logb_rpow_eq_mul_logb_of_pos hy]
  by_contra! hx
  obtain ⟨n, hn', hn⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hw).2 hx)).eventually_gt_atTop 2)).exists
  change 2 < (x / w) ^ n at hn
  let b := powerLevel q s n
  obtain ⟨hb, hbQ, ⟨_, hup⟩, ⟨_, hdown⟩⟩ := powerLevel_log_bounds hq hn' hs₀ hs₁
  obtain ⟨hbpos, huppos, hdownpos⟩ := choose_adjacent_pos hb hbQ
  have hden : (0 : ℝ) < (q ^ n).choose b := by exact_mod_cast hbpos
  have hup_pos : (0 : ℝ) < (q ^ n).choose (b + 1) := by exact_mod_cast huppos
  have hdown_pos : (0 : ℝ) < (q ^ n).choose (b - 1) := by exact_mod_cast hdownpos
  have hup_term := exterior_term_le hq' hy (div_pos hup_pos hden) hw
    (mul_nonneg (sub_nonneg.mpr hu₁) ht.le) hup (by rw [hwlog]; nlinarith [congrArg (· * u) hst])
  have hdown_term := exterior_term_le hq' hz (div_pos hdown_pos hden) hw
    (mul_nonneg hu₀ ht.le) hdown (by rw [hwlog]; nlinarith [congrArg (· * u) hst])
  rw [div_pow, lt_div_iff₀ (pow_pos hw n)] at hn
  linarith only [hn, hpow n hn' b hb hbQ, hup_term, hdown_term]

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedRelocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relocation of one marked tensor index

In Lemma A.1 of *VP and VNP differ over every field*, exterior multiplication
and contraction on the marked index split its product with a wire. Dividing
by the wire value leaves two ratios of adjacent exterior dimensions. Their
bounds over tensor powers yield geometric interpolation of the endpoint
values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open WireGeometry
open scoped NNReal

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

private theorem divide_exterior_wire {x y z h p m u t : ℝ} (hh : 0 < h)
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (bound : x * h ^ t ≤ y * h ^ (u * t) * p ^ ((1 - u) * t) +
      z * m ^ (u * t) * h ^ ((1 - u) * t)) :
    x ≤ y * (p / h) ^ ((1 - u) * t) + z * (m / h) ^ (u * t) := by
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hh t)).mp
  calc
    x * h ^ t ≤ _ := bound
    _ = (y * (p / h) ^ ((1 - u) * t) + z * (m / h) ^ (u * t)) * h ^ t := by
      rw [show h ^ t = h ^ (u * t) * h ^ ((1 - u) * t) by rw [← Real.rpow_add hh]; congr 1; ring]
      rw [Real.div_rpow hp hh.le, Real.div_rpow hm hh.le]
      field_simp

private theorem geometric_bound_of_equal_values {x y z u : ℝ} (hx : 0 < x)
    (hy : x = y) (hz : x = z) : x ≤ y ^ (1 - u) * z ^ u := by
  rw [← hy, ← hz, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

/-- Lemma A.1. Placing a marked tensor index at a fractional point gives a
spectral value bounded by the weighted geometric mean of the endpoint
placements. The bound also holds for zero coefficient arrays. -/
theorem value_marked_atFraction_le (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a b c : J)
    (T : ((j : J) → B j) → I → k) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hfrac : @AtFraction J F.wirePseudoMetric a b u c) :
    (F.value (marked B I c T) : ℝ) ≤
      (F.value (marked B I a T) : ℝ) ^ (1 - u) * (F.value (marked B I b T) : ℝ) ^ u := by
  classical
  let v (j : J) : ℝ := F.value (marked B I j T)
  change v c ≤ v a ^ (1 - u) * v b ^ u
  have hnonneg (j : J) : 0 ≤ v j := (F.value _).coe_nonneg
  by_cases hz : F.value (marked B I c T) = 0
  · have hc : v c = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hz
    rw [hc]
    exact mul_nonneg (Real.rpow_nonneg (hnonneg a) _) (Real.rpow_nonneg (hnonneg b) _)
  have hpos (j : J) : 0 < v j := by
    apply lt_of_le_of_ne (hnonneg j)
    intro h
    exact hz ((F.value_marked_eq_zero_iff B I j c T).mp (NNReal.eq h.symm))
  have hI : Nonempty I := by
    rcases isEmpty_or_nonempty I with h | h
    · exact False.elim <| hz <| F.value_zero _ (funext fun x ↦ isEmptyElim ((x c).2 rfl))
    · exact h
  have hIpos := Fintype.card_pos (α := I)
  obtain ⟨hac, hcb⟩ := hfrac
  change F.wireDistance a c = u * F.wireDistance a b at hac
  change F.wireDistance c b = (1 - u) * F.wireDistance a b at hcb
  by_cases ht : F.wireDistance a b = 0
  · rw [ht, mul_zero] at hac hcb
    exact geometric_bound_of_equal_values (hpos c)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_dist_zero B I a c T hac).symm)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_dist_zero B I c b T hcb))
  by_cases hOne : Fintype.card I = 1
  · exact geometric_bound_of_equal_values (hpos c)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_card_one B I c a T hOne))
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_card_one B I c b T hOne))
  have ht' : 0 < F.wireDistance a b := lt_of_le_of_ne (F.wireDistance_nonneg _ _) (Ne.symm ht)
  have hq : 2 ≤ Fintype.card I := by omega
  obtain ⟨hs₀, hs₁⟩ := relocation_log_bounds hq (hpos b) (hpos a) ht'
    (F.value_marked_move_le B I a b T) (by
      rw [F.wireDistance_comm a b]
      exact F.value_marked_move_le B I b a T)
  apply relocation_of_power_bounds hq (hpos b) (hpos a) ht' hu₀ hu₁ hs₀ hs₁
  intro n _ h hh hQ
  let Bn (j : J) := Fin n → B j
  let Q := Fintype.card I ^ n
  let Tn (x : (j : J) → Bn j) (i : Fin Q) := markedPowerTable n T x ((markedPowerIndex I n).symm i)
  have hv (j : J) : (F.value (marked Bn (Fin Q) j Tn) : ℝ) = v j ^ n := by
    simpa only [Bn, Q, Tn, v, NNReal.coe_pow] using
      congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_markedPower_fin B I j T n)
  have bound := F.value_marked_exterior_bound Bn hh hQ c a b Tn
  rw [hv, hv, hv, hac, hcb] at bound
  obtain ⟨hposH, _, _⟩ := VPVNP.ExteriorLevelRates.choose_adjacent_pos hh hQ
  exact divide_exterior_wire (by exact_mod_cast hposH) (by positivity) (by positivity) bound

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TwoMarkedTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting two marked tensor indices

The two marked factors in Appendix A.3 may be placed at coincident parties.
To relocate one of them, keep the other as part of the background basis.
The two regroupings preserve every coefficient.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical

universe u v
variable {k : Type u} {J : Type v} (B : J → Type) [∀ j, Fintype (B j)]
    (I K : Type) [Fintype I] [Fintype K]
    (T : ((j : J) → B j) → I → K → k)

variable [Fintype J] [Field k]

theorem twoMarked_first_mutual (a b : J) :
    let P := twoMarked B I K T a b
    let U := marked (fun j ↦ B j × (j = b → K)) I a (holdSecond B I K T b)
    Restricts P U ∧ Restricts U P := by
  let e (j : J) : (B j × (j = b → K)) × (j = a → I) ≃ B j × (j = a → I) × (j = b → K) :=
    { toFun x := (x.1.1, x.2, x.1.2)
      invFun x := ((x.1, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

theorem twoMarked_second_mutual (a b : J) :
    let P := twoMarked B I K T a b
    let U := marked (fun j ↦ B j × (j = a → I)) K b (holdFirst B I K T a)
    Restricts P U ∧ Restricts U P := by
  exact restricts_of_reindex
    (fun j ↦ Equiv.prodAssoc (B j) (j = a → I) (j = b → K)) (fun _ ↦ rfl)

/-- With trivial background and the identity coefficient table, the two
marked legs give the equality wire at their chosen parties. -/
theorem twoMarked_wire_mutual (a b : J) :
    let W := twoMarked (fun _ : J ↦ Unit) I I (fun _ i j ↦ if i = j then (1 : k) else 0) a b
    Restricts W (wire a b I) ∧ Restricts (wire a b I) W := by
  let e (j : J) : (j = a → I) × (j = b → I) ≃ Unit × (j = a → I) × (j = b → I) :=
    { toFun x := ((), x)
      invFun x := x.2
      left_inv _ := rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

/-- Combining first-index and second-index relocation bounds gives the four
independent endpoint weights of (A.4). -/
theorem twoMarked_independent_bound (F : SpectralPoint k J)
    (a b : Bool → J) (c d : J) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (first : (F.value (twoMarked B I K T c d) : ℝ) ≤
      (F.value (twoMarked B I K T (a false) d) : ℝ) ^ (1-u) *
      (F.value (twoMarked B I K T (a true) d) : ℝ) ^ u)
    (second : ∀ i, (F.value (twoMarked B I K T (a i) d) : ℝ) ≤
      (F.value (twoMarked B I K T (a i) (b false)) : ℝ) ^ (1-v) *
      (F.value (twoMarked B I K T (a i) (b true)) : ℝ) ^ v) :
    (F.value (twoMarked B I K T c d) : ℝ) ≤ ∏ i : Bool, ∏ j : Bool,
      (F.value (twoMarked B I K T (a i) (b j)) : ℝ) ^
        ((SpectralGeometry.independentCoupling hu hv).mass i j) := by
  have h₀ := Real.rpow_le_rpow (by positivity) (second false) (sub_nonneg.mpr hu.2)
  have h₁ := Real.rpow_le_rpow (by positivity) (second true) hu.1
  have h := first.trans (mul_le_mul h₀ h₁ (by positivity) (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h
  simp only [Fintype.prod_bool, SpectralGeometry.independentCoupling, Bool.false_eq_true,
    ↓reduceIte]
  simpa only [mul_comm, mul_assoc, mul_left_comm] using h

/-- Equation (A.4). Relocation of each mark bounds the value at the two
fractional points by the independent product of all four endpoint values. -/
theorem SpectralPoint.value_twoMarked_atFraction_le (F : SpectralPoint k J)
    (a b : Bool → J) (c d : J) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hc : @WireGeometry.AtFraction _ F.wirePseudoMetric (a false) (a true) u c)
    (hd : @WireGeometry.AtFraction _ F.wirePseudoMetric (b false) (b true) v d) :
    (F.value (twoMarked B I K T c d) : ℝ) ≤ ∏ i : Bool, ∏ j : Bool,
      (F.value (twoMarked B I K T (a i) (b j)) : ℝ) ^
        ((SpectralGeometry.independentCoupling hu hv).mass i j) := by
  apply twoMarked_independent_bound B I K T F a b c d hu hv
  · simp only [F.value_eq_of_mutual (twoMarked_first_mutual B I K T _ d)]
    exact F.value_marked_atFraction_le _ I _ _ _ _ hu.1 hu.2 hc
  · intro i
    simp only [F.value_eq_of_mutual (twoMarked_second_mutual B I K T (a i) _)]
    exact F.value_marked_atFraction_le _ K _ _ _ _ hv.1 hv.2 hd

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TwoMarkedSplit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.contractVector_single _root_.Lemmata.FockCircuits.Fock.createVector_single _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor nodes in the endpoint-coupling split

Appendix A.3 splits the first marked index while retaining the second.
The exterior column and row become background indices at the fixed endpoints,
so that a child is again a two-marked table with both marks free to move.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v

namespace TwoMarkedNode

variable {k : Type u} {J : Type v} {I K : Type} [Fintype I] [Fintype K]

variable [Fintype J] [Field k]

theorem value_wire (F : SpectralPoint k J) (q : ℕ) (a b : J) :
    F.value ((wire q).place a b) = F.value (WireTensor.wire a b (Fin q)) :=
  F.value_eq_of_mutual (twoMarked_wire_mutual (k := k) (Fin q) a b)

/-- At each placement the sum of the two child arrays represents the parent
times the identity wire on the exterior level. -/
theorem value_exterior_split {q : ℕ} (F : SpectralPoint k J) (W : TwoMarkedNode k J (Fin q) K)
    (a₀ a₁ x y : J) (b : ℕ) :
    F.value (W.place x y) * F.value (WireTensor.wire a₀ a₁ (Level q b)) ≤
      F.value ((W.exteriorChild a₀ a₁ b true).place x y) +
      F.value ((W.exteriorChild a₀ a₁ b false).place x y) := by
  let P := (W.exteriorChild a₀ a₁ b true).place x y
  let M := (W.exteriorChild a₀ a₁ b false).place x y
  let Z := Tensor.mk P.Basis P.finiteBasis (fun z => P.coeff z + M.coeff z)
  let U := tensorProduct (W.place x y) (WireTensor.wire a₀ a₁ (Level q b))
  let e (j : J) : Z.Basis j ≃ U.Basis j :=
    { toFun z := ((z.1.1, z.2), z.1.2)
      invFun z := ((z.1.1, z.2), z.1.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  have h : Restricts U Z ∧ Restricts Z U := by
    apply restricts_of_reindex e
    intro z
    let α := (z a₀).1.2.1 rfl
    let β := (z a₁).1.2.2 rfl
    let i := (z x).2.1 rfl
    let t (j : Fin q) := W.coeff (fun p => (z p).1.1) j ((z y).2.2 rfl)
    change (∑ j, t j * exteriorOperator b true β α i j) +
      (∑ j, t j * exteriorOperator b false β α i j) =
      t i * (@ite k (α = β) (Classical.propDecidable _) 1 0)
    simp only [exteriorOperator, ↓reduceIte, Bool.false_eq_true]
    rw [matrix_car_apply]
    by_cases h : α = β <;> simp [h, eq_comm]
  rw [← F.value_tensorProduct, F.value_eq_of_mutual h]
  exact F.value_add_le (B := P.Basis) P.coeff M.coeff

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedEndpointOperation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Acting at a single endpoint of a marked tensor

Appendix A.3 places both exterior operators at the same endpoint of the first
marked leg. One wire supplies the exterior index held by the other endpoint.
The second marked leg and all background indices pass through unchanged.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open scoped Classical

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

namespace TwoMarkedNode

variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]
  (W : TwoMarkedNode k J I K) (op : H → H → I → I → k)

/-- Apply the matrix to the old marked leg at the row endpoint, using a wire to
supply the column index. Coincident endpoints are allowed. -/
theorem child_same_right_restriction (s p y : J) :
    Restricts (tensorProduct (W.place p y) (WireTensor.wire s p H))
      ((W.child s p op).place p y) := by
  let P := W.place p y
  let U := tensorProduct P (WireTensor.wire s p H)
  let V := (W.child s p op).place p y
  let L (j : J) (o : V.Basis j) (z : U.Basis j) : k :=
    (if o.1.1 = z.1.1 ∧ o.2.2 = z.1.2.2 ∧ o.1.2.1 = z.2.1 then 1 else 0) *
      (if h : j = p then op (o.1.2.2 h) (z.2.2 h) (o.2.1 h) (z.1.2.1 h) else 1)
  refine ⟨L, ?_⟩
  funext o
  let e : (((∀ j, W.Basis j) × I × K) × (H × H)) ≃ ((j : J) → U.Basis j) :=
    ((markedPairEquiv W.Basis I K p y).prodCongr (wirePairEquiv H s p)).trans
      (Equiv.arrowProdEquivProdArrow J P.Basis (WireTensor.wire (k := k) s p H).Basis).symm
  let f (z : (j : J) → U.Basis j) := (∏ j, L j (o j) (z j)) * U.coeff z
  let bg (j : J) := (o j).1.1
  let idx := (o p).2.1 rfl
  let second := (o y).2.2 rfl
  let col := (o s).1.2.1 rfl
  let row := (o p).1.2.2 rfl
  have eval (b : ∀ j, W.Basis j) (old : I) (v : K) (r t : H) :
      f (e ((b,old,v),(r,t))) =
        (if bg = b ∧ second = v ∧ col = r then 1 else 0) *
          op row t idx old * (W.coeff b old v * (if r = t then 1 else 0)) := by
    change (∏ j, (if (o j).1.1 = b j ∧ (o j).2.2 = (fun _ ↦ v) ∧ (o j).1.2.1 = (fun _ ↦ r)
      then (1 : k) else 0) *
        (if h : j = p then op ((o j).1.2.2 h) t ((o j).2.1 h) old else 1)) *
      (W.coeff b old v * (if r = t then 1 else 0)) = _
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    have hp : (∀ j, (o j).1.1 = b j ∧ (o j).2.2 = (fun _ ↦ v) ∧ (o j).1.2.1 = (fun _ ↦ r)) ↔
        bg = b ∧ second = v ∧ col = r := by
      constructor
      · intro h
        exact ⟨funext (fun j ↦ (h j).1), congrFun (h y).2.1 rfl, congrFun (h s).2.2 rfl⟩
      · rintro ⟨rfl,rfl,rfl⟩ j
        refine ⟨rfl, ?_, ?_⟩
        all_goals funext h; subst j; rfl
    simp only [hp]
    rw [Fintype.prod_dite_eq']
  change (∑ z, f z) = V.coeff o
  rw [← e.sum_comp f]
  simp_rw [Fintype.sum_prod_type, eval]
  simp [ite_mul, mul_ite, ite_and, V, place, twoMarked, child, bg, col, row, idx, second,
    mul_comm]

/-- At the column endpoint, swap the two exterior legs before applying the matrix. -/
theorem child_same_left_restriction (s p y : J) :
    Restricts (tensorProduct (W.place s y) (WireTensor.wire s p H))
      ((W.child s p op).place s y) := by
  have h := W.child_same_right_restriction (fun α β ↦ op β α) p s y
  refine ((Restricts.refl _).tensorProduct (wire_swap s p H).1).trans (h.trans ?_)
  let P := (W.child p s (fun α β ↦ op β α)).place s y
  let V := (W.child s p op).place s y
  let e (j : J) : V.Basis j ≃ P.Basis j :=
    { toFun z := ((z.1.1, z.1.2.2, z.1.2.1), z.2)
      invFun z := ((z.1.1, z.1.2.2, z.1.2.1), z.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (restricts_of_reindex (T := P) (U := V) e (fun _ ↦ rfl)).1

/-- Both operators can act at either endpoint. The single exterior wire costs
its dimension raised to the distance between the two fixed endpoints. -/
theorem value_child_same_le (F : SpectralPoint k J) (s p x y : J) (hx : x = s ∨ x = p)
    (hH : 0 < Fintype.card H) :
    (F.value ((W.child s p op).place x y) : ℝ) ≤
      (F.value (W.place x y) : ℝ) * (Fintype.card H : ℝ) ^ F.wireDistance s p := by
  have h : Restricts (tensorProduct (W.place x y) (WireTensor.wire s p H))
      ((W.child s p op).place x y) := by
    rcases hx with rfl | rfl
    · exact W.child_same_left_restriction op _ _ _
    · exact W.child_same_right_restriction op _ _ _
  have hb := NNReal.coe_le_coe.mpr (F.monotone h)
  rwa [F.value_tensorProduct, NNReal.coe_mul, F.value_wire_equiv _ _ (Fintype.equivFin H),
    F.value_wire_eq_rpow _ _ hH] at hb

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TwoMarkedSplitBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.contractVector_single _root_.Lemmata.FockCircuits.Fock.createVector_single _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoint estimates for the children of an exterior split

The second marked index is held in the background when applying the local
operations of Appendix A.2 to a child from Appendix A.3.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.TwoMarkedNode

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J]
variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]

/-- Regroup the second marked index with the background so that the child
has precisely the three movable roles used in the one-mark exterior split. -/
theorem child_splitMarkedTerm_mutual (W : TwoMarkedNode k J I K) (s p x y : J)
    (op : H → H → I → I → k) :
    let P := (W.child s p op).place x y
    let V := splitMarkedTerm (fun j => W.Basis j × (j = y → K)) I H x s p
      (holdSecond W.Basis I K W.coeff y) (fun i j β α => op β α i j)
    Restricts P V ∧ Restricts V P := by
  let P := (W.child s p op).place x y
  let V := splitMarkedTerm (fun j => W.Basis j × (j = y → K)) I H x s p
    (holdSecond W.Basis I K W.coeff y) (fun i j β α => op β α i j)
  let e (j : J) : V.Basis j ≃ P.Basis j :=
    { toFun z := ((z.1.1, z.2 (some false), z.2 (some true)), z.2 none, z.1.2)
      invFun z := ((z.1.1, z.2.2), fun r => match r with
        | none => z.2.1
        | some false => z.1.2.1
        | some true => z.1.2.2)
      right_inv _ := rfl
      left_inv z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext r
        rcases r with _ | (_ | _) <;> rfl }
  exact restricts_of_reindex e (fun _ => rfl)

/-- The ordinary endpoint bound uses the exterior level itself as the
identity wire for either child. -/
theorem value_exteriorChild_same_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (s i j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b s).place (A i) (B j)) : ℝ) ≤
      (q.choose b : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A i) (B j)) : ℝ) := by
  have hi : A i = A false ∨ A i = A true := by cases i <;> simp
  have hH : 0 < Fintype.card (Level q b) := by
    rw [card_level]
    exact Nat.choose_pos hbq.le
  simpa only [exteriorChild, card_level, mul_comm] using
    W.value_child_same_le (exteriorOperator b s) F (A false) (A true) (A i) (B j) hi hH

private theorem level_nonempty {q b : ℕ} (h : b ≤ q) : Nonempty (Level q b) :=
  Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos h)

/-- At the column endpoint the positive branch is supplied from the row
endpoint through the level one degree higher. -/
theorem value_exteriorChild_plus_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b true).place (A false) (B j)) : ℝ) ≤
      (q.choose (b+1) : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A true) (B j)) : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Level q b) := level_nonempty hbq.le
  have : Nonempty (Level q (b+1)) := level_nonempty hbq
  let op := exteriorOperator (k := k) (q := q) b true
  have hc := F.value_eq_of_mutual (W.child_splitMarkedTerm_mutual (A false) (A true)
    (A false) (B j) op)
  have hp := F.value_eq_of_mutual (twoMarked_first_mutual W.Basis (Fin q) K W.coeff (A true) (B j))
  change (F.value ((W.child (A false) (A true) op).place (A false) (B j)) : ℝ) ≤
    _ * (F.value (twoMarked W.Basis (Fin q) K W.coeff (A true) (B j)) : ℝ)
  rw [hc, hp]
  have h := F.value_splitMarkedTerm_le_plus (fun p => W.Basis p × (p = B j → K))
    (Fin q) (Level q b) (Level q (b+1)) (A false) (A false) (A true) (A true)
    (holdSecond W.Basis (Fin q) K W.coeff (B j)) (fun i l β α => op β α i l)
    (fun i α z => entry k (Fock.create k i) z α)
    (fun l β z => entry k (Fock.contract k l) β z)
    (fun _ _ _ _ => by simp [op, exteriorOperator, mul_comm])
  simpa only [card_level, F.wireDistance_self, Real.rpow_zero, one_mul, mul_comm] using h

/-- At the row endpoint the negative branch is supplied from the column
endpoint through the level one degree lower. -/
theorem value_exteriorChild_minus_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b false).place (A true) (B j)) : ℝ) ≤
      (q.choose (b-1) : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A false) (B j)) : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Level q b) := level_nonempty hbq.le
  have : Nonempty (Level q (b-1)) := level_nonempty (by omega)
  let op := exteriorOperator (k := k) (q := q) b false
  have hc := F.value_eq_of_mutual (W.child_splitMarkedTerm_mutual (A false) (A true)
    (A true) (B j) op)
  have hp := F.value_eq_of_mutual (twoMarked_first_mutual W.Basis (Fin q) K W.coeff (A false) (B j))
  change (F.value ((W.child (A false) (A true) op).place (A true) (B j)) : ℝ) ≤
    _ * (F.value (twoMarked W.Basis (Fin q) K W.coeff (A false) (B j)) : ℝ)
  rw [hc, hp]
  have h := F.value_splitMarkedTerm_le_minus (fun p => W.Basis p × (p = B j → K))
    (Fin q) (Level q b) (Level q (b-1)) (A true) (A false) (A true) (A false)
    (holdSecond W.Basis (Fin q) K W.coeff (B j)) (fun i l β α => op β α i l)
    (fun l α z => entry k (Fock.contract k l) z α)
    (fun i β z => entry k (Fock.create k i) β z)
    (fun _ _ _ _ => by simp [op, exteriorOperator, mul_comm])
  simpa only [card_level, F.wireDistance_self, Real.rpow_zero, one_mul, mul_comm] using h

end WireTensor.TwoMarkedNode

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireCoupling
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_copies _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coupling the endpoint choices of two spectral wire intervals

The recursive split in Appendix A.3 keeps the two marked legs open at every
node. Dividing by the product of the ancestor diagonal-wire values gives a
subadditive binary tree, whose endpoint values obey the shrinking cost tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open SpectralGeometry

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)

theorem wireEndpointTable_gap (A B : Bool → J) (j : Bool) :
    |columnGap (F.wireEndpointTable A B) j| ≤ F.wireDistance (A false) (A true) := by
  apply abs_le.mpr
  change -F.wireDistance (A false) (A true) ≤
      F.wireDistance (A false) (B j) - F.wireDistance (A true) (B j) ∧
      F.wireDistance (A false) (B j) - F.wireDistance (A true) (B j) ≤
      F.wireDistance (A false) (A true)
  have h₀ := F.wireDistance_triangle (A true) (A false) (B j)
  rw [F.wireDistance_comm (A true) (A false)] at h₀
  have h₁ := F.wireDistance_triangle (A false) (A true) (B j)
  constructor <;> linarith

private theorem endpoint_cost_eq_of_zero {u v : ℝ} (A B : Bool → J)
    (ht : F.wireDistance (A false) (A true) = 0) (ρ π : EndpointCoupling u v) :
    ρ.cost (F.wireEndpointTable A B) = π.cost (F.wireEndpointTable A B) := by
  have hgap (j) : columnGap (F.wireEndpointTable A B) j = 0 :=
    abs_nonpos_iff.mp (ht ▸ F.wireEndpointTable_gap A B j)
  apply sub_eq_zero.mp
  simp only [coupling_cost_sub, hgap, sub_self, mul_zero]

private theorem ancestry_pos {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {M : EndpointTable} (hgap : ∀ j, |columnGap M j| ≤ t) (p : List Bool) :
    0 < ancestry q t M p := by
  induction p using List.reverseRecOn with
  | nil => simp [ancestry]
  | append_singleton p b ih =>
    have hlev := couplingLevel_bounds hq ht (leafTable_columnGap_mem M p hgap)
    have hn := Nat.choose_pos hlev.2.1.le
    simpa only [ancestry, List.reverseRecOn_concat] using mul_pos ih
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) t)

private theorem level_wire_value (A : Bool → J) {q b : ℕ} (hb : b ≤ q) :
    (F.value (WireTensor.wire (A false) (A true) (ExteriorLevels.Level q b)) : ℝ) =
    (q.choose b : ℝ) ^ F.wireDistance (A false) (A true) := by
  rw [F.value_wire_equiv _ _ (Fintype.equivFin _), ExteriorLevels.card_level]
  exact F.value_wire_eq_rpow _ _ (Nat.choose_pos hb)

private theorem normalized_same {x y D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (h : x ≤ H*y) : x / (D*H) ≤ y/D := by
  apply (div_le_div_iff₀ (mul_pos hD hH) hD).2
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hD.le

private theorem normalized_cross {x y D H C t : ℝ} (hD : 0 < D) (hH : 0 < H) (hC : 0 ≤ C)
    (h : x ≤ C ^ t * y) : x / (D * H ^ t) ≤ (C/H) ^ t * (y/D) := by
  have ht := Real.rpow_pos_of_pos hH t
  rw [Real.div_rpow hC hH.le, div_mul_div_comm, mul_comm (H ^ t) D]
  exact div_le_div_of_nonneg_right h (mul_pos hD ht).le

private theorem normalized_split {x y z D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (h : x*H ≤ y+z) : x/D ≤ y/(D*H) + z/(D*H) := by
  rw [← add_div, div_le_div_iff₀ hD (mul_pos hD hH)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hD.le

private theorem coupling_wire_power_bound {q : ℕ} (hq : 2 ≤ q)
    (A B : Bool → J) (c x : J) {u v : ℝ} (ρ π : EndpointCoupling u v)
    (ht : 0 < F.wireDistance (A false) (A true))
    (independent : ∀ W : TwoMarkedNode k J (Fin q) (Fin q), (F.value (W.place c x) : ℝ) ≤
      ∏ i, ∏ j, (F.value (W.place (A i) (B j)) : ℝ) ^ ρ.mass i j)
    (a : ℕ) :
    (q : ℝ) ^ F.wireDistance c x ≤ (2 : ℝ) ^ a *
      (q : ℝ) ^ (π.cost (F.wireEndpointTable A B) + 2 * F.wireDistance (A false) (A true) * (1/2)^a) := by
  let t := F.wireDistance (A false) (A true)
  let M := F.wireEndpointTable A B
  let W (p : List Bool) := couplingNode (k := k) q t A M p
  let D (p : List Bool) := ancestry q t M p
  let b (p : List Bool) := couplingLevel q t (leafTable M p)
  let H (p : List Bool) := (q.choose (b p) : ℝ) ^ t
  let V (p : List Bool) (i j : J) := (F.value ((W p).place i j) : ℝ) / D p
  have hgap : ∀ j, |columnGap M j| ≤ t := F.wireEndpointTable_gap A B
  have hD (p) : 0 < D p := ancestry_pos hq ht hgap p
  have hb (p) : 1 ≤ b p ∧ b p < q := by
    obtain ⟨h₁, h₂, _⟩ := couplingLevel_bounds hq ht (leafTable_columnGap_mem M p hgap)
    exact ⟨h₁, h₂⟩
  have hdim (p) : 0 < (q.choose (b p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hb p).2.le)
  have hH (p) : 0 < H p := Real.rpow_pos_of_pos (hdim p) t
  have hV (p : List Bool) (s : Bool) (i j : J) : V (p ++ [s]) i j =
      (F.value (((W p).exteriorChild (A false) (A true) (b p) s).place i j) : ℝ) / (D p * H p) := by
    simp only [V, W, D, H, b, couplingNode, ancestry, List.reverseRecOn_concat]
  have hroot (i j : J) : V [] i j = (q : ℝ) ^ F.wireDistance i j := by
    simp only [V, W, D, couplingNode, ancestry, List.reverseRecOn_nil, div_one, TwoMarkedNode.value_wire]
    exact F.value_wire_eq_rpow _ _ (by omega)
  have hend := endpoint_tree_bounds hq ht a M hgap (fun p i j => V p (A i) (B j))
    (fun p i j => div_nonneg (NNReal.coe_nonneg _) (hD p).le) (fun i j => (hroot (A i) (B j)).le)
    (fun p _ s i j => by
      rw [hV]
      exact normalized_same (hD p) (hH p) ((W p).value_exteriorChild_same_le F A B (b p) (hb p).2 s i j))
    (fun p _ j => by
      rw [hV]
      exact normalized_cross (hD p) (hdim p) (Nat.cast_nonneg _)
        ((W p).value_exteriorChild_plus_le F A B (b p) (hb p).2 j))
    (fun p _ j => by
      rw [hV]
      exact normalized_cross (hD p) (hdim p) (Nat.cast_nonneg _)
        ((W p).value_exteriorChild_minus_le F A B (b p) (hb p).2 j))
  rw [← hroot c x]
  apply coupling_tree_bound ρ π M hgap (by exact_mod_cast (show 1 ≤ q by omega)) a (fun p => V p c x)
  · intro p _
    rw [hV, hV]
    apply normalized_split (hD p) (hH p)
    have h := TwoMarkedNode.value_exterior_split F (W p) (A false) (A true) c x (b p)
    have h' := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_mul, NNReal.coe_add, F.level_wire_value A (hb p).2.le] at h'
    exact h'
  · intro p hp
    exact normalized_endpoint_product_bound ρ (by exact_mod_cast (show 0 < q by omega)) (hD p)
      (fun _ _ => NNReal.coe_nonneg _) (independent (W p)) (hend p hp.le)

/-- The two-mark independent product inequality implies the bound for every endpoint coupling. -/
theorem wireDistance_endpointCoupling_of_product_bound (A B : Bool → J) (c x : J)
    {u v : ℝ} (ρ π : EndpointCoupling u v)
    (independent : ∀ q : ℕ, 2 ≤ q → ∀ W : TwoMarkedNode k J (Fin q) (Fin q),
      (F.value (W.place c x) : ℝ) ≤
      ∏ i, ∏ j, (F.value (W.place (A i) (B j)) : ℝ) ^ ρ.mass i j) :
    F.wireDistance c x ≤ π.cost (F.wireEndpointTable A B) := by
  rcases (F.wireDistance_nonneg (A false) (A true)).eq_or_lt with hzero | ht
  · have val (i j : J) : (F.value ((TwoMarkedNode.wire 2).place i j) : ℝ) = (2 : ℝ) ^ F.wireDistance i j := by
      rw [TwoMarkedNode.value_wire]
      exact F.value_wire_eq_rpow _ _ (by decide : 0 < 2)
    have h := normalized_endpoint_product_bound (N := F.wireEndpointTable A B) (D := 1)
      ρ (by norm_num : (0 : ℝ) < 2) (by norm_num) (fun _ _ => NNReal.coe_nonneg _)
      (independent 2 (by decide) (TwoMarkedNode.wire 2))
      (fun i j => by simp only [div_one, val, wireEndpointTable]; rfl)
    rw [div_one, val, F.endpoint_cost_eq_of_zero A B hzero.symm ρ π] at h
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  · apply le_of_dyadic_amplification
    intro a n hn
    have hq : 2 ≤ (2:ℕ)^n := (le_refl 2).trans
      (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      F.coupling_wire_power_bound hq A B c x ρ π ht (independent _ hq) a

/-- Equation (A.3). Every coupling of the endpoint choices bounds the
distance between the two fractional points. -/
theorem wireDistance_endpointCoupling (A B : Bool → J) (c x : J) {u v : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hc : @WireGeometry.AtFraction J F.wirePseudoMetric (A false) (A true) u c)
    (hx : @WireGeometry.AtFraction J F.wirePseudoMetric (B false) (B true) v x)
    (π : EndpointCoupling u v) :
    F.wireDistance c x ≤ π.cost (F.wireEndpointTable A B) := by
  apply F.wireDistance_endpointCoupling_of_product_bound A B c x (independentCoupling hu hv) π
  intro q _ W
  exact F.value_twoMarked_atFraction_le W.Basis (Fin q) (Fin q) W.coeff A B c x hu hv hc hx

/-- Lemma 2.2. Interpolating at the same fraction on two wire intervals
bounds the distance by the correspondingly weighted endpoint distances. -/
theorem fractionTransport :
    @WireGeometry.FractionTransport J F.wirePseudoMetric := by
  intro a b c d x y t ht₀ ht₁ hx hy
  let A (i : Bool) := if i then b else a
  let B (i : Bool) := if i then d else c
  have ht := And.intro ht₀ ht₁
  have e := F.wireDistance_endpointCoupling A B x y ht ht hx hy (diagonalCoupling ht)
  change F.wireDistance x y ≤ (1-t) * F.wireDistance a c + t * F.wireDistance b d
  simpa only [EndpointCoupling.cost, wireEndpointTable, A, B, diagonalCoupling,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero] using e

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralMidpointToCAT
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From midpoint comparison to CAT(0) comparison

Section 4.1 passes from (4.1) to the full geodesic inequality (4.2). Along a
constant-speed segment, subtracting the comparison quadratic from the squared
distance gives a continuous midpoint-convex function that vanishes at both
ends. At a maximum, express its parameter as the midpoint of an interval with
one end at a boundary point. The maximum is then at most half itself.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open scoped unitInterval
open VPVNP.SpectralGeometry

/-- A continuous midpoint-convex function vanishing at both ends of the unit interval is
nonpositive on the whole interval. -/
private theorem nonpos_of_midpoint_convex {f : I → ℝ} (hf : Continuous f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hm : ∀ s m t : I, (m : ℝ) = ((s : ℝ) + t)/2 → 2 * f m ≤ f s + f t) :
    ∀ t, f t ≤ 0 := by
  obtain ⟨m, _, hmMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hmax := isMaxOn_univ_iff.mp hmMax
  have hnonpos : f m ≤ 0 := by
    by_cases h : (m : ℝ) ≤ 1/2
    · let r : I := ⟨2 * (m : ℝ), mul_nonneg (by norm_num) m.property.1, by linarith⟩
      have hr := hm 0 m r (by change (m : ℝ) = (0 + 2*(m:ℝ))/2; ring)
      linarith only [hr, h₀, hmax r]
    · let l : I := ⟨2*(m:ℝ)-1, by linarith, by linarith [m.property.2]⟩
      have hl := hm l m 1 (by change (m : ℝ) = (2*(m:ℝ)-1+1)/2; ring)
      linarith only [hl, h₁, hmax l]
  exact fun t ↦ (hmax t).trans hnonpos

variable {X : Type*} [MetricSpace X]

/-- The squared midpoint comparison (4.1) implies the full CAT(0) inequality (4.2). -/
theorem hasCATZeroSegments_of_midpoint (hf : HasFractions X) (hT : FractionTransport X)
    (hm : ∀ x y z m : X, AtFraction x y (1/2) m →
      2 * dist z m ^ 2 + (1/2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2) :
    HasCATZeroSegments X := by
  intro a b t ht ht'
  have hfrac (x y : X) (s : I) : ∃! w, AtFraction x y (s : ℝ) w := by
    obtain ⟨w, hw⟩ := hf x y s s.property.1 s.property.2
    exact ⟨w, hw, fun u hu ↦ atFraction_unique hT s.property.1 s.property.2 hu hw⟩
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_constantSpeedSegment hfrac a b
  let u : I := ⟨t, ht, ht'⟩
  refine ⟨g u, fun z ↦ ?_⟩
  let f (s : I) := dist z (g s)^2 - ((1-(s:ℝ)) * dist z a^2 + s * dist z b^2 -
    s * (1-s) * dist a b^2)
  have hcg := continuous_of_constantSpeed a b hg
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have h₀ : f 0 = 0 := by simp [f, hg₀]
  have h₁ : f 1 = 0 := by simp [f, hg₁]
  apply sub_nonpos.mp (nonpos_of_midpoint_convex hcf h₀ h₁ ?_ u)
  intro s m v hmid
  have hgm : AtFraction (g s) (g v) (1/2) (g m) := by
    constructor
    · rw [hg, hg, hmid, show (s:ℝ) - ((s:ℝ)+v)/2 = (1/2)*((s:ℝ)-v) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
    · rw [hg, hg, hmid, show ((s:ℝ)+v)/2 - v = (1/2)*((s:ℝ)-v) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
  have h := hm _ _ z _ hgm
  rw [hg, mul_pow, sq_abs] at h
  dsimp only [f]
  rw [hmid]
  linarith only [h]

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralTangent
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rescaling at a basepoint of a wire metric space

Lemma 4.1 passes to a simultaneous limit of rescaled configurations. An
ultrafilter tending to infinity takes that limit for all bounded marked
sequences at once. Its pseudometric retains every finite configuration when
the cone of spectral configurations is closed. Fractional points can be
chosen term by term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X]

theorem tangentFilter_le_atTop : (tangentFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

variable {o : X}

/-- Rescaled distances converge to the distance in the tangent pseudometric. -/
theorem tangent_dist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter (𝓝 (dist a b)) :=
  tangentDist_tendsto a b

theorem tangent_dist_eq_of_tendsto {a b : Tangent o} {v : ℝ}
    (h : Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) atTop (𝓝 v)) :
    dist a b = v :=
  tendsto_nhds_unique (tangent_dist_tendsto a b) (h.mono_left tangentFilter_le_atTop)

/-- A geodesic fraction can be taken independently at each term. -/
theorem tangent_hasFractions (hf : HasFractions X) (o : X) : HasFractions (Tangent o) := by
  intro a b t ht ht'
  choose p hp using fun n ↦ hf (a.point n) (b.point n) t ht ht'
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨C, hC⟩ := bounded_pair a b
  have hbounded (n : ℕ) : tangentScale n * dist o (p n) ≤ A + t*C := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle o (a.point n) (p n)) (tangentScale_pos n).le
    rw [mul_add, (hp n).1, mul_left_comm] at htri
    exact htri.trans (add_le_add (hA n) (mul_le_mul_of_nonneg_left (hC n) ht))
  let q : Tangent o := ⟨p, A+t*C, hbounded⟩
  refine ⟨q, ?_, ?_⟩
  · apply tendsto_nhds_unique (tangent_dist_tendsto a q)
    exact ((tangent_dist_tendsto a b).const_mul t).congr fun n ↦ by simp [q, (hp n).1, mul_left_comm]
  · apply tendsto_nhds_unique (tangent_dist_tendsto q b)
    exact ((tangent_dist_tendsto a b).const_mul (1-t)).congr fun n ↦ by simp [q, (hp n).2, mul_left_comm]

/-- Finite configurations pass to the tangent space by closedness of each
realizable cone. The common positive scale absorbs the rescaling factor. -/
theorem tangent_realizableConfigurations {k : Type*} [Field k]
    (h : RealizableConfigurations k X) (o : X) : RealizableConfigurations k (Tangent o) := by
  intro n p
  apply (WireTensor.RealizableUpToScale.isClosed (k := k) (ι := Fin n)).mem_of_tendsto (f := fun i a b ↦
    tangentScale i * dist ((p a).point i) ((p b).point i)) (b := (tangentFilter : Filter ℕ))
  · exact tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ tangent_dist_tendsto _ _
  · exact Eventually.of_forall fun i ↦ (h n (fun a ↦ (p a).point i)).smul (tangentScale_pos i)

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralTangentRay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rays in the rescaled tangent space

The rescaling of three geodesic segments in Lemma 4.1 produces rays. For
each pair with common origin their equal-parameter distance is exactly
linear, with slope the infimum of the original positive-parameter ratios.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [MetricSpace X]

theorem exists_radialSegment (hf : HasFractions X) (hT : FractionTransport X) (o x : X) :
    Nonempty (RadialSegment o x) := by
  obtain ⟨g, hg0, hg1, hg⟩ := SpectralGeometry.exists_constantSpeedSegment
    (fun a b t ↦ by
      obtain ⟨z, hz⟩ := hf a b t t.property.1 t.property.2
      exact ⟨z, hz, fun w hw ↦ atFraction_unique hT t.property.1 t.property.2 hw hz⟩) o x
  let p (t : ℝ) := if h : t ∈ Icc (0 : ℝ) 1 then g ⟨t,h⟩ else o
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩
  · simpa [p] using hg0
  · simpa [p] using hg1
  · intro r hr s hs
    simpa only [p, dite_eq_left hr, dite_eq_left hs, mul_comm] using hg ⟨r,hr⟩ ⟨s,hs⟩

variable {o x y : X}

private theorem RadialSegment.fraction (a : RadialSegment o x) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 < t) (ht' : t ≤ 1) : AtFraction o (a.path t) (s/t) (a.path s) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs, hst.trans ht'⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.le, ht'⟩
  constructor
  · rw [a.origin_dist _ hs', a.origin_dist _ htI]
    field_simp
  · rw [a.speed s hs' t htI, a.origin_dist _ htI, abs_of_nonpos (sub_nonpos.mpr hst)]
    field_simp
    ring

theorem radial_ratio_mono (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y) :
    MonotoneOn (fun t ↦ dist (a.path t) (b.path t) / t) (Ioc 0 1) := by
  intro s hs t ht hst
  have h := hT (div_nonneg hs.1.le ht.1.le) ((div_le_one ht.1).mpr hst)
    (a.fraction hs.1.le hst ht.1 ht.2) (b.fraction hs.1.le hst ht.1 ht.2)
  rw [dist_self, mul_zero, zero_add] at h
  apply (div_le_iff₀ hs.1).mpr
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem radialSlope_le_ratio (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    radialSlope a b ≤ dist (a.path t) (b.path t)/t := by
  apply csInf_le _ (mem_image_of_mem _ ht)
  exact ⟨0, fun _ ⟨s, hs, h⟩ ↦ h ▸ div_nonneg dist_nonneg hs.1.le⟩

theorem radialSlope_le_dist (a : RadialSegment o x) (b : RadialSegment o y) :
    radialSlope a b ≤ dist x y := by
  simpa only [a.finish, b.finish, div_one] using
    radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩

private theorem parameter_eventually (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / tangentScale n ∈ Icc 0 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn
  exact ⟨div_nonneg hr (tangentScale_pos n).le, (div_le_one (tangentScale_pos n)).mpr
    (by unfold tangentScale; linarith)⟩

/-- The ray inherits the speed of its original segment. -/
theorem tangentRay_speed (a : RadialSegment o x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (tangentRay a r) (tangentRay a s) = dist o x * |r-s| := by
  apply tangent_dist_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [parameter_eventually r hr, parameter_eventually s hs] with n hnr hns
  change _ = tangentScale n * dist (rayValue a r n) (rayValue a s n)
  rw [rayValue, rayValue, ite_eq_left hnr, ite_eq_left hns, a.speed _ hnr _ hns,
    ← sub_div, abs_div, abs_of_pos (tangentScale_pos n)]
  field_simp [(tangentScale_pos n).ne']

/-- The distance between two rays at time `r` is exactly `r` times their
common infinitesimal separation. -/
theorem tangentRay_cross (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y)
    {r : ℝ} (hr : 0 ≤ r) : dist (tangentRay a r) (tangentRay b r) = radialSlope a b * r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · apply tangent_dist_eq_of_tendsto
    simp [tangentRay, rayValue, a.start, b.start]
  let d := dist (tangentRay a r) (tangentRay b r)
  have hd := tangent_dist_tendsto (tangentRay a r) (tangentRay b r)
  let q := fun t ↦ dist (a.path t) (b.path t)/t
  have heq : ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ),
      tangentScale n * dist ((tangentRay a r).point n) ((tangentRay b r).point n) =
      r * q (r / tangentScale n) := by
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n ht
    simp only [tangentRay, rayValue, ite_eq_left ht, q]
    field_simp [hr.ne']
  have hlim : Tendsto (fun n ↦ r * q (r / tangentScale n)) tangentFilter (𝓝 d) := hd.congr' heq
  apply le_antisymm
  · rw [← div_le_iff₀ hr]
    apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    apply (div_le_iff₀ hr).mpr
    apply le_of_tendsto hlim
    have htend : ∀ᶠ n : ℕ in atTop, r / tangentScale n ≤ t := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r / t)] with n hn
      apply (div_le_iff₀ (tangentScale_pos n)).mpr
      have := (div_le_iff₀ ht.1).mp hn
      unfold tangentScale
      nlinarith only [this, ht.1.le]
    filter_upwards [tangentFilter_le_atTop htend, tangentFilter_le_atTop (parameter_eventually r hr.le)]
      with n hn hi
    exact (mul_le_mul_of_nonneg_left (radial_ratio_mono hT a b ⟨div_pos hr (tangentScale_pos n), hi.2⟩ ht hn)
      hr.le).trans_eq (mul_comm _ _)
  · rw [mul_comm]
    apply ge_of_tendsto hlim
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n hn
    exact mul_le_mul_of_nonneg_left (radialSlope_le_ratio a b ⟨div_pos hr (tangentScale_pos n), hn.2⟩) hr.le

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralOppositeRays
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Opposite rays in the spectral tangent space

At a midpoint the rays toward the two original endpoints separate at twice
the speed of either ray. Applying the triangle inequality to points arbitrarily
far along those rays gives the quadratic comparison of Lemma 4.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable {X : Type*} [MetricSpace X] {x y o : X}

/-- Equal-parameter points on the two halves of a segment have exactly the
sum of their distances from the midpoint. -/
theorem opposite_segment_distance (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (a.path t) (b.path t) = 2 * t * dist o x := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hxy : dist x y = 2 * dist o x := by linarith only [hx]
  have hy : dist o y = dist o x := by linarith only [ho.2, hx]
  have hxa := a.speed 1 (by simp) t ht
  have hby := b.speed t ht 1 (by simp)
  have hao := a.speed t ht 0 (by simp)
  have hob := b.speed 0 (by simp) t ht
  rw [a.finish, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hxa
  rw [b.finish, hy, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hby
  rw [a.start, sub_zero, abs_of_nonneg ht.1] at hao
  rw [b.start, hy, zero_sub, abs_neg, abs_of_nonneg ht.1] at hob
  have hu := dist_triangle (a.path t) o (b.path t)
  have hl := (dist_triangle x (a.path t) y).trans
    (add_le_add (le_rfl (a := dist x (a.path t))) (dist_triangle (a.path t) (b.path t) y))
  rw [hxa, hby, hxy] at hl
  rw [hao, hob] at hu
  linarith only [hl, hu]

/-- Opposite directions at a midpoint attain the full separation speed. -/
theorem radialSlope_opposite (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) : radialSlope a b = 2 * dist o x := by
  have hratio (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      dist (a.path t) (b.path t) / t = 2 * dist o x := by
    rw [opposite_segment_distance ho a b ⟨ht.1.le, ht.2⟩]
    field_simp [ht.1.ne']
  apply le_antisymm
  · exact (radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩).trans_eq
      (hratio 1 ⟨zero_lt_one, le_rfl⟩)
  · apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    exact (hratio t ht).ge

/-- Opposite rays in the tangent space have linear separation at every
nonnegative parameter, including parameters beyond the original endpoints. -/
theorem tangentRay_opposite (hT : FractionTransport X) (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay b t) = 2 * t * dist o x := by
  rw [tangentRay_cross hT a b ht, radialSlope_opposite ho a b]
  ring

/-- If the two distances to the opposite rays obey the Euclidean quadratic
formula, the triangle inequality at arbitrarily large parameters bounds the
sum of the two squared distances at unit parameter. -/
theorem opposite_ray_quadratic_bound {A B α β : ℝ} (hA : 0 ≤ A) (a b : ℝ → ℝ)
    (htri : ∀ t, 0 ≤ t → 2 * t * A ≤ a t + b t)
    (ha : ∀ t, 0 ≤ t → a t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (α ^ 2 - A ^ 2 - B ^ 2))
    (hb : ∀ t, 0 ≤ t → b t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (β ^ 2 - A ^ 2 - B ^ 2)) :
    2 * (A ^ 2 + B ^ 2) ≤ α ^ 2 + β ^ 2 := by
  by_contra! h
  let gap := 2 * (A ^ 2 + B ^ 2) - (α ^ 2 + β ^ 2)
  have hgap : 0 < gap := sub_pos.mpr h
  let t := (2 * B ^ 2 + 1) / gap
  have ht : 0 ≤ t := div_nonneg (by positivity) hgap.le
  have hmul : t * gap = 2 * B ^ 2 + 1 := div_mul_cancel₀ _ hgap.ne'
  have hsq := (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) ht) hA)
    ((mul_nonneg (mul_nonneg (by norm_num) ht) hA).trans (htri t ht))).mpr (htri t ht)
  dsimp only [gap] at hmul
  nlinarith only [hsq, sq_nonneg (a t - b t), ha t ht, hb t ht, hmul]

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralSectorMap
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation on a sector of the spectral wire geometry

Section 4.1 constructs a sector from two constant-speed segments or rays
whose distance at parameter `r` equals `c * r`. Equation (2.2) forces
affine interpolation of sector coordinates to trace a constant-speed segment.
Taking the radial parameter set to be `Icc 0 R` gives a triangle, and taking
it to be `Ici 0` gives the entire quadrant.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- Convexity of the radial interval gives convexity of the sector. -/
theorem sectorDomain_convex {S : Set ℝ} (hS : Convex ℝ S) : Convex ℝ (sectorDomain S) := by
  intro p hp q hq u v hu hv huv
  refine ⟨add_nonneg (mul_nonneg hu hp.1) (mul_nonneg hv hq.1),
    add_nonneg (mul_nonneg hu hp.2.1) (mul_nonneg hv hq.2.1), ?_⟩
  change u*p.1+v*q.1 + (u*p.2+v*q.2) ∈ S
  rw [show u*p.1+v*q.1 + (u*p.2+v*q.2) = u*(p.1+p.2)+v*(q.1+q.2) by ring]
  exact hS hp.2.2 hq.2.2 hu hv huv

theorem sectorRatio_mul (p : ℝ × ℝ) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    p.2 / (p.1 + p.2) * (p.1 + p.2) = p.2 := by
  by_cases h : p.1 + p.2 = 0
  · have : p.2 = 0 := by linarith
    simp [this]
  · exact div_mul_cancel₀ _ h

theorem sectorPoint_radial_fraction (hf : HasFractions X) (a b : ℝ → X) (p : ℝ × ℝ)
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    AtFraction (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2)) (sectorPoint hf a b p) := by
  rw [sectorPoint, dite_eq_left ⟨hp₁, hp₂⟩]
  exact Exists.choose_spec _

/-- Distances from the two ends of the chord at the given radius. -/
theorem sectorPoint_boundary_distances (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p : ℝ × ℝ} (hp : p ∈ sectorDomain S) :
    dist (a (p.1 + p.2)) (sectorPoint hf a b p) = c * p.2 ∧
    dist (sectorPoint hf a b p) (b (p.1 + p.2)) = c * p.1 := by
  obtain ⟨h₁, h₂⟩ := sectorPoint_radial_fraction hf a b p hp.1 hp.2.1
  rw [hc _ hp.2.2] at h₁ h₂
  have he := sectorRatio_mul p hp.1 hp.2.1
  constructor <;> linarith only [h₁, h₂, congrArg (c * ·) he]

/-- The horizontal coordinate axis agrees, up to distance zero, with the first ray. -/
theorem sectorPoint_axis_left (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {r : ℝ} (hr : 0 ≤ r) (hS : r ∈ S) : dist (a r) (sectorPoint hf a b (r, 0)) = 0 := by
  have hp : (r, 0) ∈ sectorDomain S := ⟨hr, le_rfl, by simpa using hS⟩
  simpa using (sectorPoint_boundary_distances hf a b hc hp).1

/-- The vertical coordinate axis agrees, up to distance zero, with the second ray. -/
theorem sectorPoint_axis_right (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {r : ℝ} (hr : 0 ≤ r) (hS : r ∈ S) : dist (sectorPoint hf a b (0, r)) (b r) = 0 := by
  have hp : (0, r) ∈ sectorDomain S := ⟨le_rfl, hr, by simpa using hS⟩
  simpa using (sectorPoint_boundary_distances hf a b hc hp).2

/-- A constant-speed boundary ray carries affine combinations of parameters to fractions. -/
private theorem ray_fraction {S : Set ℝ} {a : ℝ → X} {A : ℝ}
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    {r s t : ℝ} (hr : r ∈ S) (hs : s ∈ S) (hm : (1 - t) * r + t * s ∈ S)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtFraction (a r) (a s) t (a ((1-t)*r+t*s)) := by
  constructor
  · rw [ha _ hr _ hm, ha _ hr _ hs, show r - ((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht]
    ring
  · rw [ha _ hm _ hs, ha _ hr _ hs, show (1-t)*r+t*s - s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
    ring

/-- Interpolating the coordinates of any two points in the sector interpolates their
images at the same fraction. This applies to both boundary and interior points. -/
theorem sectorPoint_atFraction (hf : HasFractions X) (hT : FractionTransport X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r - s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtFraction (sectorPoint hf a b p) (sectorPoint hf a b q) t
      (sectorPoint hf a b ((1-t) • p + t • q)) := by
  let v := (1-t) • p + t • q
  have v₁ : v.1 = (1-t)*p.1+t*q.1 := rfl
  have v₂ : v.2 = (1-t)*p.2+t*q.2 := rfl
  have vr : v.1+v.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [v₁, v₂]; ring
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hm := hS hp.2.2 hq.2.2 h₀ ht (show 1-t+t = 1 by ring)
  have hv : v ∈ sectorDomain S :=
    ⟨add_nonneg (mul_nonneg h₀ hp.1) (mul_nonneg ht hq.1),
     add_nonneg (mul_nonneg h₀ hp.2.1) (mul_nonneg ht hq.2.1), vr ▸ hm⟩
  have hva := ray_fraction ha hp.2.2 hq.2.2 hm ht ht'
  have hvb := ray_fraction hb hp.2.2 hq.2.2 hm ht ht'
  rw [← vr] at hva hvb
  obtain ⟨w, hw⟩ := hf (sectorPoint hf a b p) (sectorPoint hf a b q) t ht ht'
  have hu := hT ht ht' hva hw
  have hz := hT ht ht' hw hvb
  obtain ⟨hap, hbp⟩ := sectorPoint_boundary_distances hf a b hc hp
  obtain ⟨haq, hbq⟩ := sectorPoint_boundary_distances hf a b hc hq
  rw [hap, haq] at hu
  rw [hbp, hbq] at hz
  have htri := dist_triangle (a (v.1 + v.2)) w (b (v.1 + v.2))
  rw [hc _ hv.2.2] at htri
  have hwf : AtFraction (a (v.1+v.2)) (b (v.1+v.2)) (v.2/(v.1+v.2)) w := by
    have hu' : dist (a (v.1+v.2)) w ≤ c*v.2 := hu.trans_eq (by rw [v₂]; ring)
    have hz' : dist w (b (v.1+v.2)) ≤ c*v.1 := hz.trans_eq (by rw [v₁]; ring)
    have hmul := congrArg (c * ·) (sectorRatio_mul v hv.1 hv.2.1)
    constructor <;> rw [hc _ hv.2.2] <;> linarith only [hu', hz', htri, hmul]
  have hrat := sectorRatio_mem v hv.1 hv.2.1
  have hwH := hwf.dist_eq_zero_of_transport hT hrat.1 hrat.2
    (sectorPoint_radial_fraction hf a b v hv.1 hv.2.1)
  constructor
  · exact (PseudoMetricSpace.dist_eq_of_dist_zero _ hwH).symm.trans hw.1
  · rw [dist_comm]
    exact (PseudoMetricSpace.dist_eq_of_dist_zero _ hwH).symm.trans ((dist_comm _ _).trans hw.2)

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedPairing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The integral pairing for shifted crossing

Appendix B of *VP and VNP differ over every field* gives the coefficient of the
full fermionic contraction as a signed binomial determinant. In each sector of
fixed particle number, Cauchy–Binet expresses this determinant as a Gram matrix
of Pascal minors. A nonzero minor can only lower the energy of the intermediate
index. This proves that the pairing on the entire energy cutoff is unimodular.

Its integral inverse acts on the first operator index in both crossing terms.
The two factorization index sets can have different sizes, and each gives a
flattening rank bound after specialization to an arbitrary field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Transposition exchanges the two index sets of every minor. -/
theorem compound_transpose (m : ℕ) (A : Matrix I J R) :
    compound m A.transpose = (compound m A).transpose := by
  ext s t
  exact Matrix.det_transpose _

variable [Fintype I] [Fintype J] [Fintype K]

private theorem compound_eq_toMatrix (m : ℕ) (A : Matrix I J R) :
    compound m A = LinearMap.toMatrix ((Pi.basisFun R J).exteriorPower m)
      ((Pi.basisFun R I).exteriorPower m) (exteriorPower.map m A.mulVecLin) := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_apply]

/-- Cauchy–Binet over an arbitrary commutative ring. -/
theorem compound_mul (m : ℕ) (A : Matrix I J R) (B : Matrix J K R) :
    compound m (A * B) = compound m A * compound m B := by
  rw [compound_eq_toMatrix, compound_eq_toMatrix, compound_eq_toMatrix, Matrix.mulVecLin_mul,
    exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun R J).exteriorPower m)]

end

/-- If an integer Pascal minor is nonzero, each selected column index is at
most the corresponding selected row index. -/
theorem pascalMinor_support {m n : ℕ} (r c : Fin m → Fin n)
    (hr : StrictMono r) (hc : StrictMono c)
    (hdet : Matrix.det (Matrix.of fun i j => ((r i).val.choose (c j).val : ℤ)) ≠ 0) :
    ∀ k, c k ≤ r k := by
  classical
  intro k
  by_contra! hbad
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  simp only [Matrix.of_apply]
  suffices ∃ i, σ i ≤ k ∧ k ≤ i by
    obtain ⟨i, hrow, hcol⟩ := this
    have hlt : r (σ i) < c i :=
      (hr.monotone hrow).trans_lt (hbad.trans_le (hc.monotone hcol))
    have hzero : ((r (σ i)).val.choose (c i).val : ℤ) = 0 := by
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, smul_zero]
  by_contra! hall
  have maps : Set.MapsTo σ.symm (Finset.Iic k : Finset (Fin m)) (Finset.Iio k) := by
    intro j hj
    apply Finset.mem_Iio.mpr
    apply hall (σ.symm j)
    simpa using (Finset.mem_Iic.mp hj)
  have hcard := Finset.card_le_card_of_injOn σ.symm maps σ.symm.injective.injOn
  simp at hcard

/-- Every principal minor of the integer Pascal matrix has determinant one. -/
theorem pascalMinor_diagonal {m n : ℕ} (r : Fin m → Fin n) (hr : StrictMono r) :
    Matrix.det (Matrix.of fun i j => ((r i).val.choose (r j).val : ℤ)) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    have hij' : (r i).val < (r j).val := hr (show i < j from hij)
    simp [Nat.choose_eq_zero_of_lt hij']

open scoped BigOperators Matrix
open Set.powersetCard

/-- The Gram matrix of Pascal's triangle gives the contraction kernel. -/
theorem pascalGram (n : ℕ) (i j : Fin n) :
    (pascalMatrix n * (pascalMatrix n)ᵀ) i j = ((i.val + j.val).choose i.val : ℤ) := by
  change ∑ k : Fin n, (i.val.choose k.val : ℤ) * (j.val.choose k.val : ℤ) = _
  norm_cast
  rw [Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * j.val.choose k), add_comm i.val j.val,
    Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ k ∈ Finset.range (i.val + 1), i.val.choose k * j.val.choose k := by
      refine (Finset.sum_subset (Finset.range_mono i.isLt) ?_).symm
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hk), zero_mul]
    _ = _ := Finset.sum_congr rfl fun k hk => by
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]

/-- Doubling removes all half-integral mode energies in a fixed occupation sector. -/
theorem doubledSectorEnergy_eq {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = 2 * ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val + m := by
  simp [doubledSectorEnergy, Finset.sum_add_distrib, Finset.mul_sum]

private theorem sectorEnergy_le {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J ≤ doubledSectorEnergy I :=
  Finset.sum_le_sum fun k _ => by
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega

private theorem sectorEnergy_lt {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (hne : J ≠ I) (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J < doubledSectorEnergy I := by
  obtain ⟨k, hk⟩ : ∃ k, ofFinEmbEquiv.symm J k < ofFinEmbEquiv.symm I k := by
    by_contra! hall
    apply hne
    apply ofFinEmbEquiv.symm.injective
    ext k
    exact le_antisymm (h k) (hall k)
  apply Finset.sum_lt_sum
  · intro k _
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    change (ofFinEmbEquiv.symm J k).val < (ofFinEmbEquiv.symm I k).val at hk
    omega

private theorem pascalSupport {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : compound m (pascalMatrix n) I J ≠ 0) :
    ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k :=
  pascalMinor_support _ _ (ofFinEmbEquiv.symm I).strictMono (ofFinEmbEquiv.symm J).strictMono h

/-- No intermediate index outside the energy cutoff contributes to Cauchy–Binet. -/
theorem sectorPascal_gram (n m bound : ℕ) :
    (compound m (pascalMatrix n * (pascalMatrix n)ᵀ)).submatrix
        (fun I : EnergySector n m bound => I.val) Subtype.val =
      sectorPascal n m bound * (sectorPascal n m bound)ᵀ := by
  classical
  rw [compound_mul, compound_transpose]
  ext I J
  simp only [sectorPascal, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  let good := fun K : Set.powersetCard (Fin n) m => doubledSectorEnergy K ≤ bound
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  suffices ∑ K : {K // ¬good K},
      compound m (pascalMatrix n) I.val K.val * compound m (pascalMatrix n) J.val K.val = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro K _
  have hzero : compound m (pascalMatrix n) I.val K.val = 0 := by
    by_contra hn
    exact K.property ((sectorEnergy_le (pascalSupport hn)).trans I.property)
  rw [hzero, zero_mul]

/-- The restricted matrix of Pascal minors has determinant one, including ties in energy. -/
theorem sectorPascal_det (n m bound : ℕ) : (sectorPascal n m bound).det = 1 := by
  classical
  let grade : EnergySector n m bound → ℕᵒᵈ := fun I => doubledSectorEnergy I.val
  have htri : (sectorPascal n m bound).BlockTriangular grade := by
    intro I J hlt
    by_contra hn
    exact (not_lt_of_ge (sectorEnergy_le (pascalSupport hn))) hlt
  have hblocks (k : ℕᵒᵈ) : (sectorPascal n m bound).toSquareBlock grade k = 1 := by
    ext I J
    rw [Matrix.one_apply]
    split_ifs with hIJ
    · subst J
      exact pascalMinor_diagonal _ (ofFinEmbEquiv.symm I.val.val).strictMono
    · by_contra hn
      have hne : J.val.val ≠ I.val.val :=
        fun heq => hIJ (Subtype.ext (Subtype.ext heq.symm))
      have hlt := sectorEnergy_lt hne (pascalSupport hn)
      have heq : doubledSectorEnergy I.val.val = doubledSectorEnergy J.val.val :=
        I.property.trans J.property.symm
      omega
  simp [htri.det, hblocks]

/-- Equation (B.1)'s integral pairing in each fixed-cardinality sector is unimodular. -/
theorem sectorPairing_isUnit (n m bound : ℕ) : IsUnit (sectorPairing n m bound) := by
  classical
  have hgram : (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ)) =
      pascalMatrix n * (pascalMatrix n)ᵀ := by
    ext i j
    exact (pascalGram n i j).symm
  have hfactor : sectorPairing n m bound =
      Matrix.diagonal (fun I : EnergySector n m bound => crossingRowSign I.val) *
        (sectorPascal n m bound * (sectorPascal n m bound)ᵀ) := by
    rw [← sectorPascal_gram]
    ext I J
    rw [Matrix.diagonal_mul]
    simp only [sectorPairing, hgram, Matrix.submatrix_apply]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sectorPascal_det,
    Matrix.det_diagonal, one_mul, mul_one]
  exact IsUnit.prod_univ_iff.mpr fun I => isUnit_one.neg.pow _

/-- The simultaneous pairing on every nonempty state under the energy cutoff has
an integral inverse. -/
theorem crossingPairing_isUnit (n bound : ℕ) : IsUnit (crossingPairing n bound) :=
  (Pi.isUnit_iff.mpr fun m : Fin n => sectorPairing_isUnit n (m.val + 1) bound).map
    (Matrix.blockDiagonal'RingHom (fun m : Fin n => EnergySector n (m.val + 1) bound) ℤ)

private theorem mixFactors {I K : Type*} [Fintype I] [Fintype K]
    (w : I → ℤ) (f : K → I → ℤ) (g : K → ℤ) :
    ∑ k, (∑ i, w i * f k i) * g k = ∑ i, w i * ∑ k, f k i * g k := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Apply the inverse of the integral pairing on the first index in both crossing
families. This preserves the original two index sets of factors. -/
theorem normalizeCrossing {X Y K L : Type*}
    [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype K] [Fintype L]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (G : Matrix X X ℤ) (hG : IsUnit G)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = G i j * (if α = β then 1 else 0)) :
    ∃ (a' : K → X → Y → ℤ) (c' : L → X → Y → ℤ),
      ∀ i j α β, ∑ k, a' k i α * b k j β + ∑ l, c' l i β * d l j α
        = (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  obtain ⟨u, rfl⟩ := hG
  let H : Matrix X X ℤ := ↑u⁻¹
  refine ⟨fun k i α => ∑ t, H i t * a k t α, fun l i β => ∑ t, H i t * c l t β, ?_⟩
  intro i j α β
  rw [mixFactors (H i) (fun k t => a k t α) (fun k => b k j β),
      mixFactors (H i) (fun l t => c l t β) (fun l => d l j α)]
  simp_rw [← Finset.sum_add_distrib, ← mul_add, h, ← mul_assoc, ← Finset.sum_mul]
  have hHG : H * (u : Matrix X X ℤ) = 1 := Units.inv_mul u
  exact congrArg (fun v : ℤ => v * (if α = β then 1 else 0))
    (by simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG i) j)

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedFactorization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two energy cutoffs in the shifted crossing

Appendix B of *VP and VNP differ over every field* extracts `[z^(-s-1) w^s]`
from a product of two normally ordered fermionic fields times `(z-w)^L`.
On the exterior basis of occupation states in the first `N` modes, the two orders
of the product give different finite matrix factorizations over the integers.
All energy variables are doubled to keep track of the half-integral mode energies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {N : ℕ}

variable {S I J : Type*} [Fintype S] (energy : S → ℤ)

private theorem sum_restrict {B : ℤ} (f : S → ℤ)
    (hf : ∀ x, B < energy x → f x = 0) :
    ∑ x : S, f x = ∑ x : Cutoff energy B, f x.val := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : S => energy x ≤ B)
    (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  apply hf
  simpa using hx

/-- For `[z^(-s-1) w^s]`, the first product has the intermediate bound
`E+H+2*s` in doubled energy, and the reversed product has `E+H-2*s`.
The two product-coordinate types display both exact integer factorizations. -/
theorem shiftedBlockFactorization (h h' H E s : ℤ) (m L : ℕ)
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ)
    (hX : ∀ i, ModeHomogeneous energy h (X i))
    (hY : ∀ j, ModeHomogeneous energy h' (Y j)) :
    HasShiftedFactorizations energy H E s m L X Y := by
  classical
  refine ⟨fun v i out => multiplier L v.1.val * X i (firstExponent L s v.1) out.val v.2.val,
    fun v j input => Y j (secondExponent s v.1) v.2.val input.val,
    fun v i input => -(multiplier L v.1.val * (-1 : ℤ)^(m*m)) *
      X i (firstExponent L s v.1) v.2.val input.val,
    fun v j out => Y j (secondExponent s v.1) out.val v.2.val, ?_⟩
  intro i j out input
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hf {x : S} (hx : E+H+2*s < energy x) :
      Y j (secondExponent s a) x input.val = 0 := by
    by_contra hn
    have := hY j _ _ _ hn
    have := input.property
    simp only [secondExponent] at *
    omega
  have hr {x : S} (hx : E+H-2*s < energy x) :
      X i (firstExponent L s a) x input.val = 0 := by
    by_contra hn
    have := hX i _ _ _ hn
    have := input.property
    have := a.isLt
    simp only [firstExponent] at *
    omega
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sub,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [sum_restrict energy _ (fun x hx => by rw [hf hx]; ring),
    sum_restrict energy _ (fun x hx => by rw [hr hx]; ring),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StateCount
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# State counts for the shifted crossing

Appendix B of *VP and VNP differ over every field* bounds the sizes of two
integral factorizations using different energy cutoffs. Energies here are
doubled, so a signed integer shift changes the cutoff by twice that integer.

We use the fermionic partition asymptotic from Khoruzhii's development, count
the finite-mode states, and evaluate the two dimension sequences and both
factorization bounds for the same shift.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped Topology BigOperators
open Lemmata.FockCircuits (partitionSlice partitionDimension mem_partitionSlice fermionIntegral
  fermionIntegral_pos partitionDimension_zero partition_cumulative_log_tendsto cumulativeWeight)

theorem stateExponent_pos : 0 < stateExponent :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (half_pos fermionIntegral_pos)))
    (Real.log_pos (by norm_num))

theorem cutoffCount_pos (H : ℕ) : 0 < cutoffCount H := by
  have h := Finset.single_le_sum (s := Finset.range (H+1)) (f := partitionDimension)
    (fun _ _ => Nat.zero_le _) (a := 0) (Finset.mem_range.mpr (Nat.zero_lt_succ H))
  exact (Nat.zero_lt_one.trans_le (by simpa only [partitionDimension_zero, cutoffCount] using h))

/-- The partition-function asymptotic in the logarithmic base and energy units
of the two shifted flattening bounds. -/
theorem cutoffCount_limit :
    Tendsto (fun k : ℕ => Real.logb 2 (cutoffCount k) / Real.sqrt k)
      atTop (𝓝 stateExponent) := by
  have h := partition_cumulative_log_tendsto.div_const (Real.log 2)
  apply h.congr fun k => ?_
  simp only [cumulativeWeight, Real.logb, cutoffCount, Nat.cast_sum]
  ring

private theorem card_partitionCutoff (k : ℕ) :
    (partitionCutoff k).card = cutoffCount k := by
  apply Finset.card_biUnion
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro s hsa hsb
  exact hab ((mem_partitionSlice.mp hsa).symm.trans (mem_partitionSlice.mp hsb))

/-- The dimension bound for finite occupation states of doubled energy at most `k`. -/
theorem occupationCount_le (N k : ℕ) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ≤
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (forgetModeBound N k).injective

/-- Once modes below `k` are included, the entire partition cutoff occurs. -/
theorem occupationCount_eq (N k : ℕ) (hk : k ≤ N) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} =
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  apply Fintype.card_of_bijective (f := forgetModeBound N k)
  refine ⟨(forgetModeBound N k).injective, ?_⟩
  intro s
  have hs := mem_partitionCutoff.mp s.property
  have hb (i : ℕ) (hi : i ∈ s.val) : i < N := by
    have hi' := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun j _ => Nat.zero_le _) hi
    change 2*i+1 ≤ Lemmata.FockCircuits.doubledEnergy s.val at hi'
    omega
  refine ⟨⟨s.val.attachFin hb, ?_⟩, ?_⟩
  · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
    exact_mod_cast hs
  · exact Subtype.ext (Finset.map_valEmbedding_attachFin hb)

/-- A negative doubled-energy cutoff contains no states, including the vacuum. -/
theorem occupationCount_of_neg (N : ℕ) {B : ℤ} (hB : B < 0) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ B} = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun s => ?_⟩
  have h := s.property
  rw [← doubledEnergy_map_val] at h
  omega

theorem tendsto_roundedQuadratic (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (roundedQuadratic a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hlower : Tendsto (fun n : ℕ ↦ a - 1 / (n : ℝ) ^ 2) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    change a - 1 / (n : ℝ) ^ 2 ≤ (⌊(n : ℝ) ^ 2 * a⌋ : ℝ) / (n : ℝ) ^ 2
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [Int.lt_floor_add_one ((n : ℝ) ^ 2 * a)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    exact (div_le_iff₀ hn').2 (mul_comm a ((n : ℝ) ^ 2) ▸ Int.floor_le _)

private theorem tendsto_quadraticScale_toNat {g : ℕ → ℤ} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto (fun n : ℕ ↦ (g n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ ((g n).toNat : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  apply hg.congr'
  filter_upwards [hg.eventually_const_lt ha] with n hn
  have hnonneg : (0 : ℝ) ≤ g n := by
    by_contra! hneg
    exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
  have hcast := Int.toNat_of_nonneg (show 0 ≤ g n by exact_mod_cast hnonneg)
  have heq : ((g n).toNat : ℝ) = g n := by exact_mod_cast hcast
  exact congrArg (fun x : ℝ ↦ x / (n : ℝ) ^ 2) heq.symm

theorem tendsto_quadraticEnergy {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (quadraticEnergy a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) :=
  tendsto_quadraticScale_toNat ha (tendsto_roundedQuadratic a)

theorem tendsto_shiftedEnergy {v w δ : ℝ} (hv : 0 < v) (hw : 0 < w) (positive : Bool)
    (h : 0 < (if positive then v + w + 2 * δ else v + w - 2 * δ)) :
    Tendsto (fun n : ℕ ↦ (shiftedEnergy v w δ positive n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (if positive then v + w + 2 * δ else v + w - 2 * δ)) := by
  have hbase := (tendsto_quadraticEnergy hv).add (tendsto_quadraticEnergy hw)
  have hdisp := (tendsto_roundedQuadratic δ).const_mul 2
  unfold shiftedEnergy
  apply tendsto_quadraticScale_toNat h
  cases positive
  · simpa only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_mul, Int.cast_ofNat, sub_div, add_div, mul_div_assoc] using hbase.sub hdisp
  · simpa only [↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      add_div, mul_div_assoc] using hbase.add hdisp

/-- The logarithmic state-count asymptotic along an integral cutoff growing as
`v * n²`. The growth constant is expressed in base two. -/
theorem count_quadratic_limit (D H : ℕ → ℕ) {c v : ℝ} (hv : 0 < v)
    (hD : Tendsto (fun k : ℕ => Real.logb 2 (D k) / Real.sqrt k) atTop (𝓝 c))
    (hH : Tendsto (fun n : ℕ => (H n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => Real.logb 2 (D (H n)) / n) atTop (𝓝 (c * Real.sqrt v)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn2 : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn
  have hHreal := hH.pos_mul_atTop hv hn2
  have hHtop : Tendsto H atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hHreal.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [hn']
  have hs : Tendsto (fun n : ℕ => Real.sqrt (H n) / n) atTop (𝓝 (Real.sqrt v)) := by
    refine hH.sqrt.congr fun n => ?_
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ((hD.comp hHtop).mul hs).congr' ?_
  filter_upwards [hHtop.eventually_gt_atTop 0] with n hn
  have hp : Real.sqrt (H n) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  change Real.logb 2 (D (H n)) / Real.sqrt (H n) * (Real.sqrt (H n) / n) =
    Real.logb 2 (D (H n)) / n
  field_simp [hp]

/-- A fixed power of the quadratic energy cutoff has subexponential size. -/
theorem logb_polynomial_overhead (h : ℕ → ℕ) (v : ℝ) (d : ℕ)
    (hh : Tendsto (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (((h n + 1)^d : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have upper : Tendsto (fun n : ℕ ↦ ((d : ℝ) * 3) * (Real.logb 2 n / n)) atTop (𝓝 0) := by
    simpa using hlog.const_mul ((d : ℝ) * 3)
  apply squeeze_zero' _ _ upper
  · filter_upwards with n
    apply div_nonneg _ (Nat.cast_nonneg n)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  · filter_upwards [hh.eventually (gt_mem_nhds (show v < v + 1 by linarith)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (v+2),
      eventually_ge_atTop (1 : ℕ)] with n hn hv hn1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnpos : 0 < (n : ℝ) := by linarith
    have hh' : (h n : ℝ) < (v + 1) * (n : ℝ)^2 :=
      (div_lt_iff₀ (sq_pos_of_pos hnpos)).mp hn
    have bound : (h n : ℝ) + 1 ≤ (n : ℝ)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (n : ℝ)),
        sq_nonneg ((n : ℝ)-1)]
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_pow]
    calc
      _ ≤ (d : ℝ) * Real.logb 2 ((n : ℝ)^3) / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) bound) (by positivity))
          (by positivity)
      _ = _ := by rw [Real.logb_pow]; push_cast <;> ring

/-- Removing the empty state preserves any positive exponential growth rate. -/
theorem logb_pred_rate (D : ℕ → ℕ) (t : ℝ) (ht : 0 < t)
    (hD : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((D n - 1 : ℕ) : ℝ) / n) atTop (𝓝 t) := by
  have hlarge : ∀ᶠ n in atTop, 2 ≤ D n := by
    filter_upwards [hD.eventually (lt_mem_nhds ht)] with n hn
    by_contra! h
    have heq : D n = 0 ∨ D n = 1 := by omega
    rcases heq with h0 | h1 <;> simp_all
  have hlower : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n - 1 / n) atTop (𝓝 t) := by
    simpa using hD.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hD
  · filter_upwards [hlarge] with n hn
    have h1 : 0 < ((D n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D n - 1 by omega)
    have h2 : (D n : ℝ) ≤ ((D n - 1 : ℕ) : ℝ) * 2 := by
      exact_mod_cast (show D n ≤ (D n - 1) * 2 by omega)
    have H := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast (show 0 < D n by omega)) h2
    rw [Real.logb_mul h1.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at H
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [hlarge] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (show 0 < D n - 1 by omega)) (by exact_mod_cast Nat.sub_le (D n) 1)

theorem crossingEnergy_count_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy t n)) / n)
      atTop (𝓝 t) := by
  have hp := div_pos ht stateExponent_pos
  have h := count_quadratic_limit cutoffCount (crossingEnergy t) (sq_pos_of_pos hp)
    cutoffCount_limit (tendsto_quadraticEnergy (sq_pos_of_pos hp))
  rwa [Real.sqrt_sq hp.le, mul_div_cancel₀ _ stateExponent_pos.ne'] at h

/-- The exponential rates in Theorem 3.1, using one integral displacement for both
bounds. The first dimension omits the empty state and the second includes it. -/
theorem shiftedCrossing_rates (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    Tendsto (fun n : ℕ => Real.logb 2 ((cutoffCount (crossingEnergy t n) - 1 : ℕ) : ℝ) / n)
      atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy u n)) / n)
      atTop (𝓝 u) ∧
    ∀ positive : Bool,
      Tendsto (fun n : ℕ => Real.logb 2 (crossingFactorBound t u δ positive n) / n) atTop
        (𝓝 (Real.sqrt (if positive then t^2+u^2+δ else t^2+u^2-δ))) := by
  refine ⟨logb_pred_rate _ t ht (crossingEnergy_count_limit t ht),
    crossingEnergy_count_limit u hu, ?_⟩
  intro positive
  let v := (t / stateExponent)^2
  let w := (u / stateExponent)^2
  let d := δ / (2 * stateExponent^2)
  let T := if positive then t^2+u^2+δ else t^2+u^2-δ
  have hc := stateExponent_pos
  have hv : 0 < v := sq_pos_of_pos (div_pos ht hc)
  have hw : 0 < w := sq_pos_of_pos (div_pos hu hc)
  have hT : 0 < T := by cases positive <;> dsimp [T] <;> linarith
  have hscale : (if positive then v + w + 2*d else v + w - 2*d) = T / stateExponent^2 := by
    cases positive <;> dsimp [v, w, d, T] <;> field_simp
  have hpos : 0 < (if positive then v + w + 2*d else v + w - 2*d) :=
    hscale ▸ div_pos hT (sq_pos_of_pos hc)
  have hcount := count_quadratic_limit cutoffCount (shiftedEnergy v w d positive)
    hpos cutoffCount_limit (tendsto_shiftedEnergy hv hw positive hpos)
  rw [hscale, Real.sqrt_div hT.le, Real.sqrt_sq hc.le, mul_div_cancel₀ _ hc.ne'] at hcount
  have hpoly := logb_polynomial_overhead (crossingEnergy t) v 4 (tendsto_quadraticEnergy hv)
  have htotal := hpoly.add hcount
  rw [zero_add] at htotal
  apply htotal.congr fun n => ?_
  change Real.logb 2 (((crossingEnergy t n + 1)^4 : ℕ) : ℝ) / n +
    Real.logb 2 (cutoffCount (shiftedEnergy v w d positive n)) / n =
    Real.logb 2 ((((crossingEnergy t n + 1)^4 : ℕ) *
      cutoffCount (shiftedEnergy v w d positive n) : ℕ) : ℝ) / n
  have hn : 0 < (cutoffCount (shiftedEnergy v w d positive n) : ℝ) := by
    exact_mod_cast cutoffCount_pos _
  rw [Nat.cast_mul, Real.logb_mul (by positivity) hn.ne', add_div]

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CrossingCard
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimensions of the two wires in the shifted crossing

The operator indices in Appendix B range over nonvacuum occupation states.
The sigma type used for the integral pairing separates these states by their
positive particle number. Counting that type removes exactly the vacuum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

/-- The positive particle-number sectors together index exactly the cutoff count
minus the unique empty occupation state. This includes the zero-energy cutoff. -/
theorem crossingState_card (H : ℕ) :
    Fintype.card (Σ m : Fin H, EnergySector H (m.val + 1) H) = cutoffCount H - 1 := by
  classical
  have h := Fintype.card_congr ((Equiv.optionCongr
    ((boundedStateEquivSectors H).symm.trans (nonvacuumEquiv H).symm)).trans
    (Equiv.optionSubtypeNe (emptyOccupation H)))
  rw [Fintype.card_option, occupationCount_eq H H le_rfl] at h
  omega

open Lemmata.FockCircuits.FiniteIdentity (Index)

private theorem modeCutoff_card (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (indexEnergy (N := N)) B) =
      Fintype.card (Cutoff (doubledEnergy (N := N)) B) := by
  symm
  let toIndex (s : Cutoff (doubledEnergy (N := N)) B) : Cutoff (indexEnergy (N := N)) B :=
    ⟨⟨s.1.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr j.isLt)⟩, (doubledEnergy_map_val s.1).le.trans s.2⟩
  apply Fintype.card_of_bijective (f := toIndex)
  constructor
  · intro s t h
    exact Subtype.ext <| Finset.map_injective Fin.valEmbedding <| congrArg (fun p => p.val.val) h
  · intro p
    have h (i : ℕ) (hi : i ∈ p.val.val) : i < N :=
      Finset.mem_range.mp (Finset.mem_powerset.mp p.val.property hi)
    refine ⟨⟨p.val.val.attachFin h, ?_⟩, Subtype.ext <| Subtype.ext ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact p.property
    · exact Finset.map_valEmbedding_attachFin h

/-- Upper bound for the number of finite-mode matrix indices below an integer cutoff. -/
theorem modeCutoff_card_le (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) B) ≤
      cutoffCount B.toNat := by
  rw [modeCutoff_card]
  by_cases h : 0 ≤ B
  · simpa only [Int.toNat_of_nonneg h] using occupationCount_le N B.toNat
  · rw [occupationCount_of_neg N (lt_of_not_ge h)]
    exact Nat.zero_le _

/-- A finite-mode matrix with at least `E` modes realizes every state at energy at most `E`. -/
theorem modeCutoff_card_eq (N E : ℕ) (h : E ≤ N) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) E) =
      cutoffCount E :=
  (modeCutoff_card N E).trans (occupationCount_eq N E h)

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedReadout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coefficient extraction for opposite-order products of energy-graded matrices.
The grades can be doubled fermionic energies, which are integers for all states. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators
open LaurentPolynomial

variable {R ι : Type*} [CommRing R]

private lemma monomial_coeff_product (c a b : R) (u v t : ℤ) :
    (C c * T u * ((C a * T v) * C b)).coeff t =
      if u + v = t then c * (a * b) else 0 := by
  have h : C c * T u * ((C a * T v) * C b) = C (c * (a * b)) * T (u + v) := by
    rw [map_mul, map_mul, T_add]
    ring
  rw [h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma binomial_laurent (d : ℕ) :
    (T (R := R) 2 - 1) ^ d =
      ∑ a : Fin (d + 1), C ((-1 : R) ^ (a : ℕ) * d.choose a) *
        T ((d - (a : ℕ) : ℕ) * (2 : ℤ)) := by
  classical
  rw [show T (R := R) 2 - 1 = -1 + T 2 by ring, add_pow]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, T_pow]
  ring

variable [Fintype ι]

/-- Read an arbitrary coefficient of the forward product, including its binomial multiplier. -/
theorem forward_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (energy i - energy j - q)) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem forward_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (-q)) i j) := by
  simpa only [hij, sub_self, zero_sub] using forward_coeff_any_energy energy h t A B d i j

/-- Read the same Laurent coefficient with the two operators in reverse order. -/
theorem reverse_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (energy i - energy j - q) * energyMode energy A q) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (C (B i k)) (C (A k j) * T _), monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem reverse_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (-q) * energyMode energy A q) i j) := by
  simpa only [hij, sub_self, zero_sub] using reverse_coeff_any_energy energy h t A B d i j


/-- The product of two modes vanishes outside its total energy shift. -/
theorem modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (r s : ℤ) (i j : ι) (hij : energy i - energy j ≠ r+s) :
    (energyMode energy A r * energyMode energy B s) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Opposite energy changes give zero on matrix entries of different energies. -/
theorem opposite_modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (q : ℤ) (i j : ι) (hij : energy i ≠ energy j) :
    (energyMode energy A q * energyMode energy B (-q)) i j = 0 :=
  modes_off_energy energy A B q (-q) i j (by omega)

/-- With doubled energies and the paper's coefficient index `s`, the first order
raises the intermediate energy by `2 * s+hB-2*a` and the second order lowers it
by the same amount. Here `ε` is the sign in the supercommutator. -/
theorem shifted_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB s : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (-2 * s - 2) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (-2 * s - 2) =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := 2 * s + hB - 2 * (a : ℕ)
         (energyMode energy A (-q) * energyMode energy B q) i j -
           ε * (energyMode energy B q * energyMode energy A (-q)) i j) := by
  rw [forward_coeff energy hA _ A B d i j hij, reverse_coeff energy hA _ A B d i j hij,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hq : -2 * s - 2 + hA - (d - (a : ℕ) : ℕ) * (2 : ℤ) =
      -(2 * s + hB - 2 * (a : ℕ)) := by omega
  simp only [hq, neg_neg]
  ring

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedResidue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shifted fermionic residues

Appendix B, equation (B.1), of *VP and VNP differ over every field* extracts a
different coefficient for every shift. Khoruzhii's `weighted_matrix_residue`
computes the constant coefficient. Here the extra factor `T² - 1` clears every
matched pole. On a finite window of Laurent exponents the two resulting
Wick expansions agree, so the even coefficients of the original commutator
all equal its constant coefficient. Widening the mode cutoff permits any
integer shift. We use Khoruzhii's integer-valued doubled energies throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open LaurentPolynomial

/-- Multiplication by the Laurent binomial gives the difference of consecutive
coefficients of the same parity. -/
theorem coeff_T_two_sub_one_mul {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (j : ℤ) :
    ((T 2 - 1) * f).coeff j = f.coeff (j - 2) - f.coeff j := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- If the Laurent binomial clears the coefficients in a symmetric window, all
even coefficients of the original polynomial in that window equal its constant term. -/
theorem even_coeff_eq_zero_coeff {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (B : ℤ)
    (h : ∀ j : ℤ, |j| ≤ B → ((T 2 - 1) * f).coeff j = 0)
    (k : ℤ) (hk : |2 * k| ≤ B) :
    f.coeff (2 * k) = f.coeff 0 := by
  have step (j : ℤ) (hj : -B ≤ j ∧ j ≤ B) : f.coeff (j - 2) = f.coeff j := by
    exact sub_eq_zero.mp ((coeff_T_two_sub_one_mul f j).symm.trans (h j (abs_le.mpr hj)))
  rw [abs_le] at hk
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← step _ hk]
    have he : 2 * ((n : ℤ) + 1) - 2 = 2 * (n : ℤ) := by omega
    rw [he]
    exact ih (by omega)
  | pred n ih =>
    have hs := step (2 * -(n : ℤ)) (by omega)
    have he : 2 * (-(n : ℤ) - 1) = 2 * -(n : ℤ) - 2 := by omega
    rw [he, hs]
    exact ih (by omega)

end Crossing

set_option autoImplicit false

open scoped BigOperators
namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable (R : Type*) [CommRing R]

private theorem coeff_mul_shift (p : LaurentPolynomial R) (k : ℤ) :
    (p * LaurentPolynomial.T (-k)).coeff 0 = p.coeff k := by
  change (p * AddMonoidAlgebra.single (-k) (1 : R)).coeff 0 = p.coeff k
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, zero_add, mul_one]

private theorem coeff_weighted_scalar (c : R) (s p v : LaurentPolynomial R) (k : ℤ) :
    (s * (LaurentPolynomial.C c * p) * v).coeff k = c * (s * p * v).coeff k := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem shifted_replacements (L e K W w d : ℕ) (k : ℤ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + K + W ≤ 2 * L) (hk : -(K : ℤ) ≤ k ∧ k ≤ K)
    (v : LaurentPolynomial R)
    (hu : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hl : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff k) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff k) := by
  have htu : UpperBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using upperBound_monomial R 1 (-k) (-k) le_rfl
  have htl : LowerBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using lowerBound_monomial R 1 (-k) (-k) le_rfl
  have hu' := upperBound_mono R (upperBound_mul R hu htu)
    (show (e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k ≤
      (↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) by omega)
  have hl' := lowerBound_mono R (lowerBound_mul R hl htl)
    (show -(↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) ≤
      -(e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k by omega)
  obtain ⟨hf, hr⟩ := cutoff_partial_replacements R L (e + K) W w d P hpole
    hdegree hleft hright hw hcut (v * LaurentPolynomial.T (-k)) hu' hl'
  rw [← mul_assoc _ v _, coeff_mul_shift, ← mul_assoc _ v _, coeff_mul_shift] at hf hr
  exact ⟨hf, hr⟩

private theorem forward_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I = _root_.Lemmata.FockCircuits.doubledEnergy J)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (forward_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (forward_partial_pole ht hempty d hdegree)
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, forward_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, forward_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (_root_.Lemmata.FockCircuits.doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).1

private theorem reverse_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I = _root_.Lemmata.FockCircuits.doubledEnergy J)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (reverse_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (reverse_partial_pole ht hempty d hdegree)
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, reverse_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, reverse_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (_root_.Lemmata.FockCircuits.doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).2

/-- Extracting a Laurent coefficient commutes with the sum over Wick matchings. -/
private theorem wickCoeff_list_sum (P : List (LaurentPolynomial R)) (k : ℤ) :
    P.sum.coeff k = (P.map fun p => p.coeff k).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, List.map_cons]

private theorem productPolynomial_coeff_of_terms (L d : ℕ) (A B : List SourceIndex)
    (I J : Finset ℕ) (k : ℤ)
    (h : ∀ t ∈ Matching.terms A B,
      (actualTerm R L d t I J).coeff k = (commonTerm R L d t I J).coeff k) :
    (productPolynomial R L d A B I J).coeff k =
      (((Matching.terms A B).map fun t => commonTerm R L d t I J).sum).coeff k := by
  rw [productPolynomial_eq_sum, wickCoeff_list_sum, wickCoeff_list_sum]
  simp only [List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left h)

/-- When the multiplier cancels every pole at a specified coefficient, the signed
commutator vanishes at that coefficient. The two products use opposite normal orders. -/
theorem weighted_matrix_locality_of_terms (L d : ℕ) (A B I J : Index L) (k : ℤ)
    (hforward : ∀ t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k)
    (hreverse : ∀ t ∈ Matching.terms (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff k -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff k = 0 := by
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  have h : (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
      I.val J.val).coeff k = u • (productPolynomial R L d (B.val.sort.map Sum.inr)
      (A.val.sort.map Sum.inl) I.val J.val).coeff k := by
    rw [productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hforward,
      productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hreverse]
    simpa only [u, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff k)
        (common_sum_exchange R L d A.val.sort B.val.sort I.val J.val)
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) :=
    by simp
  rw [hC] at h
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add] at h
  let e : R := (dualSign J.val : R)
  have hs : e * e = 1 := by
    simpa only [e, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff k
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff k
  change e * a = u • (e * b) at h
  change a - u • b = 0
  apply sub_eq_zero.mpr
  calc
    a = e * (e * a) := by rw [← mul_assoc, hs, one_mul]
    _ = e * (u • (e * b)) := by rw [h]
    _ = u • b := by
      simp only [Units.smul_def, zsmul_eq_mul]
      calc
        _ = (u : ℤ) * ((e * e) * b) := by ring
        _ = _ := by rw [hs, one_mul]

/-- The residue of the two ordered fermion fields at every even Laurent exponent in
the cutoff window. Exponent `2 * j` corresponds to the bivariate coefficient with
paper shift `s = -j-1`. -/
theorem shifted_weighted_matrix_residue (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy I.val + K + sourceEnergy B.val.sort + 2 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let x := (scaledMatrix R L A * constantMatrix R L B) I J
  let y := (constantMatrix R L B * scaledMatrix R L A) I J
  let u : ℤˣ := (-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)
  let t := LaurentPolynomial.T (R := R) 2 - 1
  let f (a : ℕ) := t ^ a * x - LaurentPolynomial.C ((u : ℤ) : R) * (t ^ a * y)
  have hcoeff (a : ℕ) (k : ℤ) :
      (f a).coeff k = (t ^ a * x).coeff k - u • (t ^ a * y).coeff k := by
    simp only [f, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, Units.smul_def, zsmul_eq_mul]
  have hmul : t * f d = f (d + 1) := by
    dsimp only [f]
    rw [pow_succ]
    ring
  have hlocal (k : ℤ) (hk : |k| ≤ K) : (t * f d).coeff k = 0 := by
    rw [hmul, hcoeff]
    apply weighted_matrix_locality_of_terms R L (d + 1) A B I J k
    · intro m hm
      exact forward_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
    · intro m hm
      exact reverse_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
  have he := VPVNP.Crossing.even_coeff_eq_zero_coeff (f d) (K : ℤ) hlocal j hj
  rw [hcoeff, hcoeff] at he
  exact he.trans (weighted_matrix_residue R L A B I J d hdegree hw hIJ (by omega))

end Crossing

open Lemmata.FockCircuits
open Lemmata.FockCircuits.FiniteIdentity
namespace Crossing

private lemma map_terms {α β : Type*} (f : α → β) (A B : List α) :
    (Matching.terms A B).map (mapTerm f) = Matching.terms (A.map f) (B.map f) := by
  induction A generalizing B with
  | nil => simp [Matching.terms, mapTerm]
  | cons a A ih =>
    simp only [List.map_cons, Matching.terms, List.map_append, List.map_map,
      List.map_flatten, List.map_ofFn]
    congr 1
    · rw [← ih]
      simp only [List.map_map]
      rfl
    · apply congrArg List.flatten
      rw [List.ofFn_congr (List.length_map (f := f) (as := B)).symm]
      apply congrArg List.ofFn
      funext j
      simp only [Function.comp_def, Fin.val_cast, List.map_map, List.eraseIdx_map,
        ← ih, Fin.getElem_fin, List.getElem_map, List.length_map]
      rfl

private theorem reverseFullSum_eq_swapped (R : Type*) [CommRing R] (A B : List ℕ) :
    reverseFullSum R A B =
      fullMatchingSum R
        (Matching.crossGamma R fun m n => (Fock.contractionCoefficient m n : R))
        (Matching.terms (B.map Sum.inl) (A.map Sum.inr)) := by
  let flip : SourceIndex → SourceIndex := Sum.elim Sum.inr Sum.inl
  have h := map_terms flip (B.map Sum.inr) (A.map Sum.inl)
  have hB : (B.map Sum.inr).map flip = B.map Sum.inl := by simp [flip, List.map_map]
  have hA : (A.map Sum.inl).map flip = A.map Sum.inr := by simp [flip, List.map_map]
  rw [hB, hA] at h
  rw [reverseFullSum, ← h, fullMatchingSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, mapTerm, List.map_eq_nil_iff]
  split_ifs
  · unfold Matching.coefficient
    congr 1
    unfold orientedPairs
    simp only [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    obtain ⟨hl, hr⟩ := Matching.pair_mem_sources ht hp
    obtain ⟨n, _, hn⟩ := List.mem_map.mp hl
    obtain ⟨m, _, hm⟩ := List.mem_map.mp hr
    have he : p = (Sum.inr n, Sum.inl m) := Prod.ext hn.symm hm.symm
    rw [he]
    rfl
  · rfl

/-- Transposing the two operator-source labels gives the sign from reflecting
the variable difference and exchanging the two fermionic blocks. -/
theorem matrix_vacuum_exchange (R : Type*) [CommRing R] (L : ℕ) (A B : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((-1 : R) ^ (d + 1) * matrix R L (Pi.single B 1) ⟨∅, by simp⟩ A) := by
  rw [matrix_single_vacuum_eq_fullMatchingSum, matrix_single_vacuum_eq_fullMatchingSum,
    fullMatchingSum_exchange R _ _ d hd, reverse_fullMatchingSum R _ _ d hd,
    reverseFullSum_eq_swapped]

end Crossing

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

section
open LaurentPolynomial

/-- Inverting the Laurent variable reflects the pole-clearing multiplier. -/
private theorem invert_multiplier (d : ℕ) :
    invert ((T (R := R) 2 - 1) ^ d) = (-1) ^ d * T (-(2 * (d : ℤ))) * (T 2 - 1) ^ d := by
  have ht : T (R := R) (-2) * T 2 = 1 := by rw [← T_add]; norm_num
  have h : T (R := R) (-2) - 1 = -1 * T (-2) * (T 2 - 1) := by
    rw [neg_one_mul, neg_mul, mul_sub, mul_one, ht]
    ring
  simp only [map_pow, map_sub, invert_T, map_one]
  rw [h, mul_pow, mul_pow, T_pow]
  congr 2
  ring_nf

private theorem shift_coeff (f : LaurentPolynomial R) (n j : ℤ) :
    (T n * f).coeff j = f.coeff (j - n) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply]
  simp [sub_eq_add_neg, add_comm]

/-- For equal external energy, the Laurent powers of the two fields in a matrix-product
entry add to minus the sum of the two source energies. Swapping the source whose Laurent
variable is recorded reflects the index about `-1`. -/
private theorem reflected_term (w W x y : ℤ) (d : ℕ) (s : ℤ) (v : R)
    (hd : 2 * (d : ℤ) + 2 = w + W) (hxy : x + y = -(w + W)) :
    ((T (R := R) 2 - 1) ^ d * (C v * T x)).coeff (2*s) =
      (-1) ^ d * ((T (R := R) 2 - 1) ^ d * (C v * T y)).coeff (-2*s-2) := by
  have h := invert_multiplier (R := R) d
  have ht : T (R := R) (-(2*(d:ℤ))) * T (-y) = T 2 * T x := by
    rw [← T_add, ← T_add]
    congr 1
    omega
  have he : invert ((T (R := R) 2 - 1) ^ d * (C v * T y)) =
      C ((-1 : R) ^ d) * (T 2 * ((T 2 - 1) ^ d * (C v * T x))) := by
    simp only [map_mul, h, invert_C, invert_T]
    rw [map_pow, map_neg, map_one]
    calc
      _ = (-1) ^ d * ((T (R := R) 2 - 1) ^ d * C v) *
          (T (-(2*(d:ℤ))) * T (-y)) := by ring
      _ = _ := by rw [ht]; ring
  have hec := congrArg (fun f : LaurentPolynomial R => f.coeff (2*s+2)) he
  simp only [invert_apply, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add, shift_coeff] at hec
  rw [show -(2 * s + 2) = -2*s - 2 by ring, add_sub_cancel_right] at hec
  simp only [LaurentPolynomial.single_eq_C] at hec
  have hs : (-1 : R) ^ d * (-1) ^ d = 1 := by rw [← mul_pow]; simp
  rw [hec, ← mul_assoc ((-1 : R) ^ d), hs, one_mul]


end
private theorem reflect_mode_mul_constant (c c' : R) (e : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) e) * LaurentPolynomial.C c' =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul]
  ring

private theorem reflect_constant_mul_mode (c c' : R) (e : ℤ) :
    LaurentPolynomial.C c * (LaurentPolynomial.C c' * LaurentPolynomial.T (R := R) e) =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul, mul_assoc]



/-- Switching the field that carries the Laurent variable reflects the selected
coefficient and interchanges the two ordered products. -/
private theorem forward_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = _root_.Lemmata.FockCircuits.doubledEnergy A.val + _root_.Lemmata.FockCircuits.doubledEnergy B.val)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (_root_.Lemmata.FockCircuits.doubledEnergy A.val) (_root_.Lemmata.FockCircuits.doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

private theorem reverse_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = _root_.Lemmata.FockCircuits.doubledEnergy A.val + _root_.Lemmata.FockCircuits.doubledEnergy B.val)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (_root_.Lemmata.FockCircuits.doubledEnergy A.val) (_root_.Lemmata.FockCircuits.doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

/-- The Laurent coefficient of the signed commutator at `2j` in orientation `(A,B)`
is the coefficient at `2(-j - 1)` in the opposite orientation, up to the explicit sign. -/
theorem commutator_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      -(((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) • ((-1 : R) ^ d)) *
      (((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (2 * (-j - 1)) -
        ((-1 : ℤˣ) ^ (B.val.sort.length * A.val.sort.length)) •
          ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (2 * (-j - 1))) := by
  rw [sourceEnergy_sort, sourceEnergy_sort] at hd
  rw [forward_matrix_reflect R L d A B I J j hd hIJ, reverse_matrix_reflect R L d A B I J j hd hIJ,
    show 2 * (-j - 1) = -2 * j - 2 by ring, Nat.mul_comm (B.val.sort (· ≤ ·)).length (A.val.sort (· ≤ ·)).length]
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) = a
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) = b
  generalize (A.val.sort (· ≤ ·)).length * (B.val.sort (· ≤ ·)).length = n
  have hs : (-1 : R)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : R) ^ d * b * (Eq.symm hs)


/-- The shifted coefficient identity in both orientations of the input blocks. A single
cutoff suffices for exponent `2 * j` and its reflected exponent `2 * (-j - 1)`. -/
theorem shifted_weighted_matrix_residue_all (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy I.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  by_cases h : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort
  · exact shifted_weighted_matrix_residue R L K A B I J d hd h hIJ (by omega) j hj
  rw [commutator_reflect R L d A B I J j hd hIJ]
  have hba : 2 * d + 2 = sourceEnergy B.val.sort + sourceEnergy A.val.sort := by omega
  have hj' : |2 * (-j - 1)| ≤ (K+2 : ℕ) := by
    have := abs_le.mp hj
    exact abs_le.mpr (by omega)
  rw [shifted_weighted_matrix_residue R L (K + 2) B A I J d hba (by omega) hIJ (by omega) (-j - 1) hj',
    VPVNP.Crossing.matrix_vacuum_exchange R L A B d hd]
  simp only [Units.smul_def, zsmul_eq_mul, pow_succ (-1 : R) d]
  ring

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedModeIdentity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix identity for shifted fermionic crossing

Each summand in the coefficient extracted in Appendix B is the product of
two finite matrices supported on opposite energy shifts. We recover these
matrices from the shifted residue, with one summand for each term of
`(z - w)^d`. The result is valid also between states of unequal energy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators
open LaurentPolynomial

variable (R : Type*) [CommRing R]

/-- Opposite-order fermionic modes recover the vacuum pairing times the
identity matrix, at any shift inside the enlarged cutoff. -/
theorem shifted_operator_identity (L K : ℕ) (A B I J : Index L) (d : ℕ) (s : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy J.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (hs : |-2 * s - 2| ≤ K) :
    (∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
      (let q := 2 * s + (_root_.Lemmata.FockCircuits.doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
       (diagonal R L (-q) (Pi.single A 1) * diagonal R L q (Pi.single B 1)) I J -
         (-1 : R) ^ (A.val.sort.length * B.val.sort.length) *
           (diagonal R L q (Pi.single B 1) * diagonal R L (-q) (Pi.single A 1)) I J)) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let energy : Index L → ℤ := fun i => _root_.Lemmata.FockCircuits.doubledEnergy i.val
  let aMat := matrix R L (Pi.single A 1)
  let bMat := matrix R L (Pi.single B 1)
  have hA : energyField energy (_root_.Lemmata.FockCircuits.doubledEnergy A.val) aMat = scaledMatrix R L A := by
    apply Matrix.ext
    intro i j
    exact (scaledMatrix_eq_monomial R L A i j).symm
  have hB : bMat.map C = constantMatrix R L B := rfl
  by_cases hij : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val
  · have hgrade : energy I = energy J := congrArg Nat.cast hij
    have hdegree : 2 * (d : ℤ) + 2 = (_root_.Lemmata.FockCircuits.doubledEnergy A.val : ℤ) + _root_.Lemmata.FockCircuits.doubledEnergy B.val := by
      simp only [sourceEnergy_sort] at hd
      omega
    have readout := shifted_supercommutator_readout energy aMat bMat
      (_root_.Lemmata.FockCircuits.doubledEnergy A.val) (_root_.Lemmata.FockCircuits.doubledEnergy B.val) s
      ((-1 : R) ^ (A.val.sort.length * B.val.sort.length)) d hdegree I J hgrade
    rw [hA, hB] at readout
    have hidx : 2 * (-s - 1) = -2 * s - 2 := by ring
    have hres := shifted_weighted_matrix_residue_all R L K A B I J d hd hij
      (by omega) (-s - 1) (hidx ▸ hs)
    rw [hidx] at hres
    apply readout.symm.trans
    simpa only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] using hres
  · have hne : I ≠ J := fun e => hij (congrArg (fun x : Index L => _root_.Lemmata.FockCircuits.doubledEnergy x.val) e)
    have hgrade : energy I ≠ energy J := by dsimp [energy]; omega
    simp only [hne, ↓reduceIte, zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    let q : ℤ := 2 * s + (_root_.Lemmata.FockCircuits.doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
    have hforward := opposite_modes_off_energy energy aMat bMat (-q) I J hgrade
    have hreverse := opposite_modes_off_energy energy bMat aMat q I J hgrade
    rw [neg_neg] at hforward
    change _ * ((energyMode energy aMat (-q) * energyMode energy bMat q) I J -
      _ * (energyMode energy bMat q * energyMode energy aMat (-q)) I J) = _
    rw [hforward, hreverse, mul_zero, sub_zero, mul_zero]

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedBlockCuts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From shifted Fock modes to the two crossing factorizations

The tensor in a fixed source block is its integral vacuum pairing times the
Kronecker delta on the exterior-state indices. Its two summands factor through
energy cutoffs differing by twice the coefficient shift in doubled-energy units.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {S I J : Type*} [Fintype S]

omit [Fintype S] in
/-- A matrix entry in its energy-difference diagonal has exactly the specified
change of energy, including for negative shifts. -/
private theorem homogeneous_energyMode (energy : S → ℤ) (A : Matrix S S ℤ) (h : ℤ) :
    ModeHomogeneous energy h (fun b => energyMode energy A (2 * b + h)) := by
  intro b out input hn
  by_cases he : energy out - energy input = 2 * b + h
  · omega
  · exact (hn (by simp [energyMode, he])).elim

/-- Apply the two finite cut bounds to an energy-mode residue identity. -/
theorem shiftedBlockCuts_of_modes [DecidableEq S] (energy : S → ℤ)
    (h h' H E s : ℤ) (m d : ℕ) (hdeg : 2 * (d : ℤ) + 2 = h + h')
    (hh : h ≤ H) (hh' : h' ≤ H) (X : I → Matrix S S ℤ)
    (Y : J → Matrix S S ℤ) (C : I → J → ℤ)
    (hres : ∀ i j (out input : Cutoff energy E),
      (∑ a : Fin (d + 1), multiplier d a.val *
        (let q := 2 * s + h' - 2 * (a : ℕ)
         (energyMode energy (X i) (-q) * energyMode energy (Y j) q) out.val input.val -
           (-1 : ℤ) ^ (m * m) *
             (energyMode energy (Y j) q * energyMode energy (X i) (-q)) out.val input.val)) =
          C i j * (if out = input then 1 else 0)) :
    ShiftedBlockCuts energy H E s d C := by
  obtain ⟨p, q, r, t, hf⟩ := shiftedBlockFactorization energy h h' H E s m d
    (by omega) hh hh' (fun i b => energyMode energy (X i) (2 * b + h))
    (fun j b => energyMode energy (Y j) (2 * b + h'))
    (fun i => homogeneous_energyMode _ _ _) (fun j => homogeneous_energyMode _ _ _)
  refine ⟨p, q, r, t, ?_⟩
  intro i j out input
  rw [← hf i j out input, ← hres i j out input]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  have hfirst : 2 * firstExponent d s a + h = -(2 * s + h' - 2 * (a : ℕ)) := by
    unfold firstExponent
    omega
  have hsecond : 2 * secondExponent s a + h' = 2 * s + h' - 2 * (a : ℕ) := by
    unfold secondExponent
    omega
  rw [hfirst, hsecond]

open Lemmata.FockCircuits.FiniteIdentity

/-- The integral block tensor from the finite exterior-algebra operators in Appendix B.
All terminal states in the energy cutoff are included. -/
theorem fock_block_cuts (L K H E h h' m d : ℕ) (s : ℤ)
    (A : I → Index L) (B : J → Index L)
    (hA : ∀ i, Lemmata.FockCircuits.doubledEnergy (A i).val = h)
    (hB : ∀ j, Lemmata.FockCircuits.doubledEnergy (B j).val = h')
    (hcA : ∀ i, (A i).val.card = m) (hcB : ∀ j, (B j).val.card = m)
    (hd : 2 * d + 2 = h + h') (hh : h ≤ H) (hh' : h' ≤ H)
    (hcut : E + K + H + 4 ≤ 2 * L) (hs : |2 * (-s - 1)| ≤ K) :
    ShiftedBlockCuts (fun x : Index L => (Lemmata.FockCircuits.doubledEnergy x.val : ℤ))
      H E s d (fun i j => matrix ℤ L (Pi.single (A i) 1) ⟨∅, by simp⟩ (B j)) := by
  let energy : Index L → ℤ := fun x => Lemmata.FockCircuits.doubledEnergy x.val
  apply shiftedBlockCuts_of_modes energy h h' H E s m d (by omega) (by omega) (by omega)
    (fun i => matrix ℤ L (Pi.single (A i) 1)) (fun j => matrix ℤ L (Pi.single (B j) 1))
  intro i j out input
  have hin : Lemmata.FockCircuits.doubledEnergy input.val.val ≤ E := by
    have he : (Lemmata.FockCircuits.doubledEnergy input.val.val : ℤ) ≤ E := input.property
    exact_mod_cast he
  have hres := shifted_operator_identity ℤ L K (A i) (B j) out.val input.val d s
    (by simpa only [sourceEnergy_sort, hA, hB] using hd)
    (by simp only [sourceEnergy_sort, hA, hB]; omega)
    (by rwa [show -2 * s - 2 = 2 * (-s - 1) by ring])
  have hdiag (U : Index L) (b : ℤ) : diagonal ℤ L b (Pi.single U 1) =
      energyMode energy (matrix ℤ L (Pi.single U 1)) b := rfl
  rw [mul_comm (matrix _ _ _ _ _)]
  simpa only [Finset.length_sort, hcA, hcB, hB, multiplier, hdiag, Subtype.val_inj] using hres

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_VacuumPairing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vacuum pairing in the shifted crossing

The empty-output matrix entry of the finite fermion field is the signed
Pascal minor in Appendix B. Coordinates of exterior products give the
determinant, and the energy-sector enumeration gives the same pairing as the
unimodularity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  {n : ℕ}

/-- The coordinate of a wedge on an ordered set of modes is a determinant. -/
private theorem wedge_coefficient_det (b : Module.Basis I R M)
    (B : Set.powersetCard I n) (v : Fin n → M) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B.val =
      (Matrix.of fun i j ↦ b.repr (v i) (B.val.orderEmbOfFin B.prop j)).det := by
  classical
  have h : (b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype =
      (b.exteriorPower n).coord B := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Subtype.ext_iff]
  change ((b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype)
      (exteriorPower.ιMulti R n v) = _
  rw [h, exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

/-- A homogeneous wedge has no coordinate in another occupation degree. -/
private theorem wedge_coefficient_eq_zero_of_card_ne (b : Module.Basis I R M)
    (B : Finset I) (v : Fin n → M) (hB : B.card ≠ n) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B = 0 := by
  classical
  have h : (b.ExteriorAlgebra.coord B).comp (⋀[R]^n M).subtype = 0 := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis,
      Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.zero_apply]
    exact Finsupp.single_eq_of_ne (fun h ↦ hB (h ▸ C.prop))
  exact LinearMap.congr_fun h (exteriorPower.ιMulti R n v)

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Set.powersetCard
open scoped BigOperators

/-- At the empty output only deletion modes contribute, in increasing source order. -/
private theorem rightProjection_kernel_single_one (R : Type*) [CommRing R] (L : ℕ) (A : Index L) :
    rightProjection R (kernel R L (Pi.single A 1)) =
      ExteriorAlgebra.ιMulti R A.val.card (fun i => finiteVector R L
        (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R))) := by
  classical
  rw [kernel, realize_single, one_smul, map_mul, rightProjection_kernel, mul_one]
  change ExteriorAlgebra.map (rightParticle R)
    (ExteriorAlgebra.map (substitution R L)
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra A.val)) = _
  rw [ExteriorAlgebra.basis_apply_ofCard (n := A.val.card) _ rfl]
  unfold ExteriorAlgebra.ιMulti_family
  rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp [Function.comp_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- The vacuum matrix entry on an equal-cardinality sector is the signed
minor of the divided-derivative contraction matrix in Appendix B. -/
theorem vacuum_matrix_det (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card = A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      (dualSign B.val : R) *
        (Matrix.of fun i j : Fin A.val.card =>
          (negativeCoefficient (A.val.orderEmbOfFin rfl i) (B.val.orderEmbOfFin h j) : R)).det := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = _
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  have coeff := wedge_coefficient_det (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard h)
    (fun i => finiteVector R L (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R)))
  rw [show (Fock.basis R).repr _ B.val = _ from coeff]
  congr 2
  ext i j
  change finiteVector R L _ (B.val.orderEmbOfFin h j) = _
  exact finiteVector_apply R L _ ⟨_, Finset.mem_range.mp ((Finset.mem_powerset.mp B.property)
    (B.val.orderEmbOfFin_mem h j))⟩

/-- Unequal occupation sectors have zero vacuum pairing. -/
theorem vacuum_matrix_eq_zero_of_card_ne (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card ≠ A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B = 0 := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = 0
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  exact mul_eq_zero_of_right _ (wedge_coefficient_eq_zero_of_card_ne _ B.val _ h)


/-- The negative mode gives a sign depending on each row alone. -/
theorem det_negativeCoefficient {m : ℕ} (a b : Fin m → ℕ) :
    (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient (a i) (b j)).det =
      (-1 : ℤ) ^ (∑ i, a i) *
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ)).det := by
  simpa only [Lemmata.FockCircuits.negativeCoefficient, Nat.add_comm, Matrix.of_apply,
    Finset.prod_pow_eq_pow_sum] using
      Matrix.det_mul_column (fun i => (-1 : ℤ) ^ a i)
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ))

/-- With the order reversal from the vacuum contraction, the signed matrix is
exactly the integral pairing in each energy sector of Appendix B. -/
theorem signed_det_negativeCoefficient_eq_sectorPairing {n m bound : ℕ}
    (I J : EnergySector n m bound) :
    (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient
        (Set.powersetCard.ofFinEmbEquiv.symm I.val i).val
        (Set.powersetCard.ofFinEmbEquiv.symm J.val j).val).det =
      sectorPairing n m bound I J := by
  rw [det_negativeCoefficient, ← mul_assoc, ← pow_add]
  rfl


/-- Embedding into a larger cutoff preserves the increasing enumeration of the modes. -/
theorem sectorIndex_order {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) :
    (fun i => ((ofFinEmbEquiv.symm I i).val)) =
      (sectorIndex hn I).val.orderEmbOfFin (sectorIndex_card hn I) := by
  apply Finset.orderEmbOfFin_unique
  · intro i
    exact Finset.mem_map.mpr ⟨_, I.val.orderEmbOfFin_mem I.prop i, rfl⟩
  · exact (Fin.valOrderEmb n).strictMono.comp (ofFinEmbEquiv.symm I).strictMono

@[simp] theorem sectorIndex_energy {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : Lemmata.FockCircuits.doubledEnergy (sectorIndex hn I).val =
      doubledSectorEnergy I := by
  unfold Lemmata.FockCircuits.doubledEnergy doubledSectorEnergy
  rw [← Finset.map_orderEmbOfFin_univ (sectorIndex hn I).val (sectorIndex_card hn I),
    Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, ← sectorIndex_order]

private theorem vacuum_matrix_det_of_card {m L : ℕ} (I J : Index L)
    (hI : I.val.card = m) (hJ : J.val.card = m) :
    matrix ℤ L (Pi.single I 1) ⟨∅, by simp⟩ J = (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => negativeCoefficient (I.val.orderEmbOfFin hI i)
          (J.val.orderEmbOfFin hJ j)).det := by
  subst m
  rw [vacuum_matrix_det ℤ I J hJ, dualSign, hJ, Nat.choose_two_right]
  rfl

/-- The vacuum coefficient in the finite operator identity is the paper's
integral pairing, with identical orderings of the rows and columns. -/
theorem vacuum_matrix_sectorPairing {n m bound L : ℕ} (hn : n ≤ L)
    (I J : EnergySector n m bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.val) =
      sectorPairing n m bound I J := by
  rw [vacuum_matrix_det_of_card _ _ (sectorIndex_card hn I.val) (sectorIndex_card hn J.val),
    ← sectorIndex_order, ← sectorIndex_order]
  exact signed_det_negativeCoefficient_eq_sectorPairing I J

/-- The simultaneous matrix of vacuum entries on all nonempty states of bounded
energy is the integral block matrix from Appendix B. -/
theorem vacuum_matrix_crossingPairing {n bound L : ℕ} (hn : n ≤ L)
    (I J : Σ m : Fin n, EnergySector n (m.val + 1) bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.2.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.2.val) =
      crossingPairing n bound I J := by
  obtain ⟨i, I⟩ := I
  obtain ⟨j, J⟩ := J
  by_cases h : i = j
  · subst j
    rw [crossingPairing, Matrix.blockDiagonal'_apply_eq]
    exact vacuum_matrix_sectorPairing hn I J
  · rw [crossingPairing, Matrix.blockDiagonal'_apply_ne
      (fun k : Fin n => sectorPairing n (k.val + 1) bound) I J h]
    apply vacuum_matrix_eq_zero_of_card_ne
    simp only [sectorIndex_card]
    exact fun hij => h (Fin.ext (by omega))

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedBlocks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembly of the shifted crossing blocks

Appendix B indexes a block by the particle number and the two doubled source
energies. We extend both factors of each cut by zero at incompatible source
indices, concatenate their intermediate coordinates, and remove the integral
pairing by its inverse. Each cut retains its own set of intermediate states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

theorem blockCoordinates_card_le (n H : ℕ) (M : Type*) [Fintype M] :
    Fintype.card (BlockCoordinates n H M) ≤ n * (H + 1)^3 * Fintype.card M := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : CrossingBlock n H, (H + 1) * Fintype.card M := by
      apply Finset.sum_le_sum
      intro t _
      rw [Fintype.card_prod, Fintype.card_fin]
      apply Nat.mul_le_mul_right
      have := t.2.1.isLt
      have := t.2.2.isLt
      unfold blockPoleDegree
      omega
    _ = _ := by simp [CrossingBlock] <;> ring

/-- Concatenate the local factorizations and apply the inverse of the signed
integral pairing. The first summand factors on `(i, α) | (j, β)` and the second
on `(i, β) | (j, α)`. -/
theorem assembleCrossingBlocks (n H : ℕ) (Y K L : Type*)
    [Fintype K] [Fintype L] [DecidableEq Y]
    (blocks : ∀ t : CrossingBlock n H, BlockDecomposition t Y K L) :
    ∃ (a b : BlockCoordinates n H K → CrossingState n H → Y → ℤ)
      (c d : BlockCoordinates n H L → CrossingState n H → Y → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  classical
  unfold BlockDecomposition at blocks
  choose a b c d hblock using blocks
  let a' (v : BlockCoordinates n H K) := extendByZero (a v.1 v.2)
  let b' (v : BlockCoordinates n H K) := extendByZero (b v.1 v.2)
  let c' (v : BlockCoordinates n H L) := extendByZero (c v.1 v.2)
  let d' (v : BlockCoordinates n H L) := extendByZero (d v.1 v.2)
  suffices h : ∀ i j α β, ∑ k, a' k i α * b' k j β + ∑ l, c' l i β * d' l j α =
      crossingPairing n H i j * (if α = β then 1 else 0) by
    obtain ⟨a'', c'', h'⟩ :=
      normalizeCrossing a' b' c' d' _ (crossingPairing_isUnit n H) h
    exact ⟨a'', b', c'', d', h'⟩
  intro i j α β
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  let t₀ : CrossingBlock n H := (i.1, sourceGrade i, sourceGrade j)
  have off (t : CrossingBlock n H) (h : t ≠ t₀ ∨ i.1 ≠ j.1) :
      ¬(isBlockRow t i ∧ isBlockColumn t j) := by
    rintro ⟨hr, hc⟩
    obtain ⟨hm, he⟩ := Prod.mk.inj hr
    obtain ⟨hm', he'⟩ := Prod.mk.inj hc
    have ht : t = t₀ := Prod.ext hm (Prod.ext he he')
    exact h.elim (· ht) (· (hm.symm.trans hm'))
  have zero (t : CrossingBlock n H) (ht : ¬(isBlockRow t i ∧ isBlockColumn t j)) :
      ∑ k, a' ⟨t, k⟩ i α * b' ⟨t, k⟩ j β +
        ∑ l, c' ⟨t, l⟩ i β * d' ⟨t, l⟩ j α = 0 := by
    by_cases hr : isBlockRow t i
    · have hc : ¬isBlockColumn t j := fun hc => ht ⟨hr, hc⟩
      simp [b', d', extendByZero, hc]
    · simp [a', c', extendByZero, hr]
  by_cases hij : i.1 = j.1
  · rw [Finset.sum_eq_single t₀]
    · have hr : isBlockRow t₀ i := rfl
      have hc : isBlockColumn t₀ j := Prod.ext hij rfl
      simpa only [a', b', c', d', extendByZero, dite_eq_left hr, dite_eq_left hc] using
        hblock t₀ ⟨i, hr⟩ ⟨j, hc⟩ α β
    · intro t _ ht
      exact zero t (off t (.inl ht))
    · simp
  · rw [Finset.sum_eq_zero (fun t _ => zero t (off t (.inr hij)))]
    rcases i with ⟨mi, i⟩
    rcases j with ⟨mj, j⟩
    rw [crossingPairing, Matrix.blockDiagonal'_apply_ne _ _ _ hij, zero_mul]


open Lemmata.FockCircuits.FiniteIdentity

private theorem degree_of_inhabited_block {n H : ℕ} {t : CrossingBlock n H}
    (i : BlockRows t) (j : BlockColumns t) :
    2 * blockPoleDegree t + 2 = t.2.1.val + t.2.2.val := by
  have hi := Prod.mk.inj i.property
  have hj := Prod.mk.inj j.property
  have he : t.2.1.val = doubledSectorEnergy i.val.2.val := congrArg Fin.val hi.2
  have he' : t.2.2.val = doubledSectorEnergy j.val.2.val := congrArg Fin.val hj.2
  have hm := congrArg Fin.val (hi.1.symm.trans hj.1)
  rw [blockPoleDegree, he, he', doubledSectorEnergy_eq, doubledSectorEnergy_eq]
  omega

/-- Integral crossing at a fixed energy cutoff and shift. The finite-mode
window contains the coefficient of both products, and the sizes of the two
intermediate spaces retain the signs of the shift. -/
theorem finiteShiftedCrossing (N B H E : ℕ) (s : ℤ)
    (hHN : H ≤ N) (hcut : E + B + H + 4 ≤ 2 * N)
    (hs : |2 * (-s - 1)| ≤ (B : ℤ)) :
    ∃ (a b : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H + 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ)
      (c d : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H - 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  apply assembleCrossingBlocks
  intro t
  classical
  by_cases ht : Nonempty (BlockRows t × BlockColumns t)
  · obtain ⟨⟨i₀, j₀⟩⟩ := ht
    let A (i : BlockRows t) := sectorIndex hHN i.val.2.val
    let C (j : BlockColumns t) := sectorIndex hHN j.val.2.val
    have hA (i : BlockRows t) : Lemmata.FockCircuits.doubledEnergy (A i).val = t.2.1.val := by
      simp only [A, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj i.property).2.symm
    have hC (j : BlockColumns t) : Lemmata.FockCircuits.doubledEnergy (C j).val = t.2.2.val := by
      simp only [C, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj j.property).2.symm
    have hcA (i : BlockRows t) : (A i).val.card = t.1.val + 1 := by
      simp only [A, sectorIndex_card, (Prod.mk.inj i.property).1]
    have hcC (j : BlockColumns t) : (C j).val.card = t.1.val + 1 := by
      simp only [C, sectorIndex_card, (Prod.mk.inj j.property).1]
    obtain ⟨p, q, r, u, hf⟩ := fock_block_cuts N B H E t.2.1.val t.2.2.val
      (t.1.val + 1) (blockPoleDegree t) s A C hA hC hcA hcC
      (degree_of_inhabited_block i₀ j₀) (Nat.le_of_lt_succ t.2.1.isLt)
      (Nat.le_of_lt_succ t.2.2.isLt) hcut hs
    refine ⟨p, q, r, u, ?_⟩
    intro i j α β
    simpa only [A, C, vacuum_matrix_crossingPairing] using (hf i j α β).symm
  · exact ⟨0, 0, 0, 0, fun i j => (ht ⟨(i, j)⟩).elim⟩

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedCrossing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral factorizations for the two-wire crossing tensor

The wire labels are numbered from zero, and each of the two summands has its
own number of factor coordinates. The four integer arrays can be reduced into
any field without changing either cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

private theorem padded_contraction {K X Y : Type*} [Fintype K] {r : ℕ}
    (hr : Fintype.card K ≤ r) (f g : K → X → Y → ℤ) (i j : X) (α β : Y) :
    ∑ k, padded r f k i α * padded r g k j β = ∑ k, f k i α * g k j β := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_trunc (hf := fun k => by simp [padded, Fin.natAdd])]
  simpa [padded] using (Fintype.equivFin K).symm.sum_comp (fun k => f k i α * g k j β)

/-- Convert the state and factor indices of an integral crossing to numbered
wires, padding each cut independently to its prescribed bound. -/
theorem integralCrossing_of_factors {X Y K L : Type*}
    [Fintype X] [Fintype Y] [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    {x y plus minus : ℕ} (hx : Fintype.card X = x) (hy : Fintype.card Y = y)
    (hk : Fintype.card K ≤ plus) (hl : Fintype.card L ≤ minus)
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ k, c k i β * d k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) :
    Nonempty (IntegralCrossing x y plus minus) := by
  let ex := (Fintype.equivFinOfCardEq hx).symm
  let ey := (Fintype.equivFinOfCardEq hy).symm
  refine ⟨⟨fun k i α => padded _ a k (ex i) (ey α),
    fun k j β => padded _ b k (ex j) (ey β), fun k i β => padded _ c k (ex i) (ey β),
    fun k j α => padded _ d k (ex j) (ey α), ?_⟩⟩
  intro i j α β
  rw [padded_contraction hk, padded_contraction hl, h]
  simp


/-- Finite, integer form of the shifted crossing in doubled energy units.
The first wire omits the empty state, and the intermediate cutoffs differ by
twice the Laurent coefficient shift. -/
theorem integral_shifted_crossing (H E : ℕ) (s : ℤ) :
    Nonempty (IntegralCrossing (cutoffCount H - 1) (cutoffCount E)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H + 2*s).toNat)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H - 2*s).toNat)) := by
  let B := (2*(-s-1)).natAbs
  let N := E + B + H + 4
  have hs : |2*(-s-1)| ≤ (B : ℤ) := by simp [B]
  obtain ⟨a, b, c, d, hid⟩ := finiteShiftedCrossing N B H E s (by dsimp [N]; omega)
    (by dsimp [N]; omega) hs
  have bound (v : ℤ) : Fintype.card (BlockCoordinates H H (CrossingCutoff N v)) ≤
      (H+1)^4 * cutoffCount v.toNat := by
    apply (blockCoordinates_card_le H H (CrossingCutoff N v)).trans
    apply Nat.mul_le_mul _ (modeCutoff_card_le N v)
    calc
      H * (H+1)^3 ≤ (H+1) * (H+1)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (H+1)^4 := by ring
  exact integralCrossing_of_factors (crossingState_card H) (modeCutoff_card_eq N E (by dsimp [N]; omega))
    (bound _) (bound _) a b c d hid

/-- Theorem 3.1 of *VP and VNP differ over every field*. For two prescribed
wire rates and one signed shift, the same integer tensors work over every field.
The limits of the two factor bounds are distinct when the shift is nonzero.
The ordinary flattening ranks follow from `IntegralCrossing.flatteningRanks`. -/
theorem shiftedCrossing (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    ∃ x y plus minus : ℕ → ℕ,
      Tendsto (fun n : ℕ => Real.logb 2 (x n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (y n) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (plus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2+δ))) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (minus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2-δ))) ∧
      ∀ n, Nonempty (IntegralCrossing (x n) (y n) (plus n) (minus n)) := by
  obtain ⟨hx, hy, hr⟩ := shiftedCrossing_rates t u δ ht hu hlo hhi
  refine ⟨_, _, crossingFactorBound t u δ true, crossingFactorBound t u δ false,
    hx, hy, hr true, hr false, ?_⟩
  intro n
  simpa only [crossingFactorBound, Bool.false_eq_true, ↓reduceIte, add_comm
    (crossingEnergy t n : ℤ) (crossingEnergy u n : ℤ)] using
      integral_shifted_crossing (crossingEnergy t n) (crossingEnergy u n) (crossingShift δ n)

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CrossingPlacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placing the two crossing wires at tensor parties

The four roles in Lemma 3.2 are the positive and negative endpoints of the two
wires. An arbitrary map from roles to parties may put several endpoints at one
party. Its local basis retains a coordinate for each role at that party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped BigOperators

variable {x y plus minus : ℕ} {J k : Type*}

/-- The chosen integral crossing factors sum to the product of the two
Kronecker deltas in any coefficient ring. -/
theorem plusArray_add_minusArray [Ring k] (f : IntegralCrossing x y plus minus)
    (z : (r : Terminal) → terminalBasis x y r) :
    plusArray k f z + minusArray k f z =
      (if (z (.inl false) : Fin x) = z (.inl true) then 1 else 0) *
      (if (z (.inr false) : Fin y) = z (.inr true) then 1 else 0) := by
  simpa only [plusArray, minusArray, map_add, map_mul, map_sum, apply_ite (Int.castRingHom k),
    map_one, map_zero, Int.coe_castRingHom] using congrArg (Int.castRingHom k)
    (f.identity (z (.inl false)) (z (.inl true)) (z (.inr false)) (z (.inr true)))

variable [Fintype J] [CommRing k]

/-- The direct sum of the two placed ordinary summands locally restricts to
the two-wire tensor. This covers arbitrary coincidences among all terminals. -/
theorem placed_crossing_restricts (p : Terminal → J) (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (placedTensor p (terminalBasis x y) (plusArray k f))
      (placedTensor p (terminalBasis x y) (minusArray k f))) (terminalWires p x y) := by
  let P := placedTensor p (terminalBasis x y) (plusArray k f)
  let M := placedTensor p (terminalBasis x y) (minusArray k f)
  apply (directSum_restricts_add P.coeff M.coeff).trans
  apply (restricts_of_reindex (fun j => terminalEquiv p x y j) _).1
  intro z
  let coords : (r : Terminal) → terminalBasis x y r :=
    fun r => terminalEquiv p x y (p r) (z (p r)) r rfl
  change (terminalWires p x y).coeff z = plusArray k f coords + minusArray k f coords
  rw [plusArray_add_minusArray]
  have hxPlus : coords (.inl false) = (z (p (.inl false))).1.1 rfl := rfl
  have hxMinus : coords (.inl true) = (z (p (.inl true))).1.2 rfl := rfl
  have hyPlus : coords (.inr false) = (z (p (.inr false))).2.1 rfl := rfl
  have hyMinus : coords (.inr true) = (z (p (.inr true))).2.2 rfl := rfl
  simp only [terminalWires, tensorProduct, wire, hxPlus, hxMinus, hyPlus, hyMinus]
  split_ifs <;> simp_all

/-- Realize the two shifted factors at independently placed pairs of centers.
A local restriction of the direct sum of the two wire networks gives the two
original identity wires at the four terminals. -/
theorem crossingNetworks_restricts (p : Terminal → J) (centerPlus centerMinus : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (crossingNetwork p centerPlus false x y plus)
      (crossingNetwork p centerMinus true x y minus)) (terminalWires (k := k) p x y) := by
  apply Restricts.trans _ (placed_crossing_restricts p f)
  apply directSum_restricts
  · exact cutFactorization_restricts p (cutSide false) centerPlus (terminalBasis x y) (Fin plus)
      (fun z a => (f.leftPlus a (z (.inl false) rfl) (z (.inr false) rfl) : k))
      (fun z a => (f.rightPlus a (z (.inl true) rfl) (z (.inr true) rfl) : k))
  · exact cutFactorization_restricts p (cutSide true) centerMinus (terminalBasis x y) (Fin minus)
      (fun z a => (f.leftMinus a (z (.inl false) rfl) (z (.inr true) rfl) : k))
      (fun z a => (f.rightMinus a (z (.inl true) rfl) (z (.inr false) rfl) : k))

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CrossingSpectralBound
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral bounds for the two shifted crossing cuts

Section 3.2 of *VP and VNP differ over every field* places four terminals and
two pairs of auxiliary centers at a single spectral point. The two cuts have
independent ranks. This file derives the numerical inequality in the wire
distances from the integral factors and local restrictions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped NNReal

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)
variable {x y plus minus : ℕ}

/-- The sum of the spectral values of the two cut networks bounds the value
of the original wires, including when some of the wire dimensions vanish. -/
theorem crossing_value_le (p : Terminal → J) (cp cm : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    F.value (terminalWires p x y) ≤ F.value (crossingNetwork p cp false x y plus) +
      F.value (crossingNetwork p cm true x y minus) :=
  (F.monotone (crossingNetworks_restricts p cp cm f)).trans_eq (F.value_directSum _ _)

private theorem card_fin_instance (n : ℕ) (inst : Fintype (Fin n)) :
    @Fintype.card (Fin n) inst = n := by
  exact (@Fintype.card_congr _ _ inst (Fin.fintype n) (Equiv.refl _)).trans (Fintype.card_fin n)

/-- The four terminal wires and one rank wire give the cost of either cut.
Reversing the second wire exchanges its assignments to the two centers. -/
theorem crossingNetwork_value (p : Terminal → J) (c : Bool → J) (flipY : Bool) {rank : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < rank) :
    (F.value (crossingNetwork p c flipY x y rank) : ℝ) =
      (x : ℝ) ^ (F.wireDistance (p (.inl false)) (c false) +
        F.wireDistance (p (.inl true)) (c true)) *
      (y : ℝ) ^ (F.wireDistance (p (.inr flipY)) (c false) +
        F.wireDistance (p (.inr (!flipY))) (c true)) *
      (rank : ℝ) ^ F.wireDistance (c false) (c true) := by
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  have hy' : 0 < (y : ℝ) := Nat.cast_pos.mpr hy
  let dims : Option Terminal → ℕ
    | none => rank
    | some (.inl _) => x
    | some (.inr _) => y
  have hcard (e : Option Terminal) :
      Fintype.card (cutBasis (terminalBasis x y) (Fin rank) e) = dims e := by
    rcases e with _ | (b | b) <;> exact card_fin_instance _ _
  unfold crossingNetwork
  rw [F.value_wireNetwork_eq_prod_rpow]
  · simp only [hcard, Fintype.prod_option, Fintype.prod_sum_type, Fintype.prod_bool]
    cases flipY <;>
      simp only [dims, cutSource, cutTarget, cutSide, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, Real.rpow_add hx', Real.rpow_add hy'] <;> ring
  · intro e
    rw [hcard]
    rcases e with _ | (b | b)
    · exact hr
    · exact hx
    · exact hy

/-- The spectral inequality used in the proof of norm rigidity. Both pairs
of centers and all four terminals may occupy arbitrary, even coincident,
parties at the same spectral point. The cut ranks need not agree. -/
theorem crossing_spectral_inequality (p : Terminal → J) (cp cm : Bool → J)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < plus) (hm : 0 < minus)
    (f : IntegralCrossing x y plus minus) :
    (x : ℝ) ^ F.wireDistance (p (.inl false)) (p (.inl true)) *
      (y : ℝ) ^ F.wireDistance (p (.inr false)) (p (.inr true)) ≤
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cp false) +
      F.wireDistance (p (.inl true)) (cp true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr false)) (cp false) +
      F.wireDistance (p (.inr true)) (cp true)) *
    (plus : ℝ) ^ F.wireDistance (cp false) (cp true) +
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cm false) +
      F.wireDistance (p (.inl true)) (cm true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr true)) (cm false) +
      F.wireDistance (p (.inr false)) (cm true)) *
    (minus : ℝ) ^ F.wireDistance (cm false) (cm true) := by
  have h := NNReal.coe_le_coe.mpr (crossing_value_le F p cp cm f)
  simpa only [terminalWires, F.value_tensorProduct, NNReal.coe_mul, NNReal.coe_add,
    F.value_wire_eq_rpow _ _ hx, F.value_wire_eq_rpow _ _ hy,
    crossingNetwork_value F p cp false hx hy hp, crossingNetwork_value F p cm true hx hy hm,
    Bool.not_true, Bool.not_false] using h

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NormRigidity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Norm rigidity from the shifted crossing

The two flattening bounds in Theorem 3.1 give a geometric inequality on the
cost of placing the auxiliary wire endpoints. This file derives Lemma 3.2's
inner-product conclusion from that inequality. If the dual quadratic bound
fails at smooth points, both costs strictly decrease along suitable directions.
Dense differentiability of the norm supplies supporting functionals and extends
the estimate to arbitrary vectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NormRigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm's derivative at the opposite vector is the opposite functional. -/
theorem norm_deriv_neg {y : E} {g : E →L[ℝ] ℝ} (hg : HasFDerivAt (‖·‖) g y) :
    HasFDerivAt (‖·‖) (-g) (-y) := by
  simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)

private theorem normAlongMotion {x z : E} {f : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) :
    HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
  have hl : HasDerivAt (fun ε : ℝ => x - ε • z) (-z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_sub x
  simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

/-- A negative derivative at zero forces a decrease for every sufficiently
small positive step, without any derivative assumptions away from zero. -/
theorem eventually_lt_of_deriv_neg {F : ℝ → ℝ} {d : ℝ}
    (hF : HasDerivAt F d 0) (hd : d < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε < F 0 := by
  filter_upwards [hF.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with ε hε hpos
  have hpos' : 0 < ε := hpos
  simp only [zero_add, smul_eq_mul] at hε
  by_contra! hle
  exact hε.not_ge (mul_nonneg (inv_nonneg.mpr hpos'.le) (sub_nonneg.mpr hle))

/-- A common movement of two endpoints decreases their weighted lengths even
after paying the linear cost for the new segment. -/
theorem weighted_norm_motion {x y : E} {f g : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u b : ℝ} {z : E} (hlt : b * ‖z‖ < (t • f + u • g) z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * b * ‖z‖ < t * ‖x‖ + u * ‖y‖ := by
  have hF := (((normAlongMotion (z := z) hf).const_mul t).add
    ((normAlongMotion (z := z) hg).const_mul u)).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).mul_const ‖z‖)
  have hd : t * (-f z) + u * (-g z) + 1 * b * ‖z‖ < 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul] at hlt
    linarith
  simpa using eventually_lt_of_deriv_neg hF hd

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm derivatives approximate the norm from below in every direction. -/
theorem exists_norm_derivative_approx (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : E) (f : E →L[ℝ] ℝ), HasFDerivAt (‖·‖) f z ∧
      f z = ‖z‖ ∧ ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x := by
  obtain ⟨z, hz, hxz⟩ := (dense_differentiableAt_norm (E := E)).exists_dist_lt x (half_pos hε)
  change DifferentiableAt ℝ (‖·‖) z at hz
  let f := fderiv ℝ (fun v : E => ‖v‖) z
  have hf : ‖f‖ ≤ 1 := NNReal.coe_one ▸
    norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm
  refine ⟨z, f, hz.hasFDerivAt, hz.fderiv_norm_self, hf, ?_⟩
  have hfxz : f z - f x ≤ ‖z - x‖ := calc
    f z - f x = f (z - x) := (map_sub f z x).symm
    _ ≤ ‖f (z - x)‖ := _root_.le_abs_self _
    _ ≤ ‖f‖ * ‖z - x‖ := f.le_opNorm _
    _ ≤ 1 * ‖z - x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = _ := one_mul _
  have hnxz : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
  rw [norm_sub_rev] at hfxz
  have hfz : f z = ‖z‖ := hz.fderiv_norm_self
  rw [dist_eq_norm] at hxz
  linarith

end

private theorem witness_of_lt_norm (F : E →L[ℝ] ℝ) (c : ℝ) (hc : 0 ≤ c) (hF : c < ‖F‖) :
    ∃ z : E, c * ‖z‖ < F z := by
  by_contra! hall
  apply (not_lt_of_ge (F.opNorm_le_bound hc ?_)) hF
  intro z
  rw [Real.norm_eq_abs, abs_le]
  have hn := hall (-z)
  rw [map_neg, norm_neg] at hn
  exact ⟨by linarith, hall z⟩

private theorem choose_displacement {S A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hA₂ : A^2 ≤ 2*S) (hB₂ : B^2 ≤ 2*S)
    (hbad : 2*S < A^2 + B^2) :
    ∃ δ : ℝ, -S < δ ∧ δ < S ∧ Real.sqrt (S+δ) < A ∧ Real.sqrt (S-δ) < B := by
  let δ := (A^2 - B^2) / 2
  have h₁ : -S < δ := by dsimp [δ] <;> linarith
  have h₂ : δ < S := by dsimp [δ] <;> linarith
  refine ⟨δ, h₁, h₂, ?_, ?_⟩
  · apply (Real.sqrt_lt' (by nlinarith : 0 < A)).mpr
    dsimp [δ]
    linarith
  · apply (Real.sqrt_lt' (by nlinarith : 0 < B)).mpr
    dsimp [δ]
    linarith

private theorem norm_smul_le_scalar (f : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (hf : ‖f‖ ≤ 1) :
    ‖t • f‖ ≤ t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa using (mul_le_mul_of_nonneg_left hf ht)

/-- A strict failure of the dual norm inequality yields simultaneous strict descent
directions for the two crossing costs. -/
theorem crossing_descent_directions (f g : E →L[ℝ] ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hbad : 2 * (t^2 + u^2) < ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2) :
    ∃ (δ : ℝ) (zp zm : E), -(t^2+u^2) < δ ∧ δ < t^2+u^2 ∧
      Real.sqrt (t^2+u^2+δ)*‖zp‖ < (t • f + u • g) zp ∧
      Real.sqrt (t^2+u^2-δ)*‖zm‖ < (t • f - u • g) zm := by
  have hn := add_le_add (norm_smul_le_scalar f ht.le hf) (norm_smul_le_scalar g hu.le hg)
  have hquad : (t+u)^2 ≤ 2*(t^2+u^2) := by nlinarith only [sq_nonneg (t-u)]
  have hplus : ‖t • f + u • g‖ ≤ t+u := (norm_add_le _ _).trans hn
  have hminus : ‖t • f - u • g‖ ≤ t+u := (norm_sub_le _ _).trans hn
  obtain ⟨δ, hδl, hδr, hp, hm⟩ := choose_displacement (norm_nonneg _) (norm_nonneg _)
    ((pow_le_pow_left₀ (norm_nonneg _) hplus 2).trans hquad)
    ((pow_le_pow_left₀ (norm_nonneg _) hminus 2).trans hquad) hbad
  obtain ⟨zp, hzp⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hp
  obtain ⟨zm, hzm⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hm
  exact ⟨δ, zp, zm, hδl, hδr, hzp, hzm⟩

/-- A placement satisfying the crossing inequality forces the dual quadratic
estimate on any two derivatives of the norm, as in equation (3.1). -/
theorem dual_bound_of_placement (hp : CrossingPlacement E) (x y : E)
    (f g : E →L[ℝ] ℝ) (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hf' : ‖f‖ ≤ 1) (hg' : ‖g‖ ≤ 1) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2 ≤ 2 * (t^2 + u^2) := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar g hu hg') 2
    simpa only [zero_smul, zero_add, zero_sub, norm_neg, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  rcases hu.eq_or_lt with h | hu
  · subst u
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar f ht.le hf') 2
    simpa only [zero_smul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  by_contra! hbad
  obtain ⟨δ, zp, zm, hδl, hδr, hz, hw⟩ := crossing_descent_directions f g ht hu hf' hg' hbad
  have hw' : √(t^2 + u^2 - δ) * ‖zm‖ < (t • f + u • (-g)) zm := by
    simpa [sub_eq_add_neg] using hw
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hplus, hminus⟩ :=
    (hnear.and ((weighted_norm_motion hf hg hz).and
      (weighted_norm_motion hf (norm_deriv_neg hg) hw'))).exists
  have hpos : 0 < ε := hε
  have hplacement := hp x y (ε • zp) (ε • zm) t u δ ht hu hδl hδr
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hplacement
  rw [norm_neg] at hminus
  rw [le_max_iff] at hplacement
  rcases hplacement with h | h <;> linarith

section

private theorem eval_le_squares (f : E →L[ℝ] ℝ) (x : E) :
    f x ≤ ‖f‖ ^ 2 / 4 + ‖x‖ ^ 2 := by
  have h := (le_abs_self (f x)).trans (f.le_opNorm x)
  nlinarith only [h, sq_nonneg (‖f‖ - 2 * ‖x‖)]

variable (D : Set (E →L[ℝ] ℝ))
    (hD : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ f ∈ D, ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x)
    (hdual : ∀ f ∈ D, ∀ g ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))

include hD hdual in
/-- The two dual combinations bound the weighted evaluations at `a + b` and `a - b`.
Approximate support functionals then give the upper half of the parallelogram law. -/
theorem parallelogram_le_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  let t := ‖a + b‖
  let u := ‖a - b‖
  have ht : 0 ≤ t := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  change t ^ 2 + u ^ 2 ≤ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (2 * (t + u) + 1)
  have hpos : 0 < 2 * (t + u) + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hpos
  have hscale : δ * (2 * (t + u) + 1) = ε := div_mul_cancel₀ ε hpos.ne'
  obtain ⟨f, hf, _, hfx⟩ := hD (a + b) δ hδ
  obtain ⟨g, hg, _, hgy⟩ := hD (a - b) δ hδ
  change t - δ ≤ f (a + b) at hfx
  change u - δ ≤ g (a - b) at hgy
  have happrox := add_le_add (mul_le_mul_of_nonneg_left hfx ht)
    (mul_le_mul_of_nonneg_left hgy hu)
  have heval := add_le_add (eval_le_squares (t • f + u • g) a)
    (eval_le_squares (t • f - u • g) b)
  simp only [map_add, map_sub] at happrox
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul] at heval
  linarith only [happrox, heval, hdual f hf g hg t u ht hu, hscale, hδ]

include hD hdual in
/-- Applying the upper parallelogram estimate to the sum and difference gives equality. -/
theorem parallelogram_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply le_antisymm (parallelogram_le_of_dual_bound D hD hdual a b)
  have h := parallelogram_le_of_dual_bound D hD hdual (a + b) (a - b)
  have ha : a + b + (a - b) = (2 : ℝ) • a := by rw [two_smul]; abel
  have hb : a + b - (a - b) = (2 : ℝ) • b := by rw [two_smul]; abel
  rw [ha, hb, norm_smul, norm_smul] at h
  norm_num at h
  linarith only [h]

include hD hdual in
/-- The real norm comes from an inner product whenever its approximate support
functionals satisfy the dual estimate (3.1). -/
theorem innerProduct_of_dual_bound : Nonempty (InnerProductSpace ℝ E) := by
  exact ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ by
    simpa only [sq] using parallelogram_of_dual_bound D hD hdual a b⟩

end

/-- The geometric implication of Lemma 3.2. In a finite-dimensional real
space the two crossing placement costs force the given norm to be Euclidean. -/
theorem innerProduct_of_placement [FiniteDimensional ℝ E] (hp : CrossingPlacement E) :
    Nonempty (InnerProductSpace ℝ E) := by
  let D : Set (E →L[ℝ] ℝ) := {f | ‖f‖ ≤ 1 ∧ ∃ x, HasFDerivAt (‖·‖) f x}
  apply innerProduct_of_dual_bound D
  · intro v ε hε
    obtain ⟨z, f, hz, _, hf, hv⟩ := exists_norm_derivative_approx v hε
    exact ⟨f, ⟨hf, z, hz⟩, hf, hv⟩
  · rintro f ⟨hf, x, hx⟩ g ⟨hg, y, hy⟩ t u ht hu
    exact dual_bound_of_placement hp x y f g hx hy hf hg ht hu

/-- The cost of adding two tensor summands contributes at most one bit beyond
the larger base-two exponent. -/
theorem exponent_le_max_add_one {A P Q : ℝ}
    (h : (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q) : A ≤ max P Q + 1 := by
  apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
  calc
    (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q := h
    _ ≤ (2 : ℝ)^(max P Q) + (2 : ℝ)^(max P Q) := add_le_add
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_left P Q))
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_right P Q))
    _ = (2 : ℝ)^(max P Q + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring

/-- For two exponentially scaled wire costs, subadditivity implies that the
target rate is bounded by the larger limiting cost. -/
theorem limit_le_max_of_two_powers {A P Q : ℕ → ℝ} {a p q : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hP : Tendsto P atTop (𝓝 p)) (hQ : Tendsto Q atTop (𝓝 q))
    (h : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ) * A n) ≤
      (2 : ℝ)^((n : ℝ) * P n) + (2 : ℝ)^((n : ℝ) * Q n)) : a ≤ max p q := by
  have hlim : Tendsto (fun n : ℕ => max (P n) (Q n) + 1 / n) atTop (𝓝 (max p q)) := by
    simpa using (hP.max hQ).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply le_of_tendsto_of_tendsto hA hlim
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hbound := exponent_le_max_add_one hn
  rw [← mul_max_of_nonneg _ _ hn'.le] at hbound
  apply (mul_le_mul_iff_right₀ hn').mp
  rwa [mul_add, mul_one_div_cancel hn'.ne']

private theorem pow_scaled_log_rate {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) (c : ℝ) :
    (2 : ℝ)^((n : ℝ) * (c * (Real.logb 2 d / n))) = d^c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * (c * (Real.logb 2 d / n)) = Real.logb 2 d * c by field_simp]
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- The four-terminal wire inequality at a common realization scale. The
two original wires have terminal-to-terminal lengths `2*x0` and `2*y0`. In each placement
the terminal links have lengths `xp,yp` or `xm,ym` and the two centers have
distances `2*ep` and `2*em`. The two crossing ranks may have different exponential rates. -/
theorem crossingPlacement_cost_limit {X Y Rplus Rminus : ℕ → ℕ}
    {t u rp rm σ x0 y0 ep em xp yp xm ym : ℝ} (hσ : 0 < σ)
    (hX : Tendsto (fun n : ℕ => Real.logb 2 (X n) / n) atTop (𝓝 t))
    (hY : Tendsto (fun n : ℕ => Real.logb 2 (Y n) / n) atTop (𝓝 u))
    (hp : Tendsto (fun n : ℕ => Real.logb 2 (Rplus n) / n) atTop (𝓝 rp))
    (hm : Tendsto (fun n : ℕ => Real.logb 2 (Rminus n) / n) atTop (𝓝 rm))
    (hpos : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Rplus n ∧ 0 < Rminus n)
    (hcost : ∀ᶠ n in atTop,
      (X n : ℝ)^(2*σ*x0) * (Y n : ℝ)^(2*σ*y0) ≤
      (X n : ℝ)^(2*σ*xp) * (Y n : ℝ)^(2*σ*yp) * (Rplus n : ℝ)^(2*σ*ep) +
      (X n : ℝ)^(2*σ*xm) * (Y n : ℝ)^(2*σ*ym) * (Rminus n : ℝ)^(2*σ*em)) :
    t * x0 + u * y0 ≤ max (t * xp + u * yp + ep * rp) (t * xm + u * ym + em * rm) := by
  have bound := limit_le_max_of_two_powers
    ((hX.const_mul (2*σ*x0)).add (hY.const_mul (2*σ*y0)))
    (((hX.const_mul (2*σ*xp)).add (hY.const_mul (2*σ*yp))).add (hp.const_mul (2*σ*ep)))
    (((hX.const_mul (2*σ*xm)).add (hY.const_mul (2*σ*ym))).add (hm.const_mul (2*σ*em))) (by
      filter_upwards [hpos, hcost, eventually_gt_atTop (0 : ℕ)] with n hn hc hnpos
      obtain ⟨hx, hy, hplus, hminus⟩ := hn
      have hx' : 0 < (X n : ℝ) := by exact_mod_cast hx
      have hy' : 0 < (Y n : ℝ) := by exact_mod_cast hy
      have hp' : 0 < (Rplus n : ℝ) := by exact_mod_cast hplus
      have hm' : 0 < (Rminus n : ℝ) := by exact_mod_cast hminus
      simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, mul_add,
        Real.rpow_add (show (0 : ℝ) < 2 by norm_num), pow_scaled_log_rate hnpos hx',
        pow_scaled_log_rate hnpos hy', pow_scaled_log_rate hnpos hp', pow_scaled_log_rate hnpos hm']
        using hc)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*σ by positivity)).mp
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 2*σ by positivity)]
  ring_nf at bound ⊢
  exact bound

private theorem eventually_pos_of_log_rate {D : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hD : Tendsto (fun n : ℕ => Real.logb 2 (D n) / n) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [hD.eventually_const_lt hd] with n hn
  by_contra! h
  rw [Nat.le_zero.mp h] at hn
  simp at hn

omit [NormedSpace ℝ E] in
/-- Theorem 3.1 turns the finite wire-cost inequality at one common realization
scale into the two geometric placement costs of Lemma 3.2. -/
theorem crossingPlacement_of_finiteCosts
    (hcost : ∀ x y zp zm : E, ∃ σ : ℝ, 0 < σ ∧ FiniteCrossingCost x y zp zm σ) :
    CrossingPlacement E := by
  intro x y zp zm t u δ ht hu hδl hδr
  obtain ⟨σ, hσ, hwire⟩ := hcost x y zp zm
  obtain ⟨X, Y, P, M, hX, hY, hP, hM, hfactors⟩ := Crossing.shiftedCrossing t u δ ht hu hδl hδr
  have hpos := (eventually_pos_of_log_rate ht hX).and ((eventually_pos_of_log_rate hu hY).and
    ((eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hP).and
     (eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hM)))
  have h := crossingPlacement_cost_limit (x0 := ‖x‖) (y0 := ‖y‖) (ep := ‖zp‖) (em := ‖zm‖)
    (xp := ‖x-zp‖) (yp := ‖y-zp‖) (xm := ‖x-zm‖) (ym := ‖-y-zm‖) hσ hX hY hP hM hpos (by
      filter_upwards [hpos] with n ⟨hx, hy, hp, hm⟩
      exact hwire hx hy hp hm (hfactors n).some)
  simpa only [mul_comm ‖zp‖, mul_comm ‖zm‖] using h

/-- A translate of one positive rescaling of a finite configuration lies
entirely in any prescribed nonempty open set. -/
theorem exists_homothety_mem {ι : Type*} [Finite ι] (p : ι → E) {U : Set E}
    (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ ∀ i, c + r • p i ∈ U := by
  obtain ⟨c, hc⟩ := hU'
  have hi (i : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c + r • p i ∈ U := by
    have hcont : Continuous (fun r : ℝ => c + r • p i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun r : ℝ => c + r • p i) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    exact hlim.eventually (hU.mem_nhds hc)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hp⟩ := (hpos.and (eventually_all.mpr hi)).exists
  exact ⟨c, r, hr, hp⟩

/-- A translated positive rescaling multiplies every pair distance by its scale. -/
theorem dist_homothety (c x y : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (c + r • x) (c + r • y) = r * dist x y := by
  simp [dist_smul₀, Real.norm_of_nonneg hr]

private theorem dist_to_neg (x : E) : dist x (-x) = 2 * ‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul]
  norm_num

/-- From scaled spectral costs on every finite configuration in an open set,
obtain the two placement inequalities on the whole normed space. -/
theorem placement_of_local_costs {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    CrossingPlacement E := by
  apply crossingPlacement_of_finiteCosts
  intro x y zp zm
  let p : Fin 8 → E := ![x, -x, y, -y, zp, -zp, zm, -zm]
  obtain ⟨c, r, hr, hc⟩ := exists_homothety_mem p hU hne
  obtain ⟨σ, hσ, hp⟩ := hcost (fun i => c + r • p i) hc
  refine ⟨σ*r, mul_pos hσ hr, ?_⟩
  intro X Y P M hx hy hP hM factor
  have hh := hp hx hy hP hM factor
  simp only [dist_homothety c _ _ hr.le] at hh
  change (X : ℝ)^(σ*(r*dist x (-x))) * (Y : ℝ)^(σ*(r*dist y (-y))) ≤
    (X : ℝ)^(σ*(r*dist x zp)+σ*(r*dist (-x) (-zp))) *
      (Y : ℝ)^(σ*(r*dist y zp)+σ*(r*dist (-y) (-zp))) * (P : ℝ)^(σ*(r*dist zp (-zp))) +
    (X : ℝ)^(σ*(r*dist x zm)+σ*(r*dist (-x) (-zm))) *
      (Y : ℝ)^(σ*(r*dist (-y) zm)+σ*(r*dist y (-zm))) * (M : ℝ)^(σ*(r*dist zm (-zm))) at hh
  have hflip : dist y (-zm) = dist (-y) zm := by simpa using (dist_neg_neg y (-zm)).symm
  simp only [dist_to_neg, dist_neg_neg, hflip] at hh
  simp only [dist_eq_norm] at hh
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (ring_nf)

/-- A finite-dimensional norm is Euclidean if some nonempty open set satisfies
the two finite crossing costs at a common scale for every eight-point configuration. -/
theorem innerProduct_of_local_costs [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    Nonempty (InnerProductSpace ℝ E) :=
  innerProduct_of_placement (placement_of_local_costs hU hne hcost)

/-- A spectral point bounds the finite cost at any eight labelled tensor parties. -/
theorem eightPointCost_of_spectrum {k J : Type*} [Field k] [Fintype J]
    (F : WireTensor.SpectralPoint k J) (label : Fin 8 → J) :
    EightPointCrossingCost (fun i j => F.wireDistance (label i) (label j)) := by
  intro X Y P M hx hy hp hm f
  let term : Crossing.Terminal → J :=
    Sum.elim (fun b => if b then label 1 else label 0) (fun b => if b then label 3 else label 2)
  let cp := fun b : Bool => if b then label 5 else label 4
  let cm := fun b : Bool => if b then label 7 else label 6
  exact Crossing.crossing_spectral_inequality F term cp cm hx hy hp hm f

end NormRigidity

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralSectorQuadratic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euclidean distances of possibly degenerate spectral sectors

Section 4.1 obtains a seminorm on the coordinate plane of a sector. Realizing
the distances on any nonempty open set forces its square to be a positive
semidefinite quadratic form, including when some directions have zero length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

universe u

/-- The separation quotient of a finite-dimensional seminormed space inherits an
inner product if its eight-point distances are realizable by spectral wires. -/
theorem exists_normPreserving_map_of_realizable
    {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (k : Type*) [Field k] (p : Seminorm ℝ E)
    (h : ∀ a : Fin 8 → E,
      WireTensor.RealizableUpToScale k (fun i j => p (a i - a j))) :
    ∃ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℝ Q) (f : E →ₗ[ℝ] Q),
      ∀ x, ‖f x‖ = p x := by
  let : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  let Q := SeparationQuotient E
  let f : E →ₗ[ℝ] Q := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hsur : Function.Surjective f := SeparationQuotient.surjective_mk
  let : FiniteDimensional ℝ Q := FiniteDimensional.of_surjective f hsur
  have hf (x : E) : ‖f x‖ = p x := rfl
  obtain ⟨innerQ⟩ := NormRigidity.innerProduct_of_local_costs (E := Q) isOpen_univ Set.univ_nonempty (by
    intro a _
    choose x hx using fun i => hsur (a i)
    obtain ⟨w⟩ := h x
    refine ⟨w.scale⁻¹, inv_pos.mpr w.scale_pos, ?_⟩
    have hd (i j : Fin 8) : w.scale⁻¹ * dist (a i) (a j) =
        w.spectrum.wireDistance (w.label i) (w.label j) := by
      rw [dist_eq_norm, ← hx i, ← hx j, ← map_sub, hf, w.distances,
        inv_mul_cancel_left₀ w.scale_pos.ne']
    simp only [hd]
    intro X Y P M hX hY hP hM factor
    exact NormRigidity.eightPointCost_of_spectrum w.spectrum w.label hX hY hP hM factor)
  exact ⟨Q, inferInstance, innerQ, f, hf⟩

end WireGeometry

namespace SpectralGeometry

open scoped InnerProductSpace
open WireTensor

private theorem realizePlaneGlobally {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) (f : Fin 8 → ℝ × ℝ) :
    RealizableUpToScale k (fun i j => p (f i - f j)) := by
  obtain ⟨c, r, hr, hmem⟩ := NormRigidity.exists_homothety_mem f hU hne
  have hr' := (h (fun i => c + r • f i) hmem).smul (inv_pos.mpr hr)
  simpa only [add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne'] using hr'

private theorem quadratic_of_normPreserving_map (p : Seminorm ℝ (ℝ × ℝ))
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (f : (ℝ × ℝ) →ₗ[ℝ] Q) (h : ∀ x, ‖f x‖ = p x) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  refine ⟨‖f e₁‖ ^ 2, ‖f e₂‖ ^ 2, 2 * ⟪f e₁, f e₂⟫_ℝ, ?_⟩
  intro x
  have hcoord : x = x.1 • e₁ + x.2 • e₂ := by ext <;> simp [e₁, e₂]
  rw [← h, ← real_inner_self_eq_norm_sq, hcoord, map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (f e₂) (f e₁), e₁, e₂, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The square of the pullback seminorm on the coordinate plane of a spectral
sector is a quadratic form. The topology in the open-set hypothesis is the
usual topology of the coordinate plane. -/
theorem sectorSeminorm_quadratic {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  obtain ⟨Q, qnorm, qinner, f, hf⟩ := WireGeometry.exists_normPreserving_map_of_realizable
    k p (realizePlaneGlobally p hU hne h)
  exact quadratic_of_normPreserving_map p f hf

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SectorSpeeds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directional speeds on an affine sector

In Section 4.1 of *VP and VNP differ over every field*, the sector map takes
affine segments to constant-speed geodesics. The distance per unit step in
a direction is independent of the step length. Fraction transport toward a
point beyond a second interior base point shows that the speed is independent
of the base point as well.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set
open scoped Topology

variable {D : Set (ℝ × ℝ)} {X : Type*} [PseudoMetricSpace X] {H : (ℝ × ℝ) → X}

/-- A sufficiently short positive step from an interior point stays in the domain. -/
theorem exists_positive_step_mem {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hN : (fun t : ℝ ↦ p + t • v) ⁻¹' D ∈ 𝓝 0 := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp hp
  obtain ⟨r, hr, hrD⟩ := exists_Ico_subset_of_mem_nhds hN (exists_gt 0)
  exact ⟨r / 2, by linarith, hrD ⟨by linarith, by linarith⟩⟩

variable (hD : Convex ℝ D) (ht : FractionTransport X)
  (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))

include hH in
private theorem radial_distance_mul {p v : ℝ × ℝ} (hp : p ∈ D) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hy : p + t • v ∈ D) :
    t * dist (H p) (H (p + s • v)) = s * dist (H p) (H (p + t • v)) := by
  have htpos : 0 < t := hs.trans_le hst
  have hr := (hH hp hy (div_nonneg hs.le htpos.le) ((div_le_one htpos).mpr hst)).1
  have heq : (1 - s / t) • p + (s / t) • (p + t • v) = p + s • v := by
    match_scalars <;> field_simp
    all_goals ring
  rw [heq] at hr
  rw [hr]
  field_simp

include hH in
private theorem exists_local_speed {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ a, RadialSpeedAt D H p v a := by
  obtain ⟨r, hr, hrD⟩ := exists_positive_step_mem hp v
  refine ⟨dist (H p) (H (p + r • v)) / r, fun t ht' htv ↦ ?_⟩
  rw [← mul_div_assoc, eq_div_iff hr.ne']
  rcases le_total t r with h | h
  · simpa only [mul_comm (dist _ _) r] using radial_distance_mul hH (interior_subset hp) ht' h hrD
  · simpa only [mul_comm (dist _ _) r] using
      (radial_distance_mul hH (interior_subset hp) hr h htv).symm

include hD ht hH in
private theorem radial_speed_le {p q v : ℝ × ℝ} (hp : p ∈ interior D) (hq : q ∈ interior D)
    {a b : ℝ} (ha : RadialSpeedAt D H p v a) (hb : RadialSpeedAt D H q v b) : b ≤ a := by
  obtain ⟨r, hr, hrv⟩ := exists_positive_step_mem hp v
  obtain ⟨e, he, hze⟩ := exists_positive_step_mem hq (q - p)
  let z := q + e • (q - p)
  let k : ℝ := (1 + e)⁻¹
  have hden : 0 < 1 + e := by linarith
  have hk : 0 < k := inv_pos.mpr hden
  have hk' : k < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqeq : (1 - k) • p + k • z = q := by
    dsimp [z, k]
    match_scalars <;> field_simp
    all_goals ring
  have hveq : (1 - k) • (p + r • v) + k • z = q + ((1 - k) * r) • v := by
    rw [← hqeq]
    module
  have hmem : q + ((1 - k) * r) • v ∈ D := hveq ▸
    hD hrv hze (sub_nonneg.mpr hk'.le) hk.le (by ring)
  have h := ht hk.le hk'.le (hH (interior_subset hp) hze hk.le hk'.le)
    (hH hrv hze hk.le hk'.le)
  rw [hqeq, hveq, dist_self, mul_zero, add_zero, ha r hr hrv,
    hb ((1 - k) * r) (mul_pos (sub_pos.mpr hk') hr) hmem, ← mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr hk') hr)).mp h

include hD ht hH in
/-- A single directional speed applies to all positive steps from all interior
base points, including steps that end on the boundary of the domain. -/
theorem exists_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ speed : (ℝ × ℝ) → ℝ, ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ),
      0 < t → x + t • v ∈ D → dist (H x) (H (x + t • v)) = t * speed v := by
  choose speed hs using fun v ↦ exists_local_speed hH hp v
  refine ⟨speed, fun x hx v t ht' htv ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_local_speed hH hx v
  have heq : b = speed v := le_antisymm (radial_speed_le hD ht hH hp hx (hs v) hb)
    (radial_speed_le hD ht hH hx hp hb (hs v))
  rw [← heq]
  exact hb t ht' htv

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralSectorSeminorm
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The pullback seminorm of a spectral sector

In Section 4.1 the speeds of parallel affine segments agree at every
interior base point. The triangle inequality on a small translated triangle
gives subadditivity of the common speed. Reversing and rescaling small
segments gives absolute homogeneity. Moving endpoints towards an interior
point and taking a one-sided limit extends the distance formula to the
entire convex sector, including its boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X] {D : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → X}

private theorem eventually_interior_step {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ interior D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  exact hlim (isOpen_interior.mem_nhds hp)

private theorem seminorm_of_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D)
    (speed : (ℝ × ℝ) → ℝ)
    (hs : ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ), 0 < t → x + t • v ∈ D →
      dist (H x) (H (x + t • v)) = t * speed v) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), (P : (ℝ × ℝ) → ℝ) = speed := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hadd (v w : ℝ × ℝ) : speed (v + w) ≤ speed v + speed w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((eventually_interior_step hp v).and
      (eventually_interior_step hp (v + w)))).exists
    have hpath : p + t • v + t • w = p + t • (v + w) := by module
    have hw := hs (p + t • v) hv w t ht (hpath ▸ interior_subset hvw)
    rw [hpath] at hw
    have htri := dist_triangle (H p) (H (p + t • v)) (H (p + t • (v + w)))
    rw [hs p hp v t ht (interior_subset hv), hw,
      hs p hp (v + w) t ht (interior_subset hvw), ← mul_add] at htri
    exact (mul_le_mul_iff_right₀ ht).mp htri
  have hzero : speed 0 = 0 := by
    have hz := hs p hp 0 1 zero_lt_one (by simpa using interior_subset hp)
    simpa using hz.symm
  have hsmul (r : ℝ) (v : ℝ × ℝ) : speed (r • v) = ‖r‖ * speed v := by
    obtain ⟨t, ht, hv⟩ := (hpos.and (eventually_interior_step hp (r • v))).exists
    have hbase := hs p hp (r • v) t ht (interior_subset hv)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hend : p + t • (r • v) + (-(t * r)) • v = p := by module
      have he := hs (p + t • (r • v)) hv v (-(t * r)) (neg_pos.mpr (mul_neg_of_pos_of_neg ht hr))
        (by rw [hend]; exact interior_subset hp)
      rw [hend, dist_comm, hbase] at he
      rw [Real.norm_eq_abs, abs_of_neg hr]
      apply mul_left_cancel₀ ht.ne'
      linarith only [he]
    · simp [hzero]
    · have he := hs p hp v (t * r) (mul_pos ht hr) (by simpa [mul_smul] using interior_subset hv)
      rw [mul_smul, hbase, mul_assoc] at he
      rw [Real.norm_eq_abs, abs_of_pos hr]
      exact mul_left_cancel₀ ht.ne' he
  exact ⟨Seminorm.of speed hadd hsmul, rfl⟩

private theorem sector_distance_boundary (hD : Convex ℝ D)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) (P : Seminorm ℝ (ℝ × ℝ))
    (hi : ∀ x ∈ interior D, ∀ y ∈ D, dist (H x) (H y) = P (y - x))
    {x y : ℝ × ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dist (H x) (H y) = P (y - x) := by
  let f (t : ℝ) := dist (dist (H x) (H y)) ((1 - t) * P (y - x))
  let g (t : ℝ) := t * (dist (H x) (H p) + dist (H y) (H p))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    have htpos : 0 < t := ht
    have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
    let u := (1 - t) • x + t • p
    let v := (1 - t) • y + t • p
    have hu : u ∈ interior D := hD.combo_self_interior_mem_interior hx hp hs htpos (by ring)
    have hv : v ∈ interior D := hD.combo_self_interior_mem_interior hy hp hs htpos (by ring)
    have hd := hi u hu v (interior_subset hv)
    have hsub : v - u = (1 - t) • (y - x) := by dsimp [v, u]; module
    rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs] at hd
    have hxu : dist (H x) (H u) = t * dist (H x) (H p) :=
      (hH hx (interior_subset hp) htpos.le ht'.le).1
    have hyv : dist (H y) (H v) = t * dist (H y) (H p) :=
      (hH hy (interior_subset hp) htpos.le ht'.le).1
    simpa only [f, g, hd, hxu, hyv, mul_add] using dist_dist_dist_le (H x) (H y) (H u) (H v)
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have hcg : Continuous g := by dsimp [g]; fun_prop
  have h0 := le_of_tendsto_of_tendsto hcf.continuousWithinAt.tendsto hcg.continuousWithinAt.tendsto he
  exact dist_le_zero.mp (by simpa [f, g] using h0)

/-- The pullback distances of an affine geodesic parametrization on a convex
sector with nonempty interior are given by a single seminorm on the plane.
The conclusion includes pairs of boundary points. -/
theorem exists_sector_seminorm (hD : Convex ℝ D) (htr : FractionTransport X)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), ∀ x ∈ D, ∀ y ∈ D, dist (H x) (H y) = P (y - x) := by
  obtain ⟨speed, hs⟩ := exists_sector_speed hD htr hH hp
  obtain ⟨P, hP⟩ := seminorm_of_sector_speed hp speed hs
  have hi (x : ℝ × ℝ) (hx : x ∈ interior D) (y : ℝ × ℝ) (hy : y ∈ D) :
      dist (H x) (H y) = P (y - x) := by
    have hv := hs x hx (y - x) 1 zero_lt_one (by simpa using hy)
    simpa [← hP] using hv
  exact ⟨P, fun _ hx _ hy ↦ sector_distance_boundary hD hH hp P hi hx hy⟩

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralSectorDistance
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euclidean coordinates on a spectral sector

The pullback seminorm from Section 4.1 has a quadratic square on the coordinate
plane. Its three coefficients are determined by the two unit axis lengths and
the length of the chord between their endpoints. The calculation includes
boundary points and degenerate sectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

private theorem sectorDomain_interior {S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    ((1/4, 1/4) : ℝ × ℝ) ∈ interior (sectorDomain S) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
       (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hsub : U ⊆ sectorDomain S := by
    intro p hp
    have hr₀ : 0 ≤ p.1 + p.2 := add_nonneg hp.1.le hp.2.1.le
    have hr₁ : p.1 + p.2 ≤ 1 := hp.2.2.le
    refine ⟨hp.1.le, hp.2.1.le, ?_⟩
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using
      hS h0 h1 (sub_nonneg.mpr hr₁) hr₀ (show 1-(p.1+p.2)+(p.1+p.2)=1 by ring)
  apply interior_maximal hsub hopen
  change 0 < (1/4 : ℝ) ∧ 0 < (1/4 : ℝ) ∧ (1/4 : ℝ) + 1/4 < 1
  norm_num

private theorem dist_congr_zero {X : Type*} [PseudoMetricSpace X] {x y x' y' : X}
    (hx : dist x x' = 0) (hy : dist y y' = 0) : dist x y = dist x' y' := by
  rw [dist_comm x y, PseudoMetricSpace.dist_eq_of_dist_zero y hx, dist_comm y x',
    PseudoMetricSpace.dist_eq_of_dist_zero x' hy]

/-- The sector of two rays or segments with a linear equal-parameter distance
has exactly the Euclidean squared distances determined by its three side lengths. -/
theorem sectorPoint_dist_sq {X : Type*} [PseudoMetricSpace X]
    (k : Type*) [Field k] (hf : HasFractions X) (hT : FractionTransport X)
    (hX : RealizableConfigurations k X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r-s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r-s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S) :
    dist (sectorPoint hf a b p) (sectorPoint hf a b q)^2 =
      (p.1-q.1)^2*A^2 + (p.2-q.2)^2*B^2 + (p.1-q.1)*(p.2-q.2)*(A^2+B^2-c^2) := by
  let H := sectorPoint hf a b
  let D := sectorDomain S
  have hbase := sectorDomain_interior hS h0 h1
  obtain ⟨P, hP⟩ := exists_sector_seminorm (H := H) (sectorDomain_convex hS) hT
    (fun {x y} hx hy {t} ht ht' => sectorPoint_atFraction hf hT hS ha hb hc hx hy ht ht') hbase
  have hr (f : Fin 8 → ℝ × ℝ) (hf' : ∀ i, f i ∈ interior D) :
      WireTensor.RealizableUpToScale k (fun i j => P (f i - f j)) := by
    have hdist (i j : Fin 8) : dist (H (f i)) (H (f j)) = P (f i - f j) :=
      (dist_comm _ _).trans (hP _ (interior_subset (hf' j)) _ (interior_subset (hf' i)))
    simpa only [hdist] using hX 8 (fun i => H (f i))
  obtain ⟨L, W, C, hquad⟩ :=
    SpectralGeometry.sectorSeminorm_quadratic P isOpen_interior ⟨_, hbase⟩ hr
  have hdist (s t : ℝ × ℝ) (hs : s ∈ D) (ht : t ∈ D) :
      dist (H s) (H t)^2 = (s.1-t.1)^2*L + (s.2-t.2)^2*W + (s.1-t.1)*(s.2-t.2)*C := by
    rw [dist_comm, hP t ht s hs, hquad]
    rfl
  have ho : (0, 0) ∈ D := ⟨le_rfl, le_rfl, by simpa using h0⟩
  have he : (1, 0) ∈ D := ⟨zero_le_one, le_rfl, by simpa using h1⟩
  have hg : (0, 1) ∈ D := ⟨le_rfl, zero_le_one, by simpa using h1⟩
  obtain ⟨ho₁, ho₂⟩ := sectorPoint_boundary_distances hf a b hc ho
  obtain ⟨he₁, _⟩ := sectorPoint_boundary_distances hf a b hc he
  obtain ⟨_, hg₂⟩ := sectorPoint_boundary_distances hf a b hc hg
  have o₁ : dist (H (0,0)) (a 0) = 0 := by simpa [H, dist_comm] using ho₁
  have o₂ : dist (H (0,0)) (b 0) = 0 := by simpa [H] using ho₂
  have e₁ : dist (H (1,0)) (a 1) = 0 := by simpa [H, dist_comm] using he₁
  have g₂ : dist (H (0,1)) (b 1) = 0 := by simpa [H] using hg₂
  have hL := hdist _ _ ho he
  rw [dist_congr_zero o₁ e₁, ha 0 h0 1 h1] at hL
  norm_num at hL
  have hW := hdist _ _ ho hg
  rw [dist_congr_zero o₂ g₂, hb 0 h0 1 h1] at hW
  norm_num at hW
  have hC := hdist _ _ he hg
  rw [dist_congr_zero e₁ g₂, hc 1 h1] at hC
  norm_num at hC
  have heq : C = A^2+B^2-c^2 := by linarith only [hC, hL, hW]
  rw [← hL, ← hW, heq] at hdist
  exact hdist p q hp hq

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TangentRatio
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The radial slope and its equality case

The proof of Lemma 4.1 of *VP and VNP differ over every field* compares
the endpoint distance with the right limit of the equal-parameter ratios.
Equality forces the original segments to have the same equal-parameter
distances as their tangent rays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {o x y : X}

theorem radialSlope_nonneg (a : RadialSegment o x) (b : RadialSegment o y) : 0 ≤ radialSlope a b := by
  refine le_csInf ((nonempty_Ioc.mpr (zero_lt_one : (0 : ℝ) < 1)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg dist_nonneg ht.1.le

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralCurvature
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The squared midpoint inequality for wire metric spaces

Section 4.1 rescales the three segments from a midpoint to the three
marked vertices. In each tangent sector the distance from the first ray at
time `t` to the second ray at time one obeys a Euclidean quadratic law.
The triangle inequality between the opposite rays at arbitrary `t` forces
the comparison at the original midpoint. Saturation forces each original
sector to have its Euclidean distances at every parameter.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable (k : Type*) [Field k] {X : Type*} [MetricSpace X] {o x y z : X}

private theorem tangentRay_vertex_sq (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (a : RadialSegment o x) (c : RadialSegment o z) (t : ℝ) (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay c 1) ^ 2 =
      t ^ 2 * dist o x ^ 2 + dist o z ^ 2 +
        t * (radialSlope a c ^ 2 - dist o x ^ 2 - dist o z ^ 2) := by
  let f := tangent_hasFractions hf o
  let A := tangentRay a
  let C := tangentRay c
  have hc (r : ℝ) (hr : r ∈ Ici 0) : dist (A r) (C r) = radialSlope a c * r :=
    tangentRay_cross hT a c hr
  have haxis₁ := sectorPoint_axis_left f A C hc ht (show t ∈ Ici 0 from ht)
  have haxis₂ := sectorPoint_axis_right f A C hc (r := 1) zero_le_one (by norm_num : (1 : ℝ) ∈ Ici 0)
  let p : ℝ × ℝ := (t, 0)
  let q : ℝ × ℝ := (0, 1)
  have hp : p ∈ sectorDomain (Ici 0) := ⟨ht, le_rfl, by simpa [p] using ht⟩
  have hq : q ∈ sectorDomain (Ici 0) := ⟨le_rfl, zero_le_one, by norm_num [q]⟩
  have hsq := sectorPoint_dist_sq k f hTT (tangent_realizableConfigurations hr o)
    (convex_Ici _) (by norm_num : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 : ℝ) ∈ Ici 0)
    (fun _ hr _ hs ↦ tangentRay_speed a hr hs) (fun _ hr _ hs ↦ tangentRay_speed c hr hs)
    hc hp hq
  have heq : dist (A t) (C 1) = dist (sectorPoint f A C p) (sectorPoint f A C q) := calc
    dist (A t) (C 1) = dist (C 1) (A t) := dist_comm _ _
    _ = dist (C 1) (sectorPoint f A C p) := PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₁
    _ = dist (sectorPoint f A C p) (C 1) := dist_comm _ _
    _ = _ := (PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₂).symm
  change dist (A t) (C 1) ^ 2 = _
  rw [heq, hsq]
  dsimp only [p,q]
  ring

private theorem opposite_slopes (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) :
    2 * (dist o x ^ 2 + dist o z ^ 2) ≤ radialSlope a c ^ 2 + radialSlope b c ^ 2 := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hy : dist o y = dist o x := by linarith only [hx, ho.2]
  apply opposite_ray_quadratic_bound dist_nonneg
    (fun t ↦ dist (tangentRay a t) (tangentRay c 1)) (fun t ↦ dist (tangentRay b t) (tangentRay c 1))
  · intro t ht
    rw [← tangentRay_opposite hT ho a b ht, dist_comm (tangentRay b t) (tangentRay c 1)]
    exact dist_triangle _ _ _
  · exact tangentRay_vertex_sq k hf hT hTT hr a c
  · intro t ht
    simpa only [hy] using tangentRay_vertex_sq k hf hT hTT hr b c t ht

/-- Lemma 4.1's inequality when the segment transport inequalities (2.2)
are given in the space and its rescaling at the marked midpoint. -/
theorem squared_midpoint_of_transport (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (z : X) :
    2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  obtain ⟨a⟩ := exists_radialSegment hf hT o x
  obtain ⟨b⟩ := exists_radialSegment hf hT o y
  obtain ⟨c⟩ := exists_radialSegment hf hT o z
  have h := opposite_slopes k hf hT hTT hr ho a b c
  have h₁ := (sq_le_sq₀ (radialSlope_nonneg a c) dist_nonneg).mpr (radialSlope_le_dist a c)
  have h₂ := (sq_le_sq₀ (radialSlope_nonneg b c) dist_nonneg).mpr (radialSlope_le_dist b c)
  have hx := ho.1
  rw [dist_comm x o] at hx
  rw [dist_comm z x, dist_comm z y, dist_comm z o]
  rw [hx] at h
  linarith only [h, h₁, h₂]

/-- Equation (4.2) from spectral configurations, using the six-point wire
transport law of Lemma 2.2. No completeness assumption on the target is needed. -/
theorem hasCATZeroSegments_of_wire_transport
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : WireTensor.SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hf : HasFractions X) (hr : RealizableConfigurations k X) :
    SpectralGeometry.HasCATZeroSegments X := by
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hr
  apply hasCATZeroSegments_of_midpoint hf hT
  intro x y z o ho
  exact squared_midpoint_of_transport k hf hT
    (fractionTransport_of_realizable hwire (tangent_realizableConfigurations hr o)) hr ho z

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireCATZero
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# CAT(0) completion and the six-party wire inequality

Combining Corollary 2.5, the shifted crossing rigidity, and the squared
midpoint comparison yields a complete CAT(0) target for each spectral point.
The completion still has finite configurations realized by spectral points
over the same coefficient field. Lemma 6.2 then applies to its six wire parties.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor SpectralGeometry

/-- Every geodesic space with finite configurations realized by wire metrics
satisfies the CAT(0) squared-distance comparison (4.2). -/
theorem hasCATZeroSegments_of_realizable (k : Type*) [Field k] {X : Type*} [MetricSpace X]
    (hf : HasFractions X) (hr : RealizableConfigurations k X) : HasCATZeroSegments X :=
  hasCATZeroSegments_of_wire_transport k (fun _ _ _ G ↦ G.fractionTransport) hf hr

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Cloud
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One-cloud amplification in characteristic zero -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireGeometry VPVNP.Grassmann VPVNP.SpectralGeometry

private theorem arc_bound {o D : ℕ} (hD : 0 < D) (G : RegularArcGraph (Fin (2^o)) D)
    {X : Type*} [PseudoMetricSpace X] {β : ℝ}
    (hb : HasPoincareBound X (normalizeArcs G.multiplicity D) β)
    (place : Fin (2^o) → X) :
    (D:ℝ)*(∑ u, ∑ v, dist (place u) (place v)^2) ≤
      β*(2:ℝ)^o * ∑ u, ∑ k : Fin D, dist (place u) (place (G.reverse (u,k)).1)^2 := by
  have cost := G.sum_cost (fun i j => dist (place i) (place j)^2)
  rw [Fintype.sum_prod_type] at cost
  have energy : walkEnergy (normalizeArcs G.multiplicity D) place =
      (∑ u, ∑ k : Fin D, dist (place u) (place (G.reverse (u,k)).1)^2) / D := by
    rw [cost]
    simp only [walkEnergy, normalizeArcs, Finset.sum_div, div_mul_eq_mul_div]
    congr 1
    funext i
    congr 1
    funext j
    rw [dist_comm]
  have bound := hb place
  rw [energy,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at bound
  have pos : (0:ℝ) < D := by exact_mod_cast hD
  field_simp at bound
  nlinarith only [bound]

/-- If one dyadic cloud obeyed a uniform Poincaré bound at the amplification
scale, its iterates would witness Port. A scalar Poincaré bound suffices to
ensure that the doubled graphs are connected. -/
theorem exists_bad_placement (price : PriceZero) {s e n : ℕ} (hs : 0 < s) (hn : 0 < n)
    (H : Matrix (Fin (2^s)) (Fin (2^s)) ℕ) (symm : ∀ i j, H i j = H j i)
    (rows : ∀ i, ∑ j, H i j = 2^e) {β : ℝ} (hβ : 1 ≤ β)
    (time : 1776 * β ≤ 2*(n:ℝ)) (divides : (2*n)*(2*(2*2^e))^(2*n) ∣ 2^s)
    (scalar : HasPoincareBound ℝ (normalizeArcs H (2^e)) β) :
    ∃ X : SpectralTarget, ∃ place : Fin (2^s) → X.carrier,
      β * walkEnergy (normalizeArcs H (2^e)) place <
      (∑ i, ∑ j, dist (place i) (place j)^2) / Fintype.card (Fin (2^s)) := by
  classical
  by_contra! bound
  apply price
  let Y := SpectralTarget.carrier
  have allCAT (a : SpectralTarget) : HasCATZeroSegments (Y a) :=
    hasCATZeroSegments_of_realizable _ a.fractions a.realizable
  have allBounds (a : Option SpectralTarget) :
      HasPoincareBound (withRealLine Y a) (normalizeArcs H (2^e)) β := by
    cases a with
    | none => exact fun x => scalar (fun i => (x i).down)
    | some a => exact bound a
  refine ⟨2^(e+2),6+12*(444*β),by positivity,by linarith,fun minimum => ?_⟩
  obtain ⟨o,ho,G,gs,gl,gr,reach,hG⟩ := exists_expander_orders (withRealLine Y)
    hs hn H symm rows hβ time divides (withRealLine_hasCATZeroSegments Y allCAT)
    allBounds none (fun a => ULift.up a) (fun _ _ => rfl) minimum
  obtain ⟨graph,mult⟩ := exists_regularArcGraph G gs gr gl
  refine ⟨o,ho,graph,?_,?_⟩
  · simpa only [mult] using reach
  · intro X metric complete fractions realizable place
    let : Nonempty X := ⟨place 0⟩
    let a : SpectralTarget := ⟨X,fractions,realizable⟩
    apply arc_bound (by positivity) graph
    rw [show graph.multiplicity = G from funext fun i => funext (mult i)]
    exact hG (some a)

/-- The dyadic cloud and walk parameters can be chosen at a logarithmic
scale in the order, uniformly in the input graph at fixed degree. -/
theorem exists_logarithmic_placement (price : PriceZero) (s e : ℕ) (large : 10000*(e+3) ≤ s)
    (H : Matrix (Fin (2^s)) (Fin (2^s)) ℕ) (symm : ∀ i j, H i j = H j i)
    (rows : ∀ i, ∑ j, H i j = 2^e)
    (scalar : HasPoincareBound ℝ (normalizeArcs H (2^e)) ((s:ℝ)/(10000*(e+3)))) :
    ∃ X : SpectralTarget, ∃ place : Fin (2^s) → X.carrier,
      ((s:ℝ)/(10000*(e+3))) * walkEnergy (normalizeArcs H (2^e)) place <
      (∑ i, ∑ j, dist (place i) (place j)^2) / Fintype.card (Fin (2^s)) := by
  let q := s / (2*(e+3))
  let n := 2^q.log2
  have denom : 0 < 2*(e+3) := by omega
  have qp : 0 < q := Nat.div_pos (by omega) denom
  have below : n ≤ q := Nat.log2_self_le qp.ne'
  have above : q < 2*n := by simpa [n,pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n := q)
  have fits : (2*n)*(e+3) ≤ s := by
    calc
      _ ≤ q*(2*(e+3)) := by nlinarith only [Nat.mul_le_mul_right (2*(e+3)) below]
      _ ≤ _ := Nat.div_mul_le_self ..
  have cover : s < 4*n*(e+3) := by
    apply (Nat.div_lt_iff_lt_mul denom).mp (show s/(2*(e+3)) < 2*n from above) |>.trans_le
    exact le_of_eq (by ring)
  have fitsPow : (2*n)*(2*(2*2^e))^(2*n) ∣ 2^s := by
    have val : 2*(2*2^e) = 2^(e+2) := by ring
    rw [val,← pow_mul,show 2*n = 2^(q.log2+1) by simp [n,pow_succ,Nat.mul_comm],
      ← pow_add]
    apply pow_dvd_pow
    have limit : q.log2+1 ≤ 2*n := by dsimp [n]; have := Nat.lt_two_pow_self (n := q.log2); omega
    nlinarith only [fits,limit,show 2^(q.log2+1) = 2*n by simp [n,pow_succ,Nat.mul_comm]]
  apply exists_bad_placement price (by omega : 0 < s) (by positivity : 0 < n) H symm rows
    _ _ fitsPow scalar
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast large
  · have cov : (s:ℝ) < 4*n*(e+3) := by exact_mod_cast cover
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Geometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wire costs and the central advice source -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor VPVNP.SpectralGeometry

/-- Averaging the CAT(0) variance inequality at a second independent draw. -/
theorem exists_center_half_energy {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    [CompleteSpace X] [Nonempty X] (segments : HasCATZeroSegments X)
    (mass : I → ℝ) (points : I → X) (nonneg : ∀ i, 0 ≤ mass i)
    (total : ∑ i, mass i = 1) :
    ∃ center : X, 2 * weightedSquaredDistance mass points center ≤
      ∑ j, mass j * weightedSquaredDistance mass points (points j) := by
  obtain ⟨center, variance⟩ := exists_barycenter_variance segments mass points nonneg total
  refine ⟨center, ?_⟩
  have bound := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (variance (points j)) (nonneg j)
  simp_rw [mul_add, dist_comm center] at bound
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul] at bound
  simpa only [two_mul, weightedSquaredDistance] using bound

/-- The scalar variance estimate for distances to the center controls any
nonnegative advice weights, without requiring independence of their locations. -/
theorem central_cost {V : Type*} [Fintype V] (h radius : V → ℝ) (mean err : ℝ)
    (hn : ∀ v, 0 ≤ h v) (hm : mean ≤ 1 / Real.sqrt 2)
    (variance : ∑ v, (radius v - mean)^2 ≤ err) :
    ∑ v, h v * radius v ≤ (∑ v, h v) / Real.sqrt 2 +
      Real.sqrt (∑ v, (h v)^2) * Real.sqrt err := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ h (fun v => radius v - mean)
  simp_rw [mul_sub] at cs
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at cs
  have mu := mul_le_mul_of_nonneg_left hm (Finset.sum_nonneg (s := Finset.univ) fun v _ => hn v)
  have dev := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt variance)
    (Real.sqrt_nonneg (∑ v, (h v)^2))
  rw [mul_one_div] at mu
  linarith

private theorem sum_on_list {I V : Type*} [Fintype I] [Fintype V]
    (sites : I ↪ V) (cost : V → ℝ) (nonneg : ∀ v, 0 ≤ cost v) :
    ∑ i, cost (sites i) ≤ ∑ v, cost v := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => nonneg v)

/-- Restrict scalar variance estimates to independent uniform draws from two
terminal lists. Each list can contain every vertex from the other list.
Only one factor of P/N is lost on division by the number of terminal pairs. -/
theorem terminal_pair_deviation {V : Type*} [Fintype V] {N : ℕ} (left right : Fin N ↪ V)
    (d : V → V → ℝ) (g : V → ℝ) (μ err : ℝ)
    (columns : ∀ t, ∑ v, (d v t-g t)^2 ≤ err)
    (means : ∑ t, (g t-μ)^2 ≤ err) :
    (∑ j, ∑ i, (d (left i) (right j)-1)^2) ≤
      6*N*err + 3*(N:ℝ)^2*(μ-1)^2 := by
  have row (j : Fin N) : ∑ i, (d (left i) (right j)-g (right j))^2 ≤ err :=
    (sum_on_list left _ (fun _ => sq_nonneg _)).trans (columns (right j))
  have between : ∑ j, (g (right j)-μ)^2 ≤ err :=
    (sum_on_list right _ (fun _ => sq_nonneg _)).trans means
  have triple (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have each (j : Fin N) : (∑ i, (d (left i) (right j)-1)^2) ≤
      3*(err+N*(g (right j)-μ)^2+N*(μ-1)^2) := by
    have point (i : Fin N) := triple (d (left i) (right j)-g (right j)) (g (right j)-μ) (μ-1)
    simp only [sub_add_sub_cancel] at point
    have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at sum
    linarith [row j]
  have all := Finset.sum_le_sum (s := Finset.univ) fun j _ => each j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at all
  nlinarith only [all,mul_le_mul_of_nonneg_left between (Nat.cast_nonneg N)]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Scalar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A scalar expander on a padded dyadic vertex set -/

namespace OAI.Computability.MultitapeWeakETH

open MetricKMedian.PCP Finset
open scoped BigOperators

/-- A half-contraction on mean-zero real functions yields a scalar Poincaré
constant of two, for ordered independent pairs and uniform directed ports. -/
theorem scalar_poincare {V D : Type} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    (G : PortGraph V D) (contract : G.Contracts (1/2)) (f : V → ℝ) :
    (𝔼 v, 𝔼 w, (f v-f w)^2) ≤ 2 * (𝔼 v, 𝔼 d, (f v - f (G.step v d))^2) := by
  let g (v : V) := f v - 𝔼 w, f w
  have zero : (𝔼 v, g v) = 0 := by simp [g,expect_sub_distrib]
  have point (v w : V) : (f v-f w)^2 = g v^2 + g w^2 - 2 * (g v * g w) := by
    dsimp [g] <;> ring
  have pairs : (𝔼 v, 𝔼 w, (f v-f w)^2) = 2 * energy g := by
    simp_rw [point,expect_sub_distrib,expect_add_distrib,← mul_expect]
    simp [zero,energy,two_mul]
  have arcs : (𝔼 v, 𝔼 d, (f v - f (G.step v d))^2) =
      2 * energy g - 2 * pairing g (G.adjacency g) := by
    simp_rw [point,expect_sub_distrib,expect_add_distrib,← mul_expect]
    simp only [Fintype.expect_const]
    change ((𝔼 v, g v^2) + (𝔼 v, G.adjacency (fun w => g w^2) v)) - _ = _
    rw [G.adjacency_mean]
    simp only [energy,two_mul,pairing,PortGraph.adjacency]
  have CS := pairing_le_l2 g (G.adjacency g)
  have half := G.l2_contracts (by norm_num : (0:ℝ) ≤ 1/2) contract g zero
  rw [pairs,arcs]
  nlinarith only [CS,mul_le_mul_of_nonneg_left half (l2_nonneg g),l2_sq g]

/-- The existing zigzag family can pad an arbitrary positive order to a
power of two at most a fixed constant times that order. Degree is fixed. -/
theorem padded_scalar_expander (n : ℕ) :
    let k := ExpanderFamily.level n
    let V := ExpanderFamily.Vertex k
    n+1 ≤ Fintype.card V ∧ Fintype.card V ≤ 2^176*(n+1) ∧
      Fintype.card V = 2^(176*k) ∧ Fintype.card ExpanderFamily.Degree = 2^88 ∧
      ∀ f : V → ℝ, (𝔼 v, 𝔼 w, (f v-f w)^2) ≤
        2 * (𝔼 v, 𝔼 d, (f v - f ((ExpanderFamily.graph k).step v d))^2) := by
  dsimp only
  have growth : ExpanderFamily.growth = 2^176 := by
    unfold ExpanderFamily.growth
    rw [← pow_mul]
  refine ⟨ExpanderFamily.padding_lower n,by simpa only [← growth] using ExpanderFamily.padding_upper n,
    by rw [ExpanderFamily.card_vertex,growth,pow_mul],?_,?_⟩
  · change Fintype.card (Fin (2^44) × Fin (2^44)) = 2^88
    rw [Fintype.card_prod,Fintype.card_fin,← pow_add]
  · exact scalar_poincare _ (ExpanderFamily.graph_contracts _)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Overlay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Superimposing a scalar expander on the supply graph -/

namespace OAI.Computability.MultitapeWeakETH

open MetricKMedian.PCP VPVNP.SpectralGeometry
open scoped BigOperators

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V]

theorem ports_sum (G : PortGraph V D) (v : V) : ∑ w, ports G v w = Fintype.card D := by
  classical
  simpa [ports] using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset D))
    (t := (Finset.univ : Finset V)) (f := G.step v) (fun _ _ => Finset.mem_univ _)).symm

omit [Fintype V] in
theorem ports_symm (G : PortGraph V D) (v w : V) : ports G v w = ports G w v := by
  classical
  have back (a b : V) (d : D) (h : G.step a d = b) : G.rotate (b,G.back a d) = (a,d) := by
    subst b
    exact G.involutive (a,d)
  apply Finset.card_nbij' (G.back v) (G.back w)
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.fst (back v w d (Finset.mem_filter.mp hd).2)⟩
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.fst (back w v d (Finset.mem_filter.mp hd).2)⟩
  · intro d hd
    exact congrArg Prod.snd (back v w d (Finset.mem_filter.mp hd).2)
  · intro d hd
    exact congrArg Prod.snd (back w v d (Finset.mem_filter.mp hd).2)

private theorem ports_cost (G : PortGraph V D) (cost : V → V → ℝ) (v : V) :
    ∑ w, (ports G v w : ℝ)*cost v w = ∑ d, cost v (G.step v d) := by
  classical
  have term (w : V) : (ports G v w : ℝ)*cost v w =
      ∑ d, if G.step v d = w then cost v w else 0 := by
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,ports]
  simp_rw [term]
  rw [Finset.sum_comm]
  simp

/-- A fixed-degree scalar subgraph gives a Poincaré inequality for every
regular superposition, including multiplicities and diagonal arcs. -/
theorem poincare_overlay [Nonempty V] [Nonempty D] (G : PortGraph V D) (contract : G.Contracts (1/2))
    (H : Matrix V V ℕ) {degree : ℕ} (positive : 0 < degree)
    (contains : ∀ v w, ports G v w ≤ H v w) :
    HasPoincareBound ℝ (normalizeArcs H degree) (2*degree/Fintype.card D) := by
  intro f
  let cost (v w : V) := (f v-f w)^2
  have point (v w : V) : dist (f v) (f w)^2 = cost v w := by simp [cost,Real.dist_eq]
  have base := scalar_poincare G contract f
  change (𝔼 v, 𝔼 w, cost v w) ≤ 2*(𝔼 v, 𝔼 d, cost v (G.step v d)) at base
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div] at base
  have posV : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have posD : (0:ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have posH : (0:ℝ) < degree := Nat.cast_pos.mpr positive
  have leCost : (∑ v, ∑ d, cost v (G.step v d)) ≤ ∑ v, ∑ w, (H v w : ℝ)*cost v w := by
    simp_rw [← ports_cost G cost]
    exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast contains v w) (sq_nonneg _)
  have energy : walkEnergy (normalizeArcs H degree) f = (∑ v, ∑ w, (H v w : ℝ)*cost v w)/degree := by
    simp only [walkEnergy,normalizeArcs,Finset.sum_div,div_mul_eq_mul_div]
    congr 1
    funext v
    congr 1
    funext w
    rw [dist_comm,point]
  simp only [point,energy]
  field_simp at base ⊢
  nlinarith only [base,mul_le_mul_of_nonneg_right leCost posV.le]

theorem withLoops_regular (H : Matrix V V ℕ) (degree : ℕ) (bound : ∀ v, ∑ w, H v w ≤ degree)
    (symm : ∀ v w, H v w = H w v) :
    (∀ v w, withLoops H degree v w = withLoops H degree w v) ∧
    (∀ v, ∑ w, withLoops H degree v w = degree) ∧
    (∀ v w, H v w ≤ withLoops H degree v w) := by
  constructor
  · intro v w
    by_cases eq : w = v
    · subst w; rfl
    · simp [withLoops,eq,Ne.symm eq,symm v w]
  constructor
  · intro v
    simp [withLoops,Finset.sum_add_distrib,Nat.add_sub_of_le (bound v)]
  · intro v w
    exact Nat.le_add_right _ _

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Placement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single placement controlling supply and all scalar tests -/

namespace OAI.Computability.MultitapeWeakETH

open MetricKMedian.PCP VPVNP.SpectralGeometry

/-- Given the dyadic padding used by the zigzag family, a bounded-degree
supply matrix can be augmented and regularized. Both the low edge energy
and the scalar variance estimates hold for one placement. -/
theorem common_placement (price : PriceZero) (k e : ℕ)
    (large : 10000*(e+3) ≤ 176*k)
    (gap : 2*(2:ℝ)^e/(2:ℝ)^88 ≤ (176*k:ℕ)/(10000*((e:ℝ)+3)))
    (N : Matrix (Fin (2^(176*k))) (Fin (2^(176*k))) ℕ) (symm : ∀ i j, N i j = N j i)
    (degree : ∀ i, (∑ j, N i j) + 2^88 ≤ 2^e) :
    ∃ H : Matrix (Fin (2^(176*k))) (Fin (2^(176*k))) ℕ,
      (∀ i j, N i j ≤ H i j) ∧
      HasPoincareBound ℝ (normalizeArcs H (2^e)) (2*(2:ℝ)^e/(2:ℝ)^88) ∧
      ∃ X : SpectralTarget, ∃ p : Fin (2^(176*k)) → X.carrier,
        ((176*k:ℕ)/(10000*((e:ℝ)+3))) * walkEnergy (normalizeArcs H (2^e)) p <
          (∑ i, ∑ j, dist (p i) (p j)^2) / Fintype.card (Fin (2^(176*k))) := by
  classical
  have growth : ExpanderFamily.growth = 2^176 := by unfold ExpanderFamily.growth; rw [← pow_mul]
  have card : Fintype.card (ExpanderFamily.Vertex k) = Fintype.card (Fin (2^(176*k))) := by
    rw [ExpanderFamily.card_vertex,growth,Fintype.card_fin,pow_mul]
  let G := (ExpanderFamily.graph k).relabel (Fintype.equivOfCardEq card) (Equiv.refl _)
  have contraction : G.Contracts (1/2) :=
    (ExpanderFamily.graph k).relabel_contracts _ _ (ExpanderFamily.graph_contracts k)
  have cardD : Fintype.card ExpanderFamily.Degree = 2^88 := by
    change Fintype.card (Fin (2^44) × Fin (2^44)) = 2^88
    rw [Fintype.card_prod,Fintype.card_fin,← pow_add]
  let combined i j := N i j + ports G i j
  have sumBound (i) : (∑ j, combined i j) ≤ 2^e := by
    simpa only [combined,Finset.sum_add_distrib,ports_sum,cardD] using degree i
  have sym (i j) : combined i j = combined j i := by
    simp only [combined,symm i j,ports_symm G i j]
  let H := withLoops combined (2^e)
  obtain ⟨hs,rows,inc⟩ := withLoops_regular combined (2^e) sumBound sym
  have scalar : HasPoincareBound ℝ (normalizeArcs H (2^e)) (2*(2:ℝ)^e/(2:ℝ)^88) := by
    have h := poincare_overlay G contraction H (show 0 < 2^e by positivity)
      (fun i j => (Nat.le_add_left _ _).trans (inc i j))
    simpa only [cardD,Nat.cast_pow,Nat.cast_ofNat] using h
  refine ⟨H,fun i j => (Nat.le_add_right _ _).trans (inc i j),scalar,?_⟩
  apply exists_logarithmic_placement price (176*k) e large H hs rows
  intro f
  exact (scalar f).trans (mul_le_mul_of_nonneg_right gap
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)))

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Concentration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concentration of pairwise distances in the common placement -/

namespace OAI.Computability.MultitapeWeakETH

open Finset MetricKMedian.PCP VPVNP.SpectralGeometry
open scoped BigOperators

variable {V X : Type} [Fintype V] [Nonempty V] [MetricSpace X]

theorem scalar_variance [DecidableEq V] (A : Matrix V V ℝ) (nonnegative : ∀ i j, 0 ≤ A i j)
    {C : ℝ} (hC : 0 ≤ C) (scalar : HasPoincareBound ℝ A C)
    (p : V → X) (f : V → ℝ) (lip : ∀ i j, |f i - f j| ≤ dist (p i) (p j)) :
    ∑ v, (f v - 𝔼 w, f w)^2 ≤ C * walkEnergy A p := by
  have centered (v) : (f v - 𝔼 w, f w)^2 ≤ 𝔼 w, (f v-f w)^2 := by
    simpa only [energy,expect_sub_distrib,Fintype.expect_const] using
      mean_sq_le_energy (fun w => f v-f w)
  have energyLe : walkEnergy A f ≤ walkEnergy A p := by
    apply sum_le_sum
    intro i _
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (lip j i) 2) (nonnegative i j)
  apply (sum_le_sum (s := univ) fun v _ => centered v).trans
  simp only [Fintype.expect_eq_sum_div_card,← sum_div]
  have bound := (scalar f).trans (mul_le_mul_of_nonneg_left energyLe hC)
  simpa only [Real.dist_eq,sq_abs] using bound

theorem distance_mean_lipschitz (p : V → X) (a b : V) :
    |(𝔼 i, dist (p i) (p a)) - 𝔼 i, dist (p i) (p b)| ≤ dist (p a) (p b) := by
  rw [← expect_sub_distrib]
  have point (i : V) : |dist (p i) (p a)-dist (p i) (p b)| ≤ dist (p a) (p b) := by
    rw [dist_comm (p i) (p a),dist_comm (p i) (p b)]
    exact abs_dist_sub_le _ _ _
  apply abs_le.mpr
  constructor
  · simpa only [Fintype.expect_const] using
      (expect_le_expect (s := univ) (fun i _ => (abs_le.mp (point i)).1))
  · simpa only [Fintype.expect_const] using
      (expect_le_expect (s := univ) (fun i _ => (abs_le.mp (point i)).2))

private theorem variance_identity (f : V → ℝ) :
    (𝔼 i, (f i - 𝔼 j, f j)^2) = (𝔼 i, (f i)^2) - (𝔼 i, f i)^2 := by
  simp_rw [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,Fintype.expect_const]
  ring

/-- If a nonnegative distance is normalized to have second moment one, both
conditional variances together control the distance of its mean from one. -/
theorem mean_distance_deviation (d : V → V → ℝ) (nonnegative : ∀ i j, 0 ≤ d i j)
    (unitMoment : (𝔼 j, 𝔼 i, (d i j)^2) = 1) (ε : ℝ)
    (within : ∀ j, (𝔼 i, (d i j - 𝔼 x, d x j)^2) ≤ ε)
    (between : (𝔼 j, ((𝔼 i, d i j) - 𝔼 y, 𝔼 x, d x y)^2) ≤ ε) :
    ((𝔼 j, 𝔼 i, d i j)-1)^2 ≤ 2*ε := by
  let g (j : V) := 𝔼 i, d i j
  let μ := 𝔼 j, g j
  have within' (j) : (𝔼 i, (d i j)^2) - (g j)^2 ≤ ε := by
    simpa only [variance_identity,g] using within j
  have total := expect_le_expect (s := univ) (fun j _ => within' j)
  rw [expect_sub_distrib,unitMoment,Fintype.expect_const] at total
  have between' : (𝔼 j, (g j)^2) - μ^2 ≤ ε := by
    rw [← variance_identity]; exact between
  have nonnegμ : 0 ≤ μ := expect_nonneg fun j _ => expect_nonneg fun i _ => nonnegative i j
  have square : μ^2 ≤ 1 := calc
    _ ≤ _ := mean_sq_le_energy g
    _ ≤ _ := (expect_le_expect (s := univ) (fun j _ => mean_sq_le_energy (fun i => d i j))).trans
      (le_of_eq unitMoment)
  have leOne : μ ≤ 1 := by nlinarith
  change (μ-1)^2 ≤ _
  nlinarith [mul_nonneg nonnegμ (sub_nonneg.mpr leOne)]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Normalization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normalizing the placement and its terminal and advice costs -/

namespace OAI.Computability.MultitapeWeakETH

open Finset VPVNP.SpectralGeometry
open scoped BigOperators

variable {V X : Type} [Fintype V] [Nonempty V] [MetricSpace X]

theorem normalize_placement (p : V → X) (A : Matrix V V ℝ) {β : ℝ}
    (positive : 0 < β) (nonnegative : ∀ i j, 0 ≤ A i j)
    (gap : β*walkEnergy A p < (∑ i, ∑ j, dist (p i) (p j)^2)/Fintype.card V) :
    ∃ a : ℝ, 0 < a ∧ (𝔼 j, 𝔼 i, (normalizedDist a p i j)^2) = 1 ∧
      a^2*walkEnergy A p / Fintype.card V < 1/β := by
  let P := (Fintype.card V : ℝ)
  let moment := (𝔼 i, 𝔼 j, dist (p i) (p j)^2)
  have ppos : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  have scaled : P*moment = (∑ i, ∑ j, dist (p i) (p j)^2)/P := by
    simp only [moment,Fintype.expect_eq_sum_div_card,← sum_div]
    change P*((_ / P)/P) = _
    field_simp
  have enonneg : 0 ≤ walkEnergy A p := sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (nonnegative i j) (sq_nonneg _)
  rw [← scaled] at gap
  have pos : 0 < moment := pos_of_mul_pos_right
    ((mul_nonneg positive.le enonneg).trans_lt gap) ppos.le
  let a := (Real.sqrt moment)⁻¹
  have apos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr pos)
  have unit : a^2 * moment = 1 := by
    rw [show a^2 = moment⁻¹ by rw [← Real.sq_sqrt pos.le]; simp [a,Real.sq_sqrt pos.le]]
    exact inv_mul_cancel₀ pos.ne'
  refine ⟨a,apos,?_,?_⟩
  · rw [expect_comm]
    simpa only [normalizedDist,mul_pow,← mul_expect] using unit
  · apply (div_lt_div_iff₀ ppos positive).mpr
    nlinarith only [mul_lt_mul_of_pos_left gap (sq_pos_of_pos apos),congrArg (P*·) unit]

/-- Uniform scalar variance of a scaled observable follows from the Poincaré
bound on the superimposed expander. -/
theorem normalized_variance [DecidableEq V] (A : Matrix V V ℝ) (nonnegative : ∀ i j, 0 ≤ A i j)
    {C : ℝ} (hC : 0 ≤ C) (scalar : HasPoincareBound ℝ A C)
    (p : V → X) (a : ℝ) (f : V → ℝ) (lip : ∀ i j, |f i-f j| ≤ dist (p i) (p j)) :
    (𝔼 i, (a*f i - 𝔼 j, a*f j)^2) ≤ C*(a^2*walkEnergy A p/Fintype.card V) := by
  have h := scalar_variance A nonnegative hC scalar p f lip
  have factor (i) : (a*f i - 𝔼 j, a*f j)^2 = a^2*(f i - 𝔼 j, f j)^2 := by
    rw [← mul_expect,← mul_sub,mul_pow]
  simp_rw [factor,← mul_expect]
  rw [Fintype.expect_eq_sum_div_card]
  have pc : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

/-- Both terminal draws can be restricted to lists of length N while paying
one factor of P/N in mean square. Starting positions and overlap are arbitrary. -/
theorem normalized_terminals (p : V → X) {a ε : ℝ} (apos : 0 < a) (he : 0 ≤ ε)
    (unit : (𝔼 j, 𝔼 i, (normalizedDist a p i j)^2) = 1)
    (variance : ∀ f : V → ℝ, (∀ i j, |f i-f j| ≤ dist (p i) (p j)) →
      (𝔼 i, (a*f i - 𝔼 j, a*f j)^2) ≤ ε)
    {N : ℕ} (left right : Fin N ↪ V) :
    (∑ j, ∑ i, (normalizedDist a p (left i) (right j)-1)^2) ≤
      12*(N:ℝ)*Fintype.card V*ε := by
  let d := normalizedDist a p
  let g (j : V) := 𝔼 i, d i j
  let μ := 𝔼 j, g j
  have cols (j : V) : (𝔼 i, (d i j-g j)^2) ≤ ε := variance
    (fun i => dist (p i) (p j)) (fun i k => abs_dist_sub_le _ _ _)
  have means : (𝔼 j, (g j-μ)^2) ≤ ε := by
    simpa only [g,μ,d,normalizedDist,← mul_expect] using
      variance (fun j => 𝔼 i, dist (p i) (p j)) (distance_mean_lipschitz p)
  have shift := mean_distance_deviation d (fun _ _ => mul_nonneg apos.le dist_nonneg) unit ε cols means
  have pc : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have unaverage (z : V → ℝ) (h : (𝔼 i, z i) ≤ ε) : ∑ i, z i ≤ Fintype.card V*ε := by
    rw [Fintype.expect_eq_sum_div_card] at h
    simpa only [mul_comm ε] using (div_le_iff₀ pc).mp h
  have pair := terminal_pair_deviation left right d g μ ((Fintype.card V : ℝ)*ε)
    (fun j => unaverage _ (cols j)) (unaverage _ means)
  have hn : (N:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show N ≤ Fintype.card V by simpa using Fintype.card_le_of_injective _ left.injective)
  change (μ-1)^2 ≤ 2*ε at shift
  nlinarith only [pair,mul_le_mul_of_nonneg_left shift (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg N)) he]

/-- One barycenter works simultaneously for every choice of nonnegative pin weights. -/
theorem normalized_center [CompleteSpace X] [Nonempty X] (segments : HasCATZeroSegments X)
    (p : V → X) {a ε : ℝ} (apos : 0 < a)
    (unit : (𝔼 j, 𝔼 i, (normalizedDist a p i j)^2) = 1)
    (variance : ∀ f : V → ℝ, (∀ i j, |f i-f j| ≤ dist (p i) (p j)) →
      (𝔼 i, (a*f i - 𝔼 j, a*f j)^2) ≤ ε) :
    ∃ o : X, ∀ h : V → ℝ, (∀ v, 0 ≤ h v) →
      ∑ v, h v*(a*dist (p v) o) ≤ (∑ v, h v)/Real.sqrt 2 +
        Real.sqrt (∑ v, (h v)^2)*Real.sqrt (Fintype.card V*ε) := by
  let P := (Fintype.card V : ℝ)
  have pc : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  have avg (f : V → ℝ) : (∑ i, P⁻¹*f i) = 𝔼 i, f i := by
    rw [← mul_sum,Fintype.expect_eq_sum_div_card]; dsimp [P] <;> ring
  obtain ⟨o,bound⟩ := exists_center_half_energy segments (fun _ : V => P⁻¹) p
    (fun _ => inv_nonneg.mpr pc.le) (by simp [P,pc.ne'])
  simp_rw [weightedSquaredDistance,avg] at bound
  have unit' : a^2*(𝔼 j, 𝔼 i, dist (p i) (p j)^2) = 1 := by
    simpa only [normalizedDist,mul_pow,← mul_expect] using unit
  let radius (v : V) := a*dist (p v) o
  let μ := 𝔼 v, radius v
  have small : μ^2 ≤ 1/2 := by
    have jensen := MetricKMedian.PCP.mean_sq_le_energy radius
    simp only [MetricKMedian.PCP.energy,radius,mul_pow,← mul_expect] at jensen
    change (𝔼 i, a*dist (p i) o)^2 ≤ _
    rw [← mul_expect,mul_pow]
    nlinarith only [jensen,mul_le_mul_of_nonneg_left bound (sq_nonneg a),unit']
  have mean : μ ≤ 1/Real.sqrt 2 := by
    have posμ : 0 ≤ μ := expect_nonneg fun _ _ => mul_nonneg apos.le dist_nonneg
    apply (sq_le_sq₀ posμ (by positivity : 0 ≤ 1/Real.sqrt 2)).mp
    rwa [div_pow,one_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have var := variance (fun i => dist (p i) o) (fun i j => abs_dist_sub_le _ _ _)
  change (𝔼 i, (radius i-μ)^2) ≤ ε at var
  rw [Fintype.expect_eq_sum_div_card] at var
  exact ⟨o,fun h hn => central_cost h radius μ (P*ε) hn mean
    (by simpa only [mul_comm ε] using (div_le_iff₀ pc).mp var)⟩

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Supply
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supply costs and simultaneous bounds for a common graph -/

namespace OAI.Computability.MultitapeWeakETH

open Finset VPVNP.SpectralGeometry
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] in
theorem supplyMultiplicity_symm (src dst : E → V) (v w : V) :
    supplyMultiplicity src dst v w = supplyMultiplicity src dst w v := by
  have flip (s t : E → V) (i j : V) : directedMultiplicity s t i j = directedMultiplicity t s j i := by
    apply sum_congr rfl
    intro e _
    by_cases hs : s e = i <;> by_cases ht : t e = j <;> simp [hs,ht]
  change _ + _ = _ + _
  rw [flip src dst v w,flip dst src v w,add_comm]

theorem supplyMultiplicity_row (src dst : E → V) (v : V) :
    ∑ w, supplyMultiplicity src dst v w =
      (univ.filter fun e => src e = v).card + (univ.filter fun e => dst e = v).card := by
  classical
  have row (s t : E → V) : ∑ w, directedMultiplicity s t v w = (univ.filter fun e => s e = v).card := by
    unfold directedMultiplicity
    rw [sum_comm]
    simp_rw [sum_ite_irrel, sum_const_zero]
    simp
  simp only [supplyMultiplicity,sum_add_distrib,row]

private theorem directedCost (src dst : E → V) (f : V → V → ℝ) :
    (∑ i, ∑ j, (directedMultiplicity src dst i j : ℝ)*f i j) = ∑ e, f (src e) (dst e) := by
  classical
  have term (i j) : (directedMultiplicity src dst i j : ℝ)*f i j =
      ∑ e, if src e = i then (if dst e = j then f i j else 0) else 0 := by
    unfold directedMultiplicity
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro e _
    by_cases hs : src e = i <;> by_cases ht : dst e = j <;> simp [hs,ht]
  simp_rw [term]
  calc
    _ = ∑ e, ∑ i, ∑ j, if src e = i then (if dst e = j then f i j else 0) else 0 := by
      rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset V))]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by simp [sum_ite_irrel]

theorem supply_energy_le {X : Type} [MetricSpace X] (p : V → X) (src dst : E → V)
    (H : Matrix V V ℕ) {degree : ℕ} (positive : 0 < degree)
    (contains : ∀ i j, supplyMultiplicity src dst i j ≤ H i j) :
    ∑ e, dist (p (src e)) (p (dst e))^2 ≤ degree*walkEnergy (normalizeArcs H degree) p := by
  rw [← directedCost src dst (fun v w => dist (p v) (p w)^2)]
  simp only [walkEnergy,normalizeArcs,mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have le : directedMultiplicity src dst i j ≤ H i j := (Nat.le_add_right _ _).trans (contains i j)
  have coe : (0:ℝ) < degree := Nat.cast_pos.mpr positive
  rw [dist_comm (p j) (p i),← mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ coe.ne']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (sq_nonneg _)

/-- Converting a quadratic estimate into the wire cost only uses the
number of edges and the maximum bit width. -/
theorem weighted_supply_cost (w : E → ℝ) (ℓ : E → ℝ) {cap budget : ℝ}
    (weights : ∀ e, w e ≤ cap) (cap_nonneg : 0 ≤ cap) (distances : ∀ e, 0 ≤ ℓ e)
    (energy : ∑ e, (ℓ e)^2 ≤ budget) :
    ∑ e, w e*ℓ e ≤ cap * Real.sqrt (Fintype.card E) * Real.sqrt budget := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : E => (1:ℝ)) ℓ
  simp at cs
  calc
    _ ≤ ∑ e, cap*ℓ e := sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (weights e) (distances e)
    _ = cap*(∑ e, ℓ e) := (mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ cap_nonneg
      exact cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt energy) (Real.sqrt_nonneg _))

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_GraphGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantitative placement estimates for a padded multigraph -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.SpectralGeometry VPVNP.WireGeometry
open scoped BigOperators

/-- The three conclusions of the placement argument on the same graph.
Here P = 2^(176k), β is proportional to log P, and C depends only on the
fixed degree. Lengths are measured in a common positive scale a. -/
theorem padded_graph_geometry (price : PriceZero) {E : Type} [Fintype E] (k e : ℕ)
    (src dst : E → Fin (2^(176*k)))
    (degree : ∀ v, (Finset.univ.filter fun x => src x = v).card +
      (Finset.univ.filter fun x => dst x = v).card + 2^88 ≤ 2^e)
    (large : 10000*(e+3) ≤ 176*k)
    (gap : 2*(2:ℝ)^e/(2:ℝ)^88 ≤ (176*k:ℕ)/(10000*((e:ℝ)+3))) :
    let V := Fin (2^(176*k))
    let P : ℝ := Fintype.card V
    let β : ℝ := (176*k:ℕ)/(10000*((e:ℝ)+3))
    let C := 2*(2:ℝ)^e/(2:ℝ)^88
    ∃ (X : SpectralTarget) (p : V → X.carrier) (o : X.carrier) (a : ℝ), 0 < a ∧
      (𝔼 j, 𝔼 i, (normalizedDist a p i j)^2) = 1 ∧
      (∀ (w : E → ℝ) (cap : ℝ), 0 ≤ cap → (∀ edge, w edge ≤ cap) →
        ∑ edge, w edge*normalizedDist a p (src edge) (dst edge) ≤
          cap*Real.sqrt (Fintype.card E)*Real.sqrt ((2:ℝ)^e*P/β)) ∧
      (∀ N (A B : Fin N ↪ V), (∑ j, ∑ i, (normalizedDist a p (A i) (B j)-1)^2) ≤
        12*(N:ℝ)*P*(C/β)) ∧
      (∀ h : V → ℝ, (∀ v, 0 ≤ h v) →
        (∑ v, h v*(a*dist (p v) o)) ≤ (∑ v, h v)/Real.sqrt 2 +
          Real.sqrt (∑ v, (h v)^2)*Real.sqrt (P*(C/β))) := by
  intro V P β C
  have posβ : 0 < β := by
    have hk : 0 < 176*k := by omega
    exact div_pos (Nat.cast_pos.mpr hk) (by positivity)
  have posC : 0 < C := by dsimp [C] <;> positivity
  obtain ⟨H,contains,scalar,X,p,short⟩ := common_placement price k e large gap
    (supplyMultiplicity src dst) (supplyMultiplicity_symm src dst)
    (fun i => by rw [supplyMultiplicity_row]; exact degree i)
  let A := normalizeArcs H (2^e)
  have nonnegative (i j) : 0 ≤ A i j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨a,apos,unit,small⟩ := normalize_placement p A posβ nonnegative short
  have var (f : V → ℝ) (hf : ∀ i j, |f i-f j| ≤ dist (p i) (p j)) :
      (𝔼 i, (a*f i - 𝔼 j, a*f j)^2) ≤ C/β :=
    (normalized_variance A nonnegative posC.le scalar p a f hf).trans
      (by rw [div_eq_mul_one_div C]; exact mul_le_mul_of_nonneg_left small.le posC.le)
  obtain ⟨o,center⟩ := normalized_center (hasCATZeroSegments_of_realizable _ X.fractions X.realizable)
    p apos unit var
  refine ⟨X,p,o,a,apos,unit,?_,fun N L R => normalized_terminals p apos (div_nonneg posC.le posβ.le)
    unit var L R,center⟩
  intro w cap hcap widths
  apply weighted_supply_cost w _ widths hcap (fun edge => mul_nonneg apos.le dist_nonneg)
  simp only [mul_pow, ← Finset.mul_sum]
  have edges := supply_energy_le p src dst H (show 0 < 2^e by positivity) contains
  have posP : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  have ratio := (div_lt_div_iff₀ posP posβ).mp small
  apply (le_div_iff₀ posβ).mpr
  push_cast at edges
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left edges (sq_nonneg a)) posβ.le,
    mul_le_mul_of_nonneg_left ratio.le (show 0 ≤ (2:ℝ)^e by positivity)]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Padding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placement on the vertices of an arbitrary bounded-degree multigraph -/

namespace OAI.Computability.MultitapeWeakETH

open Finset MetricKMedian.PCP VPVNP.SpectralGeometry
open scoped BigOperators

set_option maxRecDepth 4096

private theorem choose_padding (e : ℕ) :
    let C := 2*(2:ℝ)^e/(2:ℝ)^88
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ,
      let P := 2^(176*k)
      let β := (176*k:ℕ)/(10000*((e:ℝ)+3))
      n ≤ P ∧ 10000*(e+3) ≤ 176*k ∧ C ≤ β ∧
        (2:ℝ)^e*P/β ≤ K*n/Real.log n ∧ P*(C/β) ≤ K*n/Real.log n := by
  intro C
  let H := 10000*((e:ℝ)+3)
  let R := (2:ℝ)^177
  have hp : 0 < H := by dsimp [H] <;> positivity
  have hc : 0 < C := by dsimp [C] <;> positivity
  obtain ⟨m,hm⟩ := exists_nat_ge (C*H)
  refine ⟨((2:ℝ)^e+C)*R*H,by positivity,
    max 2 (ExpanderFamily.growth^(max m (10000*(e+3)))),?_⟩
  intro n hn
  have two : 2 ≤ n := le_trans (le_max_left ..) hn
  have high := Nat.le_log_of_pow_le ExpanderFamily.growth_gt_one
    (((le_max_right ..).trans hn).trans (Nat.le_succ n))
  let k := ExpanderFamily.level n
  have hk : max m (10000*(e+3)) ≤ k := high.trans (Nat.le_succ _)
  have ge : 10000*(e+3) ≤ 176*k := by omega
  have hm' : (m:ℝ) ≤ (176*k:ℕ) := by exact_mod_cast (show m ≤ 176*k by omega)
  have big := padded_scalar_expander n
  obtain ⟨lo,hi,card,_⟩ := big
  rw [card] at lo hi
  let P := 2^(176*k)
  have low : n ≤ P := (Nat.le_succ n).trans lo
  have upperNat : P ≤ 2^177*n := by
    calc
      P ≤ 2^176*(n+1) := hi
      _ ≤ 2^176*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [← Nat.mul_assoc]; rfl
  have upper : (P:ℝ) ≤ R*n := by
    simpa only [R,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using Nat.cast_le (α := ℝ) |>.mpr upperNat
  have logs : Real.log n ≤ (176*k:ℕ) := by
    calc
      Real.log n ≤ Real.log (P:ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (Nat.cast_le.mpr low)
      _ = (176*k:ℕ)*Real.log 2 := by simp only [P,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      _ ≤ (176*k:ℕ)*1 := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  have lpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have qpos : (0:ℝ) < (176*k:ℕ) := lpos.trans_le logs
  have hR : 0 < R := pow_pos (by norm_num) _
  have base : (P:ℝ)/((176*k:ℕ)/H) ≤ R*H*n/Real.log n := by
    rw [div_div_eq_mul_div,div_le_div_iff₀ qpos lpos]
    calc
      (P:ℝ)*H*Real.log n ≤ (R*n)*H*(176*k:ℕ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right upper hp.le) logs lpos.le (mul_nonneg (mul_nonneg hR.le (Nat.cast_nonneg _)) hp.le)
      _ = _ := by ring
  have bound (a : ℝ) (ha : 0 ≤ a) (le : a ≤ (2:ℝ)^e+C) :
      a*((P:ℝ)/((176*k:ℕ)/H)) ≤ (((2:ℝ)^e+C)*R*H)*n/Real.log n := by
    apply (mul_le_mul_of_nonneg_left base ha).trans
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ lpos.le
    calc
      a*(R*H*n) ≤ ((2:ℝ)^e+C)*(R*H*n) := mul_le_mul_of_nonneg_right le (mul_nonneg (mul_nonneg hR.le hp.le) (Nat.cast_nonneg _))
      _ = _ := by ring
  refine ⟨k,low,ge,(le_div_iff₀ hp).mpr (hm.trans hm'),?_,?_⟩
  · simpa only [mul_div_assoc] using bound ((2:ℝ)^e) (by positivity) (le_add_of_nonneg_right hc.le)
  · convert bound C hc.le (le_add_of_nonneg_left (by positivity)) using 1
    all_goals try with_reducible_and_instances rfl
    ring

private theorem sum_on_embedded {U V : Type} [Fintype U] [Fintype V] (j : U ↪ V)
    (f : V → ℝ) (zero : ∀ v, v ∉ Set.range j → f v = 0) :
    ∑ v, f v = ∑ u, f (j u) := by
  classical
  rw [← sum_map (f := f) (s := univ) j]
  apply (sum_subset (subset_univ _) ?_).symm
  intro v _ hv
  apply zero
  rintro ⟨u,rfl⟩
  exact hv (mem_map_of_mem j (mem_univ u))

/-- The characteristic-zero placement bounds, with orders measured on the
original graph. K and the cutoff depend only on the degree. The three bounds
use the same space, scale, placement and root for every choice of terminals. -/
theorem graph_geometry (price : PriceZero) (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {E : Type} [Fintype E]
      (src dst : E → Fin n),
      (∀ v, (univ.filter fun t => src t = v).card + (univ.filter fun t => dst t = v).card ≤ D) →
      ∃ (X : SpectralTarget) (p : Fin n → X.carrier) (o : X.carrier) (a : ℝ), 0 < a ∧
      (∀ (w : E → ℝ) (cap : ℝ), 0 ≤ cap → (∀ edge, w edge ≤ cap) →
        ∑ edge, w edge*normalizedDist a p (src edge) (dst edge) ≤
          cap*Real.sqrt (D*n)*Real.sqrt (K*n/Real.log n)) ∧
      (∀ N (A B : Fin N ↪ Fin n), (∑ j, ∑ i, (normalizedDist a p (A i) (B j)-1)^2) ≤
        12*(N:ℝ)*(K*n/Real.log n)) ∧
      (∀ h : Fin n → ℝ, (∀ v, 0 ≤ h v) →
        (∑ v, h v*(a*dist (p v) o)) ≤ (∑ v, h v)/Real.sqrt 2 +
          Real.sqrt (∑ v, (h v)^2)*Real.sqrt (K*n/Real.log n)) := by
  classical
  let e := D+2^88
  have capD : D+2^88 ≤ 2^e := Nat.le_of_lt (Nat.lt_two_pow_self)
  obtain ⟨K,hK,n₀,padding⟩ := choose_padding e
  refine ⟨K,hK,n₀,?_⟩
  intro n hn E _ src dst degree
  obtain ⟨k,low,large,gap,edgeBudget,rootBudget⟩ := padding n hn
  let j : Fin n ↪ Fin (2^(176*k)) := Fin.castLEEmb low
  have paddedDegree (v) : (univ.filter fun t => j (src t) = v).card +
      (univ.filter fun t => j (dst t) = v).card + 2^88 ≤ 2^e := by
    by_cases h : v ∈ Set.range j
    · obtain ⟨u,rfl⟩ := h
      simpa using (Nat.add_le_add_right (degree u) (2^88)).trans capD
    · have outside (u) : j u ≠ v := fun hv => h ⟨u,hv⟩
      simpa [outside] using (Nat.le_add_left (2^88) D).trans capD
  obtain ⟨X,p,o,a,apos,_,edges,terminals,center⟩ :=
    padded_graph_geometry price k e (j ∘ src) (j ∘ dst) paddedDegree large gap
  simp only [Fintype.card_fin] at edges terminals center
  refine ⟨X,p ∘ j,o,a,apos,?_,?_,?_⟩
  · intro w cap hcap weights
    have size : Fintype.card E ≤ D*n := by
      calc
        Fintype.card E = ∑ v, (univ.filter fun t => src t = v).card :=
          card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
        _ ≤ ∑ _ : Fin n, D := sum_le_sum fun v _ => (Nat.le_add_right ..).trans (degree v)
        _ = _ := by simp [Nat.mul_comm]
    apply (edges w cap hcap weights).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast size)) hcap)
      (Real.sqrt_le_sqrt edgeBudget) (Real.sqrt_nonneg _) (mul_nonneg hcap (Real.sqrt_nonneg _))
  · intro N A B
    apply (terminals N (A.trans j) (B.trans j)).trans
    rw [mul_assoc (12*(N:ℝ))]
    exact mul_le_mul_of_nonneg_left rootBudget (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  · intro h nonneg
    let h' := Function.extend j h (fun _ => 0)
    have inside (u) : h' (j u) = h u := j.injective.extend_apply ..
    have outside (v) (hv : v ∉ Set.range j) : h' v = 0 := Function.extend_apply' _ _ _ hv
    have hnonneg (v) : 0 ≤ h' v := by
      by_cases hv : v ∈ Set.range j
      · obtain ⟨u,rfl⟩ := hv
        rw [inside]; exact nonneg _
      · rw [outside _ hv]
    have total := center h' hnonneg
    rw [sum_on_embedded j _ (fun v hv => by rw [outside v hv,zero_mul]),
      sum_on_embedded j h' outside, sum_on_embedded j _ (fun v hv => by simp [outside v hv])] at total
    simp only [inside] at total
    apply total.trans
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt rootBudget)
      (Real.sqrt_nonneg _)) _

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

theorem width_le (hb : 0 < b) {D : ℕ} (bound : G.Bounded D) (w : Wire G) :
    width G w ≤ (D+2)*b := by
  rcases w with ⟨_,e⟩ | ⟨_,j⟩ | j | j <;> simp only [width,add_mul]
  · exact (bound.2 e).trans (Nat.le_add_right ..)
  all_goals omega

private theorem fiber_one {A B : Type} [Fintype A] (f : A ↪ B) (v : B) :
    (univ.filter fun i => f i = v).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact f.injective ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

private theorem folded_fiber [NeZero N] {m C : ℕ} (hm : m ≤ C*N) (v : Fin N) :
    (univ.filter fun j : Fin m => Fin.ofNat N j.val = v).card ≤ C := by
  let pool := univ.filter fun j : Fin m => Fin.ofNat N j.val = v
  let quotient (j : ↥pool) : Fin C := ⟨j.val.val/N,
    (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr (j.val.isLt.trans_le hm)⟩
  have inj : Function.Injective quotient := by
    intro a b eq
    have div : a.val.val/N = b.val.val/N := congrArg Fin.val eq
    have rem : a.val.val%N = b.val.val%N :=
      congrArg Fin.val ((mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm)
    have left := Nat.mod_add_div a.val.val N
    rw [div,rem,Nat.mod_add_div] at left
    exact Subtype.ext (Fin.ext left.symm)
  simpa only [pool,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- The degree estimate is independent of the shift, the number of bits in
a block and all table entries. The fold ratio C bounds the terminal fan-in. -/
theorem degree_le [NeZero N] {C D : ℕ} (hC : n ⌈/⌉ b ≤ C*N) (bound : G.Bounded D) (v : Site G N) :
    (univ.filter fun w => src G w = v).card + (univ.filter fun w => dst G w = v).card ≤ 4*D+7+C := by
  have count (f : Wire G → Site G N) :
      (univ.filter fun w => f w = v).card = ∑ w, if f w = v then 1 else 0 := by simp
  rw [count (src G),count (dst G)]
  simp only [Wire,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rcases v with v | j | t
  · simp [src,dst,original,terminal,processor,
      sum_boole]
    have hv := bound.1 v
    unfold Network.degree at hv
    by_cases occupied : ∃ j, G.output j = v
    · obtain ⟨j,rfl⟩ := occupied
      have singleton [DecidablePred (fun x => x = j)] :
          (univ.filter (fun x => x = j)).card = 1 := by
        have eq : univ.filter (fun x => x = j) = {j} := by ext; simp
        rw [eq,card_singleton]
      simp only [G.output.injective.eq_iff,singleton]
      omega
    · have absent i : G.output i ≠ v := fun h => occupied ⟨i,h⟩
      simp [absent]
      omega
  · have ht := fiber_one (finRotate (n ⌈/⌉ b)).toEmbedding j
    simp [src,dst,original,terminal,processor,
      sum_boole] at *
    omega
  · simpa [src,dst,original,terminal,processor,
      sum_boole] using (folded_fiber hC t).trans (show C ≤ 4*D+7+C by omega)

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common supply, terminal and root estimates on the folded network -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open Finset
open scoped Classical BigOperators
noncomputable section

private theorem mean_abs {N : ℕ} [NeZero N] (d : Fin N → Fin N → ℝ) (E : ℝ)
    (bound : (∑ j, ∑ i, (d i j-1)^2) ≤ 12*(N:ℝ)*E) :
    (𝔼 i, 𝔼 j, |d i j-1|) ≤ Real.sqrt (12*E/N) := by
  let f (ij : Fin N × Fin N) := |d ij.1 ij.2-1|
  have cs := Finset.expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1:ℝ))
  have cs' : (𝔼 ij, f ij)^2 ≤ 𝔼 ij, (f ij)^2 := by simpa using cs
  have avg : (𝔼 ij, f ij) = 𝔼 i, 𝔼 j, |d i j-1| := by
    rw [← expect_product']; simp [f]
  rw [← avg]
  apply Real.le_sqrt_of_sq_le
  apply cs'.trans
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply (div_le_iff₀ (mul_pos pos pos)).mpr
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [f,sq_abs]
  apply bound.trans_eq
  field_simp

theorem folded_geometry_oai (price : PriceZero) (D C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ m₀ : ℕ, ∀ {n b N : ℕ} [NeZero N] (_hb : 0 < b) (G : Network n b),
      let m := n ⌈/⌉ b
      let P := Fintype.card (Site G N)
      let E := K*P/Real.log P
      m₀ ≤ P → m ≤ C*N → G.Bounded D →
        ∃ (X : SpectralTarget) (p : Site G N → X.carrier) (o : X.carrier) (a : ℝ), 0 < a ∧
        supplyCost G p a ≤ ((D+2)*b:ℕ)*Real.sqrt ((4*D+7+C:ℕ)*P)*Real.sqrt E ∧
        (𝔼 i, 𝔼 j, |a*dist (p (terminal G i)) (p (terminal G j))-1|) ≤ Real.sqrt (12*E/N) ∧
        ∀ h : Site G N → ℝ, (∀ v, 0 ≤ h v ∧ h v ≤ 4*b) →
          (∑ v, h v*(a*dist (p v) o)) ≤ (∑ v, h v)/Real.sqrt 2 +
            Real.sqrt (4*b*∑ v, h v)*Real.sqrt E := by
  obtain ⟨K,hK,m₀,geom⟩ := graph_geometry price (4*D+7+C)
  refine ⟨K,hK,m₀,?_⟩
  intro n b N _ hb G m P E large fold bounded
  let e := Fintype.equivFin (Site G N)
  obtain ⟨X,p,o,a,ha,edges,terminals,root⟩ := geom P large (e ∘ src G) (e ∘ dst G) (by
    intro v
    obtain ⟨j,rfl⟩ := e.surjective v
    simpa only [Function.comp_apply,e.injective.eq_iff] using degree_le G fold bounded j)
  let term : Fin N ↪ Fin P := ⟨fun i => e (terminal G i),e.injective.comp (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))⟩
  refine ⟨X,p ∘ e,o,a,ha,?_,mean_abs _ E (terminals N term term),?_⟩
  · exact edges _ _ (by positivity) (fun w => by exact_mod_cast width_le G hb bounded w)
  · intro h bounds
    have center := root (h ∘ e.symm) (fun j => (bounds _).1)
    have reindex (f : Site G N → ℝ) : (∑ v : Fin P, f (e.symm v)) = ∑ j, f j := e.symm.sum_comp _
    have cost : (∑ j, h j*(a*dist (p (e j)) o)) = ∑ j, (h ∘ e.symm) j*(a*dist (p j) o) := by
      apply Fintype.sum_equiv e
      simp
    simp only [Function.comp_apply]
    rw [cost]
    apply center.trans
    simp only [Function.comp_apply] at *
    rw [reindex h,reindex (fun x => (h x)^2)]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    rw [mul_sum]
    exact sum_le_sum fun j _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (bounds j).2 (bounds j).1

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.FoldedNetwork.folded_geometry_oai := @OAI.Computability.MultitapeWeakETH.FoldedNetwork.folded_geometry_oai
