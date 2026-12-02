-- Prove2me | solution 1 for OAI.DefocusingNLS.continuousDiagonalCoordinateOrbits_of_linear
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:38:34.466298+00:00
-- url     : https://prove2.me/submissions/2d7c1a50-7727-4c2b-85f4-c632a13cb480

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.UnionLift
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_79.hex_0b.Def_OAIQ533NLSB008

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSequence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The weighted sequence space for the nonlinear stable graph

A bounded sequence records `2^n` times the physical perturbation.  Thus the
ambient sequence space is Banach without imposing an auxiliary completeness
assumption on decaying sequences.  These are supporting lemmas for `nl:graph`;
no spectral splitting or nonlinear evolution is assumed here.
-/

open Filter Topology

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stableSequenceValue_zero (x : ℕ →ᵇ E) : stableSequenceValue x 0 = x 0 := by
  simp [stableSequenceValue]

theorem stableSequenceValue_succ (x : ℕ →ᵇ E) (n : ℕ) :
    stableSequenceValue x (n + 1) = (1 / 2 : ℝ) ^ n • ((1 / 2 : ℝ) • x (n + 1)) := by
  simp only [stableSequenceValue, pow_succ, smul_smul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphBackward
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The convergent backward sum in the graph construction

The inverse unstable evolution only needs operator norm at most one.  The
factor `2⁻ʲ` from the weighted sequence space supplies summability, including
the neutral phase coordinate.  The bound is exactly the geometric cost two.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem stableBackward_apply (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) (n : ℕ) :
    stableBackward R hR f n = -(∑' j : ℕ, (1 / 2 : ℝ) ^ j •
      (R ^ (j + 1)) (f (n + j))) := rfl

theorem norm_stableBackward_le (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) : ‖stableBackward R hR f‖ ≤ 2 * ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro n
  simpa only [stableBackward_apply, norm_neg] using stableBackward_sum_bound R hR f n

theorem stableBackward_sub (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f g : ℕ →ᵇ E) :
    stableBackward R hR (f - g) = stableBackward R hR f - stableBackward R hR g := by
  apply BoundedContinuousFunction.ext
  intro n
  simp only [stableBackward_apply, BoundedContinuousFunction.sub_apply, map_sub, smul_sub]
  rw [(stableBackward_summable R hR f n).tsum_sub (stableBackward_summable R hR g n)]
  abel

theorem stableBackward_dist_le (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f g : ℕ →ᵇ E) :
    dist (stableBackward R hR f) (stableBackward R hR g) ≤ 2 * dist f g := by
  simpa only [dist_eq_norm, stableBackward_sub] using norm_stableBackward_le R hR (f - g)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphForward
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The forward part of the weighted graph map

In weighted coordinates the stable recurrence has a factor two.  Rescaling
the unstable coordinates by a fixed constant makes the mixed block small.
The resulting estimates use the product sup norm, equivalent to the sum
norm in the manuscript and complete on the same weighted sequences.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableForward_norm_le (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) :
    ‖stableForward A B a b ha hb hA hB w₀ w u r‖ ≤
      max ‖w₀‖ (2 * (a * ‖w‖ + b * ‖u‖ + ‖r‖)) := by
  apply (BoundedContinuousFunction.norm_le (le_max_of_le_left (norm_nonneg _))).2
  intro n
  cases n with
  | zero => exact le_max_left _ _
  | succ j =>
      exact (stableForward_term_bound A B a b ha hb hA hB w u r j).trans (le_max_right _ _)

theorem stableForward_sub (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w w' : ℕ →ᵇ E) (u u' : ℕ →ᵇ F) (r r' : ℕ →ᵇ E) :
    stableForward A B a b ha hb hA hB w₀ w u r -
        stableForward A B a b ha hb hA hB w₀ w' u' r' =
      stableForward A B a b ha hb hA hB 0 (w - w') (u - u') (r - r') := by
  apply BoundedContinuousFunction.ext
  intro n
  cases n with
  | zero => simp only [BoundedContinuousFunction.sub_apply, stableForward_zero, sub_self]
  | succ j =>
      simp only [BoundedContinuousFunction.sub_apply, stableForward_succ, map_sub]
      module

theorem stableForward_dist_le (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w w' : ℕ →ᵇ E) (u u' : ℕ →ᵇ F) (r r' : ℕ →ᵇ E) :
    dist (stableForward A B a b ha hb hA hB w₀ w u r)
      (stableForward A B a b ha hb hA hB w₀ w' u' r') ≤
        2 * (a * dist w w' + b * dist u u' + dist r r') := by
  simp only [dist_eq_norm, stableForward_sub]
  apply (stableForward_norm_le A B a b ha hb hA hB 0 (w - w') (u - u') (r - r')).trans
  rw [norm_zero, max_eq_right (by positivity)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphContraction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A Banach contraction for the forward/backward recurrence

All inputs are explicit estimates on the two linear blocks and the two
nonlinear remainder maps.  This is the recurrence lemma used by `nl:graph`,
not an assumption of the spectral splitting or the stable graph itself.
The mixed block is small after weighting the finite-dimensional coordinates.
-/

open Set Metric

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem stableGraphMap_dist_le (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (hA : ∀ n, ‖A n‖ ≤ 1 / 8) (hB : ∀ n, ‖B n‖ ≤ 1 / 16)
    (R : F →L[ℝ] F) (hR : ‖R‖ ≤ 1) (w₀ : E)
    (N : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ E))
    (H : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ F))
    (x y : (ℕ →ᵇ E) × (ℕ →ᵇ F))
    (hN : dist (N x) (N y) ≤ (1 / 16 : ℝ) * dist x y)
    (hH : dist (H x) (H y) ≤ (1 / 16 : ℝ) * dist x y) :
    dist (stableGraphMap A B hA hB R hR w₀ N H x)
      (stableGraphMap A B hA hB R hR w₀ N H y) ≤ (1 / 2 : ℝ) * dist x y := by
  have hfst : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have hsnd : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  change max (dist _ _) (dist _ _) ≤ _
  apply max_le
  · apply (stableForward_dist_le A B (1 / 8) (1 / 16) (by norm_num) (by norm_num)
      hA hB w₀ x.1 y.1 x.2 y.2 (N x) (N y)).trans
    linarith
  · apply (stableBackward_dist_le R hR (H x) (H y)).trans
    nlinarith [show 0 ≤ dist x y from dist_nonneg]

omit [CompleteSpace E] in
theorem stableGraphMap_zero_bound (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (hA : ∀ n, ‖A n‖ ≤ 1 / 8) (hB : ∀ n, ‖B n‖ ≤ 1 / 16)
    (R : F →L[ℝ] F) (hR : ‖R‖ ≤ 1) (w₀ : E)
    (N : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ E))
    (H : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ F))
    (ε : ℝ) (hε : 0 ≤ ε) (hN : ‖N 0‖ ≤ ε) (hH : ‖H 0‖ ≤ ε) :
    ‖stableGraphMap A B hA hB R hR w₀ N H 0‖ ≤ ‖w₀‖ + 2 * ε := by
  change max ‖stableForward A B (1 / 8) (1 / 16) (by norm_num) (by norm_num)
      hA hB w₀ 0 0 (N 0)‖
    ‖stableBackward R hR (H 0)‖ ≤ _
  apply max_le
  · apply (stableForward_norm_le A B (1 / 8) (1 / 16) (by norm_num) (by norm_num)
      hA hB w₀ 0 0 (N 0)).trans
    simp only [norm_zero, mul_zero, zero_add]
    apply max_le <;> nlinarith [norm_nonneg w₀]
  · exact (norm_stableBackward_le R hR (H 0)).trans (by nlinarith [norm_nonneg w₀])

theorem exists_stableGraph_fixedPoint
    (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (hA : ∀ n, ‖A n‖ ≤ 1 / 8) (hB : ∀ n, ‖B n‖ ≤ 1 / 16)
    (R : F →L[ℝ] F) (hR : ‖R‖ ≤ 1) (w₀ : E)
    (N : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ E))
    (H : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ F))
    (ρ ε : ℝ) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hN : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      dist (N x) (N y) ≤ (1 / 16 : ℝ) * dist x y)
    (hH : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      dist (H x) (H y) ≤ (1 / 16 : ℝ) * dist x y)
    (hN0 : ‖N 0‖ ≤ ε) (hH0 : ‖H 0‖ ≤ ε)
    (hsmall : ‖w₀‖ + 2 * ε ≤ ρ / 2) :
    ∃ x : (ℕ →ᵇ E) × (ℕ →ᵇ F), ‖x‖ ≤ ρ ∧
      stableGraphMap A B hA hB R hR w₀ N H x = x ∧
      ‖x‖ ≤ 2 * (‖w₀‖ + 2 * ε) ∧
      (∀ y, ‖y‖ ≤ ρ → stableGraphMap A B hA hB R hR w₀ N H y = y → y = x) := by
  let P := stableGraphMap A B hA hB R hR w₀ N H
  have hzero : (0 : (ℕ →ᵇ E) × (ℕ →ᵇ F)) ∈ closedBall 0 ρ := by
    simpa only [mem_closedBall, dist_self] using hρ
  have hp0 : ‖P 0‖ ≤ ‖w₀‖ + 2 * ε := stableGraphMap_zero_bound A B hA hB R hR w₀
    N H ε hε hN0 hH0
  have hlip (x y : (ℕ →ᵇ E) × (ℕ →ᵇ F))
      (hx : x ∈ closedBall 0 ρ) (hy : y ∈ closedBall 0 ρ) :
      dist (P x) (P y) ≤ (1 / 2 : ℝ) * dist x y := by
    have hx' : ‖x‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hy
    exact stableGraphMap_dist_le A B hA hB R hR w₀ N H x y
      (hN x y hx' hy') (hH x y hx' hy')
  have hmap : MapsTo P (closedBall 0 ρ) (closedBall 0 ρ) := by
    intro x hx
    have hx' : ‖x‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hh := hlip x 0 hx hzero
    have ht := dist_triangle (P x) (P 0) 0
    simp only [mem_closedBall, dist_zero_right] at hh ht ⊢
    linarith
  have hcontract : ContractingWith (1 / 2)
      (hmap.restrict P (closedBall 0 ρ) (closedBall 0 ρ)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact hlip x.1 y.1 x.2 y.2
  obtain ⟨x, hx, hfix, _⟩ := hcontract.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hzero (edist_ne_top _ _)
  have hxnorm : ‖x‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hbound : ‖x‖ ≤ 2 * (‖w₀‖ + 2 * ε) := by
    have hh := hlip x 0 hx hzero
    have ht := dist_triangle (P x) (P 0) 0
    rw [hfix] at hh ht
    simp only [dist_zero_right] at hh ht
    linarith
  refine ⟨x, hxnorm, hfix, hbound, ?_⟩
  intro y hy hyfix
  change P y = y at hyfix
  have hyball : y ∈ closedBall 0 ρ := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hh := hlip y x hyball hx
  rw [hyfix, hfix] at hh
  exact dist_eq_zero.mp (by linarith [show 0 ≤ dist y x from dist_nonneg])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphRecurrence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The fixed sequence solves the original two recurrences

The backward sum telescopes in the neutral coordinate as well as in the
strictly expanding coordinates.  Removing the `2^n` weights recovers the
forward and unstable-coordinate equations and gives actual endpoint decay.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem stableBackward_recurrence (R : F →L[ℝ] F) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ F) (n : ℕ) :
    stableBackward R hR f n = R ((1 / 2 : ℝ) • stableBackward R hR f (n + 1) - f n) := by
  let t := fun n j : ℕ => (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))
  have hterm (j : ℕ) : t n (j + 1) = (1 / 2 : ℝ) • R (t (n + 1) j) := by
    dsimp [t]
    rw [pow_succ' R (j + 1), pow_succ]
    simp only [mul_apply_eq_comp, map_smul, smul_smul]
    rw [mul_comm ((1 / 2 : ℝ) ^ j) (1 / 2)]
    simp only [Nat.add_left_comm, Nat.add_comm]
  have hshift : (∑' j : ℕ, t n (j + 1)) =
      (1 / 2 : ℝ) • R (∑' j : ℕ, t (n + 1) j) := by
    rw [R.map_tsum (stableBackward_summable R hR f (n + 1)), ← tsum_const_smul'']
    exact tsum_congr hterm
  have hs := (stableBackward_summable R hR f n).tsum_eq_zero_add
  change (∑' j : ℕ, t n j) = t n 0 + ∑' j : ℕ, t n (j + 1) at hs
  rw [hshift] at hs
  have ht0 : t n 0 = R (f n) := by simp [t]
  rw [ht0] at hs
  change -(∑' j : ℕ, t n j) = R ((1 / 2 : ℝ) • -(∑' j : ℕ, t (n + 1) j) - f n)
  rw [hs]
  simp only [map_sub, map_smul, map_neg, smul_neg]
  abel

theorem stableBackward_unweighted_recurrence
    (R D : F →L[ℝ] F) (hR : ‖R‖ ≤ 1)
    (hinv : ∀ z : F, D (R z) = z) (f : ℕ →ᵇ F) (n : ℕ) :
    stableSequenceValue (stableBackward R hR f) (n + 1) =
      D (stableSequenceValue (stableBackward R hR f) n) + stableSequenceValue f n := by
  have h := congrArg D (stableBackward_recurrence R hR f n)
  rw [hinv] at h
  have hu : (1 / 2 : ℝ) • stableBackward R hR f (n + 1) =
      D (stableBackward R hR f n) + f n := by rw [h]; abel
  rw [stableSequenceValue_succ, hu]
  simp only [stableSequenceValue, map_smul, smul_add]

omit [CompleteSpace E] [CompleteSpace F] in
theorem stableForward_unweighted_recurrence
    (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E)
    (hfix : stableForward A B a b ha hb hA hB w₀ w u r = w) (n : ℕ) :
    stableSequenceValue w (n + 1) = A n (stableSequenceValue w n) +
      B n (stableSequenceValue u n) + stableSequenceValue r n := by
  have he := congrArg (fun x : ℕ →ᵇ E => x (n + 1)) hfix
  rw [stableForward_succ] at he
  rw [stableSequenceValue_succ, ← he]
  simp only [smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul,
    stableSequenceValue, map_smul, smul_add]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphReconstruction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Reconstructing the actual endpoint recurrence from graph coordinates

The frame and coordinate maps are explicit operators.  Their identities
ensure the projected stable recurrence stays in the correct kernel and the
two graph recurrences combine into the original nonlinear endpoint step.
No spectral estimates are assumed by this algebraic supporting lemma.
-/

open Filter Topology
open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableFrameProjection_coordinate (ζ : F →L[ℝ] E) (π : E →L[ℝ] F)
    (hπζ : ∀ u, π (ζ u) = u) (x : E) : π (stableFrameProjection ζ π x) = 0 := by
  change π (x - ζ (π x)) = 0
  rw [map_sub, hπζ, sub_self]

theorem stableFrameProjection_decomposition (ζ : F →L[ℝ] E) (π : E →L[ℝ] F) (x : E) :
    stableFrameProjection ζ π x + ζ (π x) = x := sub_add_cancel _ _

theorem stableFrameState_coordinate (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (w : ℕ → E) (u : ℕ → F) (hπζ : ∀ n v, π n (ζ n v) = v)
    (hw : ∀ n, π n (w n) = 0) (n : ℕ) : π n (stableFrameState ζ w u n) = u n := by
  simp only [stableFrameState, map_add, hw, hπζ, zero_add]

theorem stableFrame_forward_kernel (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (w : ℕ → E) (y : ℕ → E) (hπζ : ∀ n v, π n (ζ n v) = v)
    (hw₀ : π 0 (w 0) = 0)
    (hw : ∀ n, w (n + 1) = stableFrameProjection (ζ (n + 1)) (π (n + 1)) (y n)) :
    ∀ n, π n (w n) = 0 := by
  intro n
  cases n with
  | zero => exact hw₀
  | succ n =>
      rw [hw n]
      exact stableFrameProjection_coordinate _ _ (hπζ (n + 1)) _

theorem stableGraph_reconstruct_recurrence
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] E) (D : F →L[ℝ] F) (h : ℕ → E → E)
    (w : ℕ → E) (u : ℕ → F)
    (hπζ : ∀ n v, π n (ζ n v) = v) (hw₀ : π 0 (w 0) = 0)
    (hw : ∀ n, w (n + 1) = stableFrameProjection (ζ (n + 1)) (π (n + 1))
      (A n (stableFrameState ζ w u n) + h n (stableFrameState ζ w u n)))
    (hu : ∀ n, u (n + 1) = D (u n) +
      ((π (n + 1)).comp (A n) - D.comp (π n)) (stableFrameState ζ w u n) +
        π (n + 1) (h n (stableFrameState ζ w u n))) :
    ∀ n, stableFrameState ζ w u (n + 1) =
      A n (stableFrameState ζ w u n) + h n (stableFrameState ζ w u n) := by
  have hker : ∀ n, π n (w n) = 0 :=
    stableFrame_forward_kernel ζ π w
      (fun n => A n (stableFrameState ζ w u n) + h n (stableFrameState ζ w u n)) hπζ hw₀ hw
  have hcoord := stableFrameState_coordinate ζ π w u hπζ hker
  intro n
  have hu' : u (n + 1) = π (n + 1)
      (A n (stableFrameState ζ w u n) + h n (stableFrameState ζ w u n)) := by
    rw [hu n]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hcoord, map_add]
    abel
  change w (n + 1) + ζ (n + 1) (u (n + 1)) = _
  rw [hw n, hu']
  exact stableFrameProjection_decomposition _ _ _

theorem stableFrameState_norm_le (ζ : ℕ → F →L[ℝ] E) (w : ℕ → E) (u : ℕ → F)
    (C : ℝ) (hC : ∀ n, ‖ζ n‖ ≤ C) (n : ℕ) :
    ‖stableFrameState ζ w u n‖ ≤ ‖w n‖ + C * ‖u n‖ :=
  (norm_add_le _ _).trans (add_le_add le_rfl
    (((ζ n).le_opNorm (u n)).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))))

theorem stableFrameState_weighted_norm_le (ζ : ℕ → F →L[ℝ] E)
    (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (C : ℝ) (hC : ∀ n, ‖ζ n‖ ≤ C) (n : ℕ) :
    ‖stableFrameState ζ (stableSequenceValue w) (stableSequenceValue u) n‖ ≤
      (1 / 2 : ℝ) ^ n * (‖w‖ + C * ‖u‖) := by
  have hC0 : 0 ≤ C := (norm_nonneg (ζ 0)).trans (hC 0)
  apply (stableFrameState_norm_le ζ (stableSequenceValue w) (stableSequenceValue u) C hC n).trans
  calc
    _ ≤ (1 / 2 : ℝ) ^ n * ‖w‖ + C * ((1 / 2 : ℝ) ^ n * ‖u‖) :=
      add_le_add (norm_stableSequenceValue_le w n)
        (mul_le_mul_of_nonneg_left (norm_stableSequenceValue_le u n) hC0)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphFrameBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded frame normalization for the concrete torus blocks

The stable estimate in the manuscript is only on the coordinate kernel.
Precomposing with the bounded stable projection gives the whole-space
block used by the sequence contraction.  Scaling the finite-dimensional
frame makes the mixed block small without changing that projection.
-/

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableFrameProjection_eq_self (ζ : F →L[ℝ] E) (π : E →L[ℝ] F)
    (v : E) (hv : π v = 0) : stableFrameProjection ζ π v = v := by
  change v - ζ (π v) = v
  rw [hv, map_zero, sub_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Almost-sure Sobolev summability of the Gaussian Fourier coefficients

The underlying independent coefficients are constructed using Mathlib's
countable product measure. Their weighted square sum is almost surely finite
at the exact threshold `α > k + 6` from Corollary 1.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DefocusingNLS

instance instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw : IsProbabilityMeasure fourierGaussianLaw := by
  unfold fourierGaussianLaw
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingScaleTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Canonical transfer between expanding-torus norms

The transfer keeps the physical Fourier coefficients in normalized coordinates
and has the exact growth bound `(M / L)^a` when `1 ≤ L ≤ M`.
-/

open scoped ENNReal

namespace DefocusingNLS

private theorem expandingCoefficient_injective (a k L : ℝ) (hL : 1 ≤ L) :
    Function.Injective (expandingFourierCoefficient a k L) := by
  intro f g h
  ext n
  have hn := congrFun h n
  have he := congrArg (fun z : ℂ => (expandingSobolevWeight a k L n : ℂ) * z) hn
  simpa only [weight_mul_expandingFourierCoefficient a k L hL] using he

@[simp] theorem expandingScaleTransfer_self (a k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) :
    expandingScaleTransfer a k L L ha hk hL le_rfl = ContinuousLinearMap.id ℂ FourierL2 := by
  apply ContinuousLinearMap.ext
  intro f
  apply expandingCoefficient_injective a k L hL
  funext n
  exact expandingScaleTransfer_coefficient a k L L ha hk hL le_rfl f n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeStep
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact free step on expanding tori

This is the normalized-coordinate form of manuscript (lin:free-flow),
including the amplitude and the change from `Y_L` to `Y_(L exp(s/2))`.
-/

namespace DefocusingNLS

theorem expandingRadius_add (L s t : ℝ) :
    expandingRadius (expandingRadius L s) t = expandingRadius L (s + t) := by
  unfold expandingRadius
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem expandingFreeAmplitude_add (a b s t : ℝ) :
    expandingFreeAmplitude a b (s + t) =
      expandingFreeAmplitude a b s * expandingFreeAmplitude a b t := by
  unfold expandingFreeAmplitude
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expandingFreeTime_add (L s t : ℝ) (hL : 1 ≤ L) :
    expandingFreeTime L (s + t) =
      expandingFreeTime L s + expandingFreeTime (expandingRadius L s) t := by
  have hR : expandingRadius L s ^ (-2 : ℝ) = L ^ (-2 : ℝ) * Real.exp (-s) := by
    unfold expandingRadius
    rw [Real.mul_rpow (by linarith : 0 ≤ L) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  unfold expandingFreeTime
  rw [hR, neg_add, Real.exp_add]
  ring

theorem expandingFourierCoefficient_schrodingerFlow (a k L t : ℝ)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (schrodingerFlow t f) n =
      schrodingerMultiplier t n * expandingFourierCoefficient a k L f n := by
  simp only [expandingFourierCoefficient, schrodingerFlow_apply]
  ring

/-- The physical coefficients have exactly the phase in the manuscript's free formula. -/
theorem expandingFreeStep_coefficient (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L s)
        (expandingFreeStep a b k L s ha hk hL hs f) n =
      expandingFreeAmplitude a b s * schrodingerMultiplier (expandingFreeTime L s) n *
        expandingFourierCoefficient a k L f n := by
  rw [expandingFreeStep_apply, expandingFourierCoefficient_smul,
    expandingScaleTransfer_coefficient, expandingFourierCoefficient_schrodingerFlow, mul_assoc]

@[simp] theorem expandingFreeStep_zero (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) :
    expandingFreeStep a b k L 0 ha hk hL le_rfl = ContinuousLinearMap.id ℂ FourierL2 := by
  ext f n
  simp [expandingFreeStep, expandingFreeAmplitude, expandingFreeTime, expandingRadius]

private theorem freeStep_coefficients_injective (a k L : ℝ) (hL : 1 ≤ L) :
    Function.Injective (expandingFourierCoefficient a k L) := by
  intro f g h
  ext n
  have hn := congrArg (fun z : ℂ => (expandingSobolevWeight a k L n : ℂ) * z)
    (congrFun h n)
  simpa only [weight_mul_expandingFourierCoefficient a k L hL] using hn

/-- The free steps form the forward propagator on the moving family of tori. -/
theorem expandingFreeStep_add (a b k L s t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expandingFreeStep a b k (expandingRadius L s) t ha hk
        (hL.trans (expandingRadius_ge L s hL hs)) ht).comp
      (expandingFreeStep a b k L s ha hk hL hs) =
      expandingFreeStep a b k L (s + t) ha hk hL (add_nonneg hs ht) := by
  apply ContinuousLinearMap.ext
  intro f
  apply freeStep_coefficients_injective a k (expandingRadius L (s + t))
    (hL.trans (expandingRadius_ge L (s + t) hL (add_nonneg hs ht)))
  funext n
  change expandingFourierCoefficient a k (expandingRadius L (s + t))
    (expandingFreeStep a b k (expandingRadius L s) t ha hk
      (hL.trans (expandingRadius_ge L s hL hs)) ht
        (expandingFreeStep a b k L s ha hk hL hs f)) n = _
  calc
    _ = expandingFreeAmplitude a b t *
        schrodingerMultiplier (expandingFreeTime (expandingRadius L s) t) n *
          expandingFourierCoefficient a k (expandingRadius L s)
            (expandingFreeStep a b k L s ha hk hL hs f) n := by
      simpa only [expandingRadius_add] using
        expandingFreeStep_coefficient a b k (expandingRadius L s) t ha hk
          (hL.trans (expandingRadius_ge L s hL hs)) ht
          (expandingFreeStep a b k L s ha hk hL hs f) n
    _ = expandingFreeAmplitude a b (s + t) *
        schrodingerMultiplier (expandingFreeTime L (s + t)) n *
          expandingFourierCoefficient a k L f n := by
      rw [expandingFreeStep_coefficient, expandingFreeAmplitude_add,
        expandingFreeTime_add L s t hL, schrodingerMultiplier_add]
      ring
    _ = _ := (expandingFreeStep_coefficient a b k L (s + t) ha hk hL
      (add_nonneg hs ht) f n).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusDiscreteRadius
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Equal similarity-time steps in the actual expanding radii -/

open scoped NNReal

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem expandingDiscreteRadius_ge (L : Radius) (T : ℝ≥0) (n : ℕ) :
    L.1 ≤ (expandingDiscreteRadius L T n).1 :=
  expandingRadius_ge L.1 _ L.2 (mul_nonneg (Nat.cast_nonneg n) T.2)

theorem expandingDiscreteRadius_succ (L : Radius) (T : ℝ≥0) (n : ℕ) :
    torusEndpointRadius T (expandingDiscreteRadius L T n) =
      expandingDiscreteRadius L T (n + 1) := by
  apply Subtype.ext
  change expandingRadius (expandingRadius L.1 ((n : ℝ) * T)) T =
    expandingRadius L.1 (((n + 1 : ℕ) : ℝ) * T)
  rw [expandingRadius_add]
  congr 1
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelRestart
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Restarting the inhomogeneous moving-scale evolution

Splitting the Duhamel integral gives the exact restart identity at the
larger radius `L exp(s/2)`.  This permits uniform short slabs to be joined.
-/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingDuhamel_eq_intervalIntegral (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t) (r : ℝ → FourierL2) :
    expandingDuhamel a b k L ha hk hL t r =
      ∫ τ in 0..t, expandingDuhamelIntegrand a b k L ha hk hL t r τ := by
  rw [expandingDuhamel, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]

private theorem expandingFreeStep_after_kernel (a b k L s t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (r : ℝ → FourierL2) (τ : ℝ) (hτ : τ ∈ Icc 0 s) :
    expandingFreeStep a b k (expandingRadius L s) t ha hk
      (hL.trans (expandingRadius_ge L s hL hs)) ht
      (expandingDuhamelIntegrand a b k L ha hk hL s r τ) =
        expandingDuhamelIntegrand a b k L ha hk hL (s + t) r τ := by
  change 0 ≤ τ ∧ τ ≤ s at hτ
  have hτ' : τ ∈ Icc 0 (s + t) := ⟨hτ.1, by linarith [hτ.2]⟩
  rw [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ,
    expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ']
  have hR : expandingRadius (expandingRadius L τ) (s - τ) = expandingRadius L s := by
    rw [expandingRadius_add]
    congr 1
    ring
  have hd : (s - τ) + t = (s + t) - τ := by ring
  have h := congrArg (fun A : FourierL2 →L[ℂ] FourierL2 => A (r τ))
    (expandingFreeStep_add a b k (expandingRadius L τ) (s - τ) t ha hk
      (hL.trans (expandingRadius_ge L τ hL hτ.1)) (sub_nonneg.mpr hτ.2) ht)
  simp only [ContinuousLinearMap.comp_apply] at h
  simpa only [hR, hd] using h

private theorem expanding_shifted_kernel (a b k L s t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (r : ℝ → FourierL2) (τ : ℝ) (hτ : τ ∈ Icc 0 t) :
    expandingDuhamelIntegrand a b k L ha hk hL (s + t) r (s + τ) =
      expandingDuhamelIntegrand a b k (expandingRadius L s) ha hk
        (hL.trans (expandingRadius_ge L s hL hs)) t (fun u => r (s + u)) τ := by
  change 0 ≤ τ ∧ τ ≤ t at hτ
  have hτ' : s + τ ∈ Icc 0 (s + t) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ',
    expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ]
  congr 2
  · exact (expandingRadius_add L s τ).symm
  · ring

/-- Exact inhomogeneous restart, with the radius advanced at the restart time. -/
theorem expandingDuhamel_restart (a b k L s t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 (s + t))) :
    expandingDuhamel a b k L ha hk hL (s + t) r =
      expandingFreeStep a b k (expandingRadius L s) t ha hk
        (hL.trans (expandingRadius_ge L s hL hs)) ht
        (expandingDuhamel a b k L ha hk hL s r) +
      expandingDuhamel a b k (expandingRadius L s) ha hk
        (hL.trans (expandingRadius_ge L s hL hs)) t (fun u => r (s + u)) := by
  let F := expandingDuhamelIntegrand a b k L ha hk hL (s + t) r
  have hs' : s ≤ s + t := by linarith
  have hr₀ : ContinuousOn r (Icc 0 s) := hr.mono (Icc_subset_Icc le_rfl hs')
  have hc : ContinuousOn F (Icc 0 (s + t)) :=
    continuousOn_expandingDuhamelIntegrand a b k L ha hk hL (s + t) r hr
  have h₁ : IntervalIntegrable F volume 0 s :=
    (hc.mono (Icc_subset_Icc le_rfl hs')).intervalIntegrable_of_Icc hs
  have h₂ : IntervalIntegrable F volume s (s + t) :=
    (hc.mono (Icc_subset_Icc hs le_rfl)).intervalIntegrable_of_Icc hs'
  have hfirst : (∫ τ in 0..s, F τ) =
      expandingFreeStep a b k (expandingRadius L s) t ha hk
        (hL.trans (expandingRadius_ge L s hL hs)) ht
        (expandingDuhamel a b k L ha hk hL s r) := by
    rw [expandingDuhamel_eq_intervalIntegral a b k L s ha hk hL hs r,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _
        ((continuousOn_expandingDuhamelIntegrand a b k L ha hk hL s r hr₀).intervalIntegrable_of_Icc hs)]
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le hs] at hτ
    exact (expandingFreeStep_after_kernel a b k L s t ha hk hL hs ht r τ hτ).symm
  have hsecond : (∫ τ in s..s + t, F τ) =
      expandingDuhamel a b k (expandingRadius L s) ha hk
        (hL.trans (expandingRadius_ge L s hL hs)) t (fun u => r (s + u)) := by
    have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := t) F s
    simp only [add_zero] at hshift
    rw [← hshift, expandingDuhamel_eq_intervalIntegral a b k (expandingRadius L s) t ha hk
      (hL.trans (expandingRadius_ge L s hL hs)) ht]
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    exact expanding_shifted_kernel a b k L s t ha hk hL hs r τ hτ
  rw [expandingDuhamel_eq_intervalIntegral a b k L (s + t) ha hk hL (add_nonneg hs ht),
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hfirst, hsecond]

/-- Restarting a mild trajectory preserves its actual forcing and advances the radius. -/
theorem expandingMild_restart (a b k L s t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 (s + t))) (u₀ : FourierL2) :
    expandingFreeStep a b k L (s + t) ha hk hL (add_nonneg hs ht) u₀ +
      expandingDuhamel a b k L ha hk hL (s + t) r =
    expandingFreeStep a b k (expandingRadius L s) t ha hk
      (hL.trans (expandingRadius_ge L s hL hs)) ht
      (expandingFreeStep a b k L s ha hk hL hs u₀ +
        expandingDuhamel a b k L ha hk hL s r) +
    expandingDuhamel a b k (expandingRadius L s) ha hk
      (hL.trans (expandingRadius_ge L s hL hs)) t (fun u => r (s + u)) := by
  rw [expandingDuhamel_restart a b k L s t ha hk hL hs ht r hr, map_add]
  have h := congrArg (fun A : FourierL2 →L[ℂ] FourierL2 => A u₀)
    (expandingFreeStep_add a b k L s t ha hk hL hs ht)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffMovingPath
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual cutoff profiles and residuals along the expanding radius

The sampled profile and its exact PDE residual are continuous histories on
any finite time slab.  The residual decay retains the starting-scale factor.
-/

open Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

theorem expandingRadius_residual_power (a L t : ℝ) (hL : 0 < L) :
    (expandingRadius L t) ^ (-2 - a) =
      L ^ (-2 - a) * Real.exp (-(2 + a) * t / 2) := by
  unfold expandingRadius
  rw [Real.mul_rpow hL.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ContinuousTorusDiscreteData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous linear data along the expanding discrete orbit -/

open scoped NNReal

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem continuous_expandingDiscreteRadius (T : ℝ≥0) (n : ℕ) :
    Continuous (fun L : Radius => expandingDiscreteRadius L T n) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.mul continuous_const

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ContinuousTorusCoordinateData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous linear data retaining the original torus coordinate map -/

open scoped NNReal

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_torusCoordinateData_discrete {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ≥0) (A : Radius → FourierL2 →L[ℝ] FourierL2)
    (κ : Radius → FourierL2 →L[ℝ] F)
    (h : HasContinuousTorusCoordinateData (F := F) T A κ) :
    ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ,
      ∃ ζ : Radius → ℕ → F →L[ℝ] FourierL2,
      ∃ π : Radius → ℕ → FourierL2 →L[ℝ] F,
      (∀ L n, π L n = K • κ (expandingDiscreteRadius L T n)) ∧
      ∃ D R : F →L[ℝ] F, (∀ v, D (R v) = v) ∧ ‖R‖ ≤ 1 ∧
        (∀ n, ContinuousOn (fun L => ζ L n) {L : Radius | L₀ ≤ L.1}) ∧
        (∀ n, Continuous (fun p : Radius × FourierL2 => π p.1 n p.2)) ∧
        ∀ L : Radius, L₀ ≤ L.1 →
          (∀ n v, π L n (ζ L n v) = v) ∧
          (∀ n, ‖ζ L n‖ ≤ 1) ∧ (∀ n, ‖π L n‖ ≤ C) ∧
          (∀ n, ‖stableFrameProjection (ζ L n) (π L n)‖ ≤ C) ∧
          (∀ n, ‖stableProjectedBlock (ζ L n) (ζ L (n + 1)) (π L n) (π L (n + 1))
            (A (expandingDiscreteRadius L T n))‖ ≤ 1 / 8) ∧
          (∀ n, ‖stableMixedBlock (ζ L n) (ζ L (n + 1)) (π L (n + 1))
            (A (expandingDiscreteRadius L T n))‖ ≤ 1 / 16) ∧
          (∀ n, ‖(π L (n + 1)).comp (A (expandingDiscreteRadius L T n)) -
            D.comp (π L n)‖ ≤ ε) := by
  obtain ⟨K, hK, C, hC, Lb, ζ, D, R, hinv, hR, hframe, hbound, hdefect, hζc, hπc⟩ := h
  let π := fun L => K • κ L
  refine ⟨K, hK, C, hC, ?_⟩
  intro ε hε
  obtain ⟨L₀, hLb, hεL⟩ := hdefect ε hε
  refine ⟨L₀, (fun L n => ζ (expandingDiscreteRadius L T n)),
    (fun L n => π (expandingDiscreteRadius L T n)), (fun _ _ => rfl), D, R, hinv, hR, ?_, ?_, ?_⟩
  · intro n
    exact hζc.comp (continuous_expandingDiscreteRadius T n).continuousOn
      (fun L hL => hLb.trans (hL.trans (expandingDiscreteRadius_ge L T n)))
  · intro n
    exact hπc.comp (((continuous_expandingDiscreteRadius T n).comp continuous_fst).prodMk
      continuous_snd)
  · intro L hL
    have hn (n : ℕ) : L₀ ≤ (expandingDiscreteRadius L T n).1 :=
      hL.trans (expandingDiscreteRadius_ge L T n)
    have hb (n : ℕ) := hbound (expandingDiscreteRadius L T n) (hLb.trans (hn n))
    refine ⟨(fun n => hframe _ (hLb.trans (hn n))), (fun n => (hb n).1),
      (fun n => (hb n).2.1), (fun n => (hb n).2.2.1), ?_, ?_, ?_⟩
    · intro n
      simpa only [expandingDiscreteRadius_succ] using (hb n).2.2.2.1
    · intro n
      simpa only [expandingDiscreteRadius_succ] using (hb n).2.2.2.2
    · intro n
      simpa only [expandingDiscreteRadius_succ] using hεL _ (hn n)


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeightedLocal
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local estimates for the exponentially weighted Picard map

The Lipschitz estimate is needed only along the two paths being compared.
This permits the polynomial nonlinearity to be used on a bounded path ball
without replacing it by a globally Lipschitz map.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingBieleckiPicard_pair_dist_le (a b k L T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (hη : 0 < η)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (K : ℝ) (hK : 0 ≤ K) (u v : C(Icc (0 : ℝ) T, FourierL2))
    (hF : ∀ t,
      ‖F (t, expandingTimeWeight T η u t) - F (t, expandingTimeWeight T η v t)‖ ≤
        K * ‖expandingTimeWeight T η u t - expandingTimeWeight T η v t‖) :
    dist (expandingBieleckiPicard a b k L T η ha hk hL hT F u₀ u)
      (expandingBieleckiPicard a b k L T η ha hk hL hT F u₀ v) ≤ K / η * dist u v := by
  apply (ContinuousMap.dist_le (mul_nonneg (div_nonneg hK hη.le) dist_nonneg)).2
  intro t
  let ru := expandingBieleckiHistory T η hT F u
  let rv := expandingBieleckiHistory T η hT F v
  have hru : Continuous ru := continuous_expandingBieleckiHistory T η hT F u
  have hrv : Continuous rv := continuous_expandingBieleckiHistory T η hT F v
  have hbound : ∀ τ ∈ Icc (0 : ℝ) t, ‖ru τ - rv τ‖ ≤ (K * dist u v) * Real.exp (η * τ) := by
    intro τ hτ
    let τ' : Icc (0 : ℝ) T := ⟨τ, hτ.1, hτ.2.trans t.2.2⟩
    have hτT : τ ∈ Icc 0 T := τ'.2
    have hnorm : ‖expandingTimeWeight T η u (projIcc 0 T hT τ) -
        expandingTimeWeight T η v (projIcc 0 T hT τ)‖ ≤
        Real.exp (η * τ) * dist u v := by
      rw [projIcc_of_mem _ hτT]
      change ‖Real.exp (η * τ) • u τ' - Real.exp (η * τ) • v τ'‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := u) (g := v) τ')
        (Real.exp_pos _).le
    change ‖F (projIcc 0 T hT τ, _) - F (projIcc 0 T hT τ, _)‖ ≤ _
    calc
      _ ≤ K * ‖expandingTimeWeight T η u (projIcc 0 T hT τ) -
          expandingTimeWeight T η v (projIcc 0 T hT τ)‖ := hF _
      _ ≤ K * (Real.exp (η * τ) * dist u v) := mul_le_mul_of_nonneg_left hnorm hK
      _ = _ := by ring
  have hb := expandingDuhamel_weighted_norm_le a b k L η t (K * dist u v)
    ha hk hL hη t.2.1 (mul_nonneg hK dist_nonneg) (fun τ => ru τ - rv τ) hbound
  change dist
    (Real.exp (-η * t) • (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t ru))
    (Real.exp (-η * t) • (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t rv)) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    ← expandingDuhamel_sub a b k L ha hk hL t ru rv hru.continuousOn hrv.continuousOn]
  exact hb.trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStepForcing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual sampled cutoff supplies the nonlinear step data

The profile is a forced nonlinear mild solution.  Its forcing is exactly
minus `i` times the sampled cutoff residual, with the required uniform
`L^(-2-a)` bound.
-/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

theorem exists_cutoffResidual_small_scale (a C δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ (-2 - a) ≤ δ := by
  have ht : Tendsto (fun L : ℝ => C * L ^ (-2 - a)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 2 + a by linarith)).const_mul C
    simpa only [show -(2 + a) = -2 - a by ring, mul_zero] using h
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨max 1 L₀, le_max_left _ _, ?_⟩
  intro L hL
  exact (hL₀ L ((le_max_right _ _).trans hL)).le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity from uniformly contracting iterates

Only continuity of the observed finite iterates is required.  In the stable
graph application the observation is a single coordinate, whose continuity
comes from strong Fourier continuity and uniformly convergent backward tails.
Operator-norm continuity of the free Schrödinger group is unnecessary.
-/

open Filter Topology

open scoped BoundedContinuousFunction

namespace DefocusingNLS

theorem continuous_contraction_observation
    {P X Y : Type*} [TopologicalSpace P] [NormedAddCommGroup X] [PseudoMetricSpace Y]
    (T : P → X → X) (z : P → X) (observe : X → Y)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hmap : ∀ p x, ‖x‖ ≤ ρ → ‖T p x‖ ≤ ρ)
    (hcontract : ∀ p x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      dist (T p x) (T p y) ≤ (1 / 2 : ℝ) * dist x y)
    (hz : ∀ p, T p (z p) = z p) (hzbound : ∀ p, ‖z p‖ ≤ ρ)
    (hobserve : ∀ x y, dist (observe x) (observe y) ≤ dist x y)
    (hiterate : ∀ n : ℕ, Continuous (fun p => observe ((T p)^[n] 0))) :
    Continuous (fun p => observe (z p)) := by
  have hi : ∀ n : ℕ, ∀ p : P, ‖(T p)^[n] 0‖ ≤ ρ ∧
      dist ((T p)^[n] 0) (z p) ≤ (1 / 2 : ℝ) ^ n * ρ := by
    intro n
    induction n with
    | zero =>
        intro p
        simpa only [Function.iterate_zero_apply, norm_zero, dist_zero_left, pow_zero,
          one_mul] using And.intro hρ (hzbound p)
    | succ n ih =>
        intro p
        obtain ⟨hnorm, hdist⟩ := ih p
        rw [Function.iterate_succ_apply']
        refine ⟨hmap p _ hnorm, ?_⟩
        calc
          dist (T p ((T p)^[n] 0)) (z p) =
              dist (T p ((T p)^[n] 0)) (T p (z p)) := by rw [hz]
          _ ≤ (1 / 2 : ℝ) * dist ((T p)^[n] 0) (z p) :=
            hcontract p _ _ hnorm (hzbound p)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ρ) :=
            mul_le_mul_of_nonneg_left hdist (by norm_num)
          _ = (1 / 2 : ℝ) ^ (n + 1) * ρ := by rw [pow_succ]; ring
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ρ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ρ
  have hu : TendstoUniformly (fun n p => observe ((T p)^[n] 0))
      (fun p => observe (z p)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn p
    calc
      dist (observe (z p)) (observe ((T p)^[n] 0)) ≤ dist (z p) ((T p)^[n] 0) :=
        hobserve _ _
      _ = dist ((T p)^[n] 0) (z p) := dist_comm _ _
      _ ≤ (1 / 2 : ℝ) ^ n * ρ := (hi n p).2
      _ < ε := hn
  exact hu.continuous (Eventually.of_forall hiterate).frequently

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphWeightedSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Endpoint remainders define bounded weighted sequence sources

The zero-data remainder decays geometrically along the expanding radii.
Pointwise Lipschitz bounds on a small state ball therefore give a bounded
Lipschitz map on the weighted sequence ball.  The extension outside that
ball is used only to supply a total function to the local contraction.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem stableWeightedSourceTerm_dist_le (f : ℕ → V → W)
    (ρ η : ℝ) (hη : 0 ≤ η)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (x y : ℕ →ᵇ V) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (n : ℕ) :
    dist (stableWeightedSourceTerm f x n) (stableWeightedSourceTerm f y n) ≤
      η * dist x y := by
  have hf := hlip n _ _ (stableSequenceValue_norm_le ρ x hx n)
    (stableSequenceValue_norm_le ρ y hy n)
  have hv : ‖stableSequenceValue x n - stableSequenceValue y n‖ ≤
      (1 / 2 : ℝ) ^ n * dist x y := by
    rw [stableSequenceValue, stableSequenceValue, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist n) (by positivity)
  have hcancel : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [dist_eq_norm]
  unfold stableWeightedSourceTerm
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ n * (η * ‖stableSequenceValue x n - stableSequenceValue y n‖) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ (2 : ℝ) ^ n * (η * ((1 / 2 : ℝ) ^ n * dist x y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hη) (by positivity)
    _ = η * dist x y * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by ring
    _ = η * dist x y := by rw [hcancel, mul_one]

theorem stableWeightedSource_norm_le (f : ℕ → V → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n) (x : ℕ →ᵇ V) (hx : ‖x‖ ≤ ρ) :
    ‖stableWeightedSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero x‖ ≤ η * ‖x‖ + ε := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro n
  simpa only [stableWeightedSource, dite_eq_left hx,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] using
    stableWeightedSourceTerm_bound f ρ η ε r hρ hη hε hr hrsmall hlip hzero x hx n

theorem stableWeightedSource_dist_le (f : ℕ → V → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n) (x y : ℕ →ᵇ V)
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    dist (stableWeightedSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero x)
      (stableWeightedSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero y) ≤ η * dist x y := by
  apply (BoundedContinuousFunction.dist_le (mul_nonneg hη dist_nonneg)).2
  intro n
  simpa only [stableWeightedSource, dite_eq_left hx, dite_eq_left hy,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] using
    stableWeightedSourceTerm_dist_le f ρ η hη hlip x y hx hy n

section Pair

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem norm_stablePairSequence_le (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) :
    ‖stablePairSequence x‖ ≤ ‖x‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg x)).2
  intro n
  change max ‖x.1 n‖ ‖x.2 n‖ ≤ ‖x‖
  exact max_le ((x.1.norm_coe_le_norm n).trans (norm_fst_le x))
    ((x.2.norm_coe_le_norm n).trans (norm_snd_le x))

theorem stablePairSequence_dist_le (x y : (ℕ →ᵇ E) × (ℕ →ᵇ F)) :
    dist (stablePairSequence x) (stablePairSequence y) ≤ dist x y := by
  apply (BoundedContinuousFunction.dist_le dist_nonneg).2
  intro n
  change max (dist (x.1 n) (y.1 n)) (dist (x.2 n) (y.2 n)) ≤ dist x y
  exact max_le
    ((BoundedContinuousFunction.dist_coe_le_dist n).trans (le_max_left _ _))
    ((BoundedContinuousFunction.dist_coe_le_dist n).trans (le_max_right _ _))

end Pair

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStepRemainder
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual cutoff-step estimates in weighted sequence form

These adapters use exactly the remainder bounds proved for the sampled
nonlinear step.  The exponent along `L exp(nM/2)` is geometric, and the small
Lipschitz constant is obtained by first reducing the state ball and then
increasing the starting radius.  The step maps themselves are not assumed
to be spectral projections or a stable graph.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

theorem expandingRadius_discrete_residual (a L M : ℝ) (hL : 0 < L) (n : ℕ) :
    (expandingRadius L ((n : ℝ) * M)) ^ (-2 - a) =
      L ^ (-2 - a) * (Real.exp (-(2 + a) * M / 2)) ^ n := by
  rw [expandingRadius_residual_power a L _ hL, ← Real.exp_nat_mul]
  congr 2
  ring

theorem exists_cutoffStep_geometric_ratio (a : ℝ) (ha : 0 < a) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      2 * Real.exp (-(2 + a) * M / 2) ≤ 1 / 2 := by
  let M₀ := 2 * Real.log 4 / (2 + a)
  have hd : 0 < 2 + a := by linarith
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hM₀ : 0 < M₀ := by dsimp [M₀] <;> positivity
  refine ⟨M₀, hM₀, ?_⟩
  intro M hM
  have heq : (2 + a) * M₀ = 2 * Real.log 4 := by
    dsimp [M₀]
    field_simp [hd.ne']
  have hp : Real.log 4 ≤ (2 + a) * M / 2 := by
    have h := mul_le_mul_of_nonneg_left hM hd.le
    nlinarith
  have he := Real.exp_le_exp.mpr (neg_le_neg hp)
  have hv : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [hv] at he
  have hi : -(2 + a) * M / 2 = -((2 + a) * M / 2) := by ring
  rw [hi]
  linarith

theorem cutoffRemainderExtension_lipschitz {V : Type*} [NormedAddCommGroup V]
    (a L M δ ρ C : ℝ) (hL : 0 < L) (hM : 0 ≤ M) (ha : 0 < a)
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hC : 0 ≤ C)
    (h : ℕ → {v : V // ‖v‖ ≤ δ} → V)
    (hlip : ∀ n d, 0 < d → d ≤ δ → ∀ v w,
      ‖v.1‖ ≤ d → ‖w.1‖ ≤ d → ‖h n v - h n w‖ ≤
        C * (d + (expandingRadius L ((n : ℝ) * M)) ^ (-2 - a)) * ‖v.1 - w.1‖) :
    ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ →
      ‖cutoffRemainderExtension δ h n v - cutoffRemainderExtension δ h n w‖ ≤
        (C * (ρ + L ^ (-2 - a))) * ‖v - w‖ := by
  intro n v w hv hw
  have hgeo : (Real.exp (-(2 + a) * M / 2)) ^ n ≤ 1 :=
    pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by
      have hp := mul_nonneg (show 0 ≤ 2 + a by linarith) hM
      nlinarith))
  have hpow : (expandingRadius L ((n : ℝ) * M)) ^ (-2 - a) ≤ L ^ (-2 - a) := by
    rw [expandingRadius_discrete_residual a L M hL n]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hL.le _) hgeo
  have hvδ := hv.trans hρδ
  have hwδ := hw.trans hρδ
  simp only [cutoffRemainderExtension, dite_eq_left hvδ, dite_eq_left hwδ]
  exact (hlip n ρ hρ hρδ ⟨v, hvδ⟩ ⟨w, hwδ⟩ hv hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hpow) hC) (norm_nonneg _))

theorem cutoffRemainderExtension_zero_bound {V : Type*} [NormedAddCommGroup V]
    (a L M δ C : ℝ) (hL : 0 < L) (hδ : 0 ≤ δ)
    (h : ℕ → {v : V // ‖v‖ ≤ δ} → V)
    (hzero : ∀ n z, z.1 = 0 → ‖h n z‖ ≤
      C * (expandingRadius L ((n : ℝ) * M)) ^ (-2 - a)) :
    ∀ n, ‖cutoffRemainderExtension δ h n 0‖ ≤
      (C * L ^ (-2 - a)) * (Real.exp (-(2 + a) * M / 2)) ^ n := by
  intro n
  have h0 : ‖(0 : V)‖ ≤ δ := by simpa only [norm_zero] using hδ
  rw [cutoffRemainderExtension, dite_eq_left h0]
  simpa only [expandingRadius_discrete_residual a L M hL n, mul_assoc] using
    hzero n ⟨0, h0⟩ rfl

theorem exists_cutoffRemainder_small_lipschitz (a C δ η : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ρ L₀ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ 1 ≤ L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → C * (ρ + L ^ (-2 - a)) ≤ η := by
  let ρ := min δ (η / (4 * (C + 1)))
  have hρ : 0 < ρ := lt_min hδ (by positivity)
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρsmall : C * ρ ≤ η / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp
      (show ρ ≤ η / (4 * (C + 1)) from min_le_right _ _)
    nlinarith [mul_nonneg hC hρ.le]
  obtain ⟨L₀, hL₀, hlarge⟩ := exists_cutoffResidual_small_scale a C (η / 2) ha (by positivity)
  refine ⟨ρ, L₀, hρ, hρδ, hL₀, ?_⟩
  intro L hL
  have h := hlarge L hL
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffRemainderContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of the remainder extension on the smaller contraction ball -/

namespace DefocusingNLS

theorem continuous_cutoffRemainderExtension_on_ball
    {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V]
    (δ r : ℝ) (hrδ : r ≤ δ)
    (h : P → ℕ → {v : V // ‖v‖ ≤ δ} → V)
    (hc : ∀ n, Continuous (fun q : P × {v : V // ‖v‖ ≤ δ} => h q.1 n q.2)) (n : ℕ) :
    Continuous (fun q : P × {v : V // ‖v‖ ≤ r} =>
      cutoffRemainderExtension δ (h q.1) n q.2.1) := by
  have he : (fun q : P × {v : V // ‖v‖ ≤ r} =>
      cutoffRemainderExtension δ (h q.1) n q.2.1) =
      (fun q => h q.1 n ⟨q.2.1, q.2.2.trans hrδ⟩) := by
    funext q
    simp only [cutoffRemainderExtension, dite_eq_left (q.2.2.trans hrδ)]
  rw [he]
  exact (hc n).comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableCoordinateBackwardBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # An explicit bound on the initial finite coordinate of a decaying orbit -/

open Filter Topology

namespace DefocusingNLS

theorem stableCoordinate_initial_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : F →L[ℝ] F) (hR : ‖R‖ ≤ 1)
    (u f : ℕ → F) (B E : ℝ) (hE : 0 ≤ E)
    (hu : ∀ n, ‖u n‖ ≤ B * (1 / 2 : ℝ) ^ n)
    (hf : ∀ n, ‖f n‖ ≤ E * (1 / 2 : ℝ) ^ n)
    (hrec : ∀ n, u n = R (u (n + 1) - f n)) :
    ‖u 0‖ ≤ 2 * E := by
  have hs (n : ℕ) : ‖u n‖ ≤ ‖u (n + 1)‖ + ‖f n‖ := by
    rw [hrec n]
    have hb : ‖R (u (n + 1) - f n)‖ ≤ ‖u (n + 1) - f n‖ := by
      simpa only [one_mul] using R.le_of_opNorm_le hR (u (n + 1) - f n)
    exact hb.trans (norm_sub_le _ _)
  have ht (n : ℕ) : ‖u 0‖ ≤ ‖u n‖ + ∑ j ∈ Finset.range n, ‖f j‖ := by
    induction n with
    | zero => simp
    | succ n hn =>
        rw [Finset.sum_range_succ]
        linarith [hs n]
  have hg : HasSum (fun n : ℕ => E * (1 / 2 : ℝ) ^ n) (2 * E) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left E using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hb (n : ℕ) : ‖u 0‖ ≤ B * (1 / 2 : ℝ) ^ n + 2 * E := by
    apply (ht n).trans
    apply add_le_add (hu n)
    calc
      (∑ j ∈ Finset.range n, ‖f j‖) ≤ ∑ j ∈ Finset.range n, E * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum (fun j _ => hf j)
      _ ≤ 2 * E := by
        rw [← hg.tsum_eq]
        exact hg.summable.sum_le_tsum _ (fun j _ => mul_nonneg hE (by positivity))
  have hl : Tendsto (fun n : ℕ => B * (1 / 2 : ℝ) ^ n + 2 * E) atTop (𝓝 (2 * E)) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul B).add_const (2 * E)
  exact ge_of_tendsto hl (Eventually.of_forall hb)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableEndpointCoordinateBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Small unstable coordinates of the actual decaying endpoint sequence -/

namespace DefocusingNLS

section Inverse
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem finiteCoordinate_rightInverse_leftInverse (D R : F →L[ℝ] F)
    (hDR : ∀ v, D (R v) = v) (v : F) : R (D v) = v := by
  have hsurj : Function.Surjective D := fun v => ⟨R v, hDR v⟩
  have hinj : Function.Injective D :=
    (D.toLinearMap.injective_iff_surjective).mpr hsurj
  apply hinj
  exact hDR (D v)
end Inverse

section Endpoint
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableEndpoint_coordinate_bound
    (π : ℕ → E →L[ℝ] F) (A : ℕ → E →L[ℝ] E) (D R : F →L[ℝ] F)
    (hRD : ∀ v, R (D v) = v) (hR : ‖R‖ ≤ 1)
    (C τ κ ε B r : ℝ)
    (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hπ : ∀ n, ‖π n‖ ≤ C)
    (he : ∀ n, ‖(π (n + 1)).comp (A n) - D.comp (π n)‖ ≤ τ)
    (h : ℕ → E → E) (z : ℕ → E)
    (hstep : ∀ n, z (n + 1) = A n (z n) + h n (z n))
    (hz : ∀ n, ‖z n‖ ≤ B * (1 / 2 : ℝ) ^ n)
    (hh : ∀ n, ‖h n (z n) - h n 0‖ ≤ κ * ‖z n‖)
    (hzero : ∀ n, ‖h n 0‖ ≤ ε * r ^ n) :
    ‖π 0 (z 0)‖ ≤ 2 * ((τ + C * κ) * B + C * ε) := by
  let u : ℕ → F := fun n => π n (z n)
  let f : ℕ → F := fun n =>
    ((π (n + 1)).comp (A n) - D.comp (π n)) (z n) + π (n + 1) (h n (z n))
  have hrec (n : ℕ) : u n = R (u (n + 1) - f n) := by
    have hid : u (n + 1) - f n = D (u n) := by
      dsimp only [u, f]
      rw [hstep n, map_add]
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
      abel
    rw [hid, hRD]
  have hf (n : ℕ) : ‖f n‖ ≤ ((τ + C * κ) * B + C * ε) * (1 / 2 : ℝ) ^ n := by
    have hhn : ‖h n (z n)‖ ≤ κ * (B * (1 / 2 : ℝ) ^ n) + ε * (1 / 2 : ℝ) ^ n := by
      calc
        _ = ‖(h n (z n) - h n 0) + h n 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖h n (z n) - h n 0‖ + ‖h n 0‖ := norm_add_le _ _
        _ ≤ κ * ‖z n‖ + ε * r ^ n := add_le_add (hh n) (hzero n)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hz n) hκ)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrhalf n) hε)
    calc
      ‖f n‖ ≤ ‖((π (n + 1)).comp (A n) - D.comp (π n)) (z n)‖ +
          ‖π (n + 1) (h n (z n))‖ := norm_add_le _ _
      _ ≤ τ * ‖z n‖ + C * ‖h n (z n)‖ :=
        add_le_add (ContinuousLinearMap.le_of_opNorm_le _ (he n) _)
          (ContinuousLinearMap.le_of_opNorm_le _ (hπ (n + 1)) _)
      _ ≤ τ * (B * (1 / 2 : ℝ) ^ n) +
          C * (κ * (B * (1 / 2 : ℝ) ^ n) + ε * (1 / 2 : ℝ) ^ n) :=
        add_le_add (mul_le_mul_of_nonneg_left (hz n) hτ)
          (mul_le_mul_of_nonneg_left hhn hC)
      _ = _ := by ring
  apply stableCoordinate_initial_bound R hR u f (C * B)
    ((τ + C * κ) * B + C * ε) (by positivity) _ hf hrec
  intro n
  exact (ContinuousLinearMap.le_of_opNorm_le _ (hπ n) _).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hz n) hC)

end Endpoint
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphProjectedRecurrence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The projected contraction retains the original endpoint dynamics

Preprojecting the stable block extends its kernel estimate to a bounded
operator on the fixed ambient space.  The fixed forward sequence remains
in the correct kernels, so that extension does not alter its recurrence.
-/

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableProjected_forward_identity (ζ₀ ζ₁ : F →L[ℝ] E)
    (π₀ π₁ : E →L[ℝ] F) (A : E →L[ℝ] E) (w h : E) (u : F) :
    stableProjectedBlock ζ₀ ζ₁ π₀ π₁ A w + stableMixedBlock ζ₀ ζ₁ π₁ A u +
        stableFrameProjection ζ₁ π₁ h =
      stableFrameProjection ζ₁ π₁
        (A (stableFrameProjection ζ₀ π₀ w + ζ₀ u) + h) := by
  simp only [stableProjectedBlock, stableMixedBlock, ContinuousLinearMap.comp_apply, map_add]

theorem stableProjected_reconstruct_recurrence
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] E) (D : F →L[ℝ] F) (h : ℕ → E → E)
    (w : ℕ → E) (u : ℕ → F)
    (hπζ : ∀ n v, π n (ζ n v) = v) (hw₀ : π 0 (w 0) = 0)
    (hw : ∀ n, w (n + 1) =
      stableProjectedBlock (ζ n) (ζ (n + 1)) (π n) (π (n + 1)) (A n) (w n) +
      stableMixedBlock (ζ n) (ζ (n + 1)) (π (n + 1)) (A n) (u n) +
      stableFrameProjection (ζ (n + 1)) (π (n + 1))
        (h n (stableFrameState ζ w u n)))
    (hu : ∀ n, u (n + 1) = D (u n) +
      ((π (n + 1)).comp (A n) - D.comp (π n)) (stableFrameState ζ w u n) +
        π (n + 1) (h n (stableFrameState ζ w u n))) :
    (∀ n, π n (w n) = 0) ∧
      ∀ n, stableFrameState ζ w u (n + 1) =
        A n (stableFrameState ζ w u n) + h n (stableFrameState ζ w u n) := by
  have hprojected (n : ℕ) : w (n + 1) =
      stableFrameProjection (ζ (n + 1)) (π (n + 1))
        (A n (stableFrameProjection (ζ n) (π n) (w n) + ζ n (u n)) +
          h n (stableFrameState ζ w u n)) :=
    (hw n).trans (stableProjected_forward_identity _ _ _ _ _ _ _ _)
  have hker : ∀ n, π n (w n) = 0 := stableFrame_forward_kernel ζ π w
    (fun n => A n (stableFrameProjection (ζ n) (π n) (w n) + ζ n (u n)) +
      h n (stableFrameState ζ w u n)) hπζ hw₀ hprojected
  refine ⟨hker, stableGraph_reconstruct_recurrence ζ π A D h w u hπζ hw₀ ?_ hu⟩
  intro n
  rw [hprojected n, stableFrameProjection_eq_self _ _ _ (hker n)]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableFixedPointEndpoint
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A prescribed graph fixed point reconstructs the endpoint dynamics -/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem stableGraph_fixedPoint_endpoint
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] E) (D R : F →L[ℝ] F)
    (hR : ‖R‖ ≤ 1) (hinv : ∀ v, D (R v) = v)
    (hπζ : ∀ n v, π n (ζ n v) = v)
    (hA : ∀ n, ‖stableProjectedBlock (ζ n) (ζ (n + 1))
      (π n) (π (n + 1)) (A n)‖ ≤ 1 / 8)
    (hB : ∀ n, ‖stableMixedBlock (ζ n) (ζ (n + 1)) (π (n + 1)) (A n)‖ ≤ 1 / 16)
    (h : ℕ → E → E) (w₀ : E) (hw₀ : π 0 w₀ = 0)
    (N : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ E))
    (H : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ F))
    (ε C : ℝ) (hC : 0 ≤ C) (hζ : ∀ n, ‖ζ n‖ ≤ C)
    (x : (ℕ →ᵇ E) × (ℕ →ᵇ F))
    (hfix : stableGraphMap
      (fun n => stableProjectedBlock (ζ n) (ζ (n + 1)) (π n) (π (n + 1)) (A n))
      (fun n => stableMixedBlock (ζ n) (ζ (n + 1)) (π (n + 1)) (A n))
      hA hB R hR w₀ N H x = x)
    (hbound : ‖x‖ ≤ 2 * (‖w₀‖ + 2 * ε))
    (hNs : ∀ n, stableSequenceValue (N x) n =
      stableFrameProjection (ζ (n + 1)) (π (n + 1))
        (h n (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n)))
    (hHs : ∀ n, stableSequenceValue (H x) n =
      ((π (n + 1)).comp (A n) - D.comp (π n))
          (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n) +
        π (n + 1) (h n (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n))) :
    let z := stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2)
    stableFrameProjection (ζ 0) (π 0) (z 0) = w₀ ∧
      (∀ n, z (n + 1) = A n (z n) + h n (z n)) ∧
      (∀ n, ‖z n‖ ≤ (2 * (‖w₀‖ + 2 * ε) * (1 + C)) * (1 / 2 : ℝ) ^ n) := by
  let A' := fun n => stableProjectedBlock (ζ n) (ζ (n + 1)) (π n) (π (n + 1)) (A n)
  let B' := fun n => stableMixedBlock (ζ n) (ζ (n + 1)) (π (n + 1)) (A n)
  have hforward : stableForward A' B' (1 / 8) (1 / 16) (by norm_num) (by norm_num)
      hA hB w₀ x.1 x.2 (N x) = x.1 := congrArg Prod.fst hfix
  have hback : stableBackward R hR (H x) = x.2 := congrArg Prod.snd hfix
  have hwinit : stableSequenceValue x.1 0 = w₀ := by
    rw [stableSequenceValue_zero, ← hforward, stableForward_zero]
  have hw (n : ℕ) : stableSequenceValue x.1 (n + 1) =
      stableProjectedBlock (ζ n) (ζ (n + 1)) (π n) (π (n + 1)) (A n)
          (stableSequenceValue x.1 n) +
        stableMixedBlock (ζ n) (ζ (n + 1)) (π (n + 1)) (A n)
          (stableSequenceValue x.2 n) +
        stableFrameProjection (ζ (n + 1)) (π (n + 1))
          (h n (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n)) := by
    simpa only [A', B', hNs n] using stableForward_unweighted_recurrence
      A' B' (1 / 8) (1 / 16) (by norm_num) (by norm_num) hA hB
      w₀ x.1 x.2 (N x) hforward n
  have hu (n : ℕ) : stableSequenceValue x.2 (n + 1) =
      D (stableSequenceValue x.2 n) +
        ((π (n + 1)).comp (A n) - D.comp (π n))
          (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n) +
        π (n + 1) (h n (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n)) := by
    have hh := stableBackward_unweighted_recurrence R D hR hinv (H x) n
    rw [hback, hHs n] at hh
    simpa only [add_assoc] using hh
  have hk₀ : π 0 (stableSequenceValue x.1 0) = 0 := by rw [hwinit]; exact hw₀
  obtain ⟨hker, hrec⟩ := stableProjected_reconstruct_recurrence ζ π A D h
    (stableSequenceValue x.1) (stableSequenceValue x.2) hπζ hk₀ hw hu
  refine ⟨?_, hrec, ?_⟩
  · change (stableSequenceValue x.1 0 + ζ 0 (stableSequenceValue x.2 0)) -
      ζ 0 (π 0 (stableSequenceValue x.1 0 + ζ 0 (stableSequenceValue x.2 0))) = w₀
    rw [map_add, hker 0, hπζ 0, zero_add, add_sub_cancel_right, hwinit]
  · intro n
    have hx₁ : ‖x.1‖ ≤ 2 * (‖w₀‖ + 2 * ε) := (norm_fst_le x).trans hbound
    have hx₂ : ‖x.2‖ ≤ 2 * (‖w₀‖ + 2 * ε) := (norm_snd_le x).trans hbound
    apply (stableFrameState_weighted_norm_le ζ x.1 x.2 C hζ n).trans
    calc
      _ ≤ (1 / 2 : ℝ) ^ n *
          (2 * (‖w₀‖ + 2 * ε) + C * (2 * (‖w₀‖ + 2 * ε))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hx₁ (mul_le_mul_of_nonneg_left hx₂ hC)) (by positivity)
      _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSplitSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Splitting a nonlinear endpoint remainder into graph coordinates

These operator estimates implement the two source terms in the forward and
backward graph equations.  The unstable coordinate is weighted by `K`; the
small linear defect and nonlinear remainder remain explicit quantities.
-/

namespace DefocusingNLS

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableGraph_split_source_lipschitz
    (S : V →L[ℝ] E) (P : E →L[ℝ] E) (π e : E →L[ℝ] F)
    (h : E → E) (J cP cπ τ κ K ρ R : ℝ)
    (hJ : 0 ≤ J) (hcP : 0 ≤ cP) (hcπ : 0 ≤ cπ) (hτ : 0 ≤ τ)
    (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hS : ‖S‖ ≤ J) (hP : ‖P‖ ≤ cP) (hπ : ‖π‖ ≤ cπ) (he : ‖e‖ ≤ τ)
    (hball : J * ρ ≤ R)
    (hh : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖h x - h y‖ ≤ κ * ‖x - y‖)
    (x y : V) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖P (h (S x)) - P (h (S y))‖ ≤ cP * κ * J * ‖x - y‖ ∧
      ‖K • (e (S x) + π (h (S x))) - K • (e (S y) + π (h (S y)))‖ ≤
        K * (τ + cπ * κ) * J * ‖x - y‖ := by
  have hsx : ‖S x‖ ≤ R := ((S.le_opNorm x).trans
    (mul_le_mul hS hx (norm_nonneg _) hJ)).trans hball
  have hsy : ‖S y‖ ≤ R := ((S.le_opNorm y).trans
    (mul_le_mul hS hy (norm_nonneg _) hJ)).trans hball
  have hsdiff : ‖S x - S y‖ ≤ J * ‖x - y‖ := by
    rw [← map_sub]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have hhdiff : ‖h (S x) - h (S y)‖ ≤ (κ * J) * ‖x - y‖ := by
    calc
      _ ≤ κ * ‖S x - S y‖ := hh _ _ hsx hsy
      _ ≤ κ * (J * ‖x - y‖) := mul_le_mul_of_nonneg_left hsdiff hκ
      _ = _ := by ring
  have hp : ‖P (h (S x)) - P (h (S y))‖ ≤ cP * κ * J * ‖x - y‖ := by
    rw [← map_sub]
    calc
      _ ≤ ‖P‖ * ‖h (S x) - h (S y)‖ := P.le_opNorm _
      _ ≤ cP * ((κ * J) * ‖x - y‖) :=
        mul_le_mul hP hhdiff (norm_nonneg _) hcP
      _ = _ := by ring
  have hediff : ‖e (S x) - e (S y)‖ ≤ (τ * J) * ‖x - y‖ := by
    rw [← map_sub]
    calc
      _ ≤ ‖e‖ * ‖S x - S y‖ := e.le_opNorm _
      _ ≤ τ * (J * ‖x - y‖) := mul_le_mul he hsdiff (norm_nonneg _) hτ
      _ = _ := by ring
  have hπdiff : ‖π (h (S x)) - π (h (S y))‖ ≤ (cπ * κ * J) * ‖x - y‖ := by
    rw [← map_sub]
    calc
      _ ≤ ‖π‖ * ‖h (S x) - h (S y)‖ := π.le_opNorm _
      _ ≤ cπ * ((κ * J) * ‖x - y‖) :=
        mul_le_mul hπ hhdiff (norm_nonneg _) hcπ
      _ = _ := by ring
  refine ⟨hp, ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
  have hid : e (S x) + π (h (S x)) - (e (S y) + π (h (S y))) =
      (e (S x) - e (S y)) + (π (h (S x)) - π (h (S y))) := by abel
  rw [hid]
  calc
    _ ≤ K * (‖e (S x) - e (S y)‖ + ‖π (h (S x)) - π (h (S y))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hK
    _ ≤ K * ((τ * J) * ‖x - y‖ + (cπ * κ * J) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hediff hπdiff) hK
    _ = _ := by ring

theorem stableGraph_split_source_zero
    (S : V →L[ℝ] E) (P : E →L[ℝ] E) (π e : E →L[ℝ] F)
    (h : E → E) (cP cπ K ε : ℝ)
    (hcP : 0 ≤ cP) (hcπ : 0 ≤ cπ) (hK : 0 ≤ K)
    (hP : ‖P‖ ≤ cP) (hπ : ‖π‖ ≤ cπ) (hh : ‖h 0‖ ≤ ε) :
    ‖P (h (S 0))‖ ≤ cP * ε ∧
      ‖K • (e (S 0) + π (h (S 0)))‖ ≤ K * cπ * ε := by
  simp only [map_zero, zero_add]
  constructor
  · exact (P.le_opNorm _).trans (mul_le_mul hP hh (norm_nonneg _) hcP)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
    exact ((mul_le_mul_of_nonneg_left
      ((π.le_opNorm _).trans (mul_le_mul hπ hh (norm_nonneg _) hcπ)) hK).trans_eq (by ring))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSourceIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact values of the weighted graph sources

The bounded extension used outside the sequence ball has no effect on its
fixed point. Removing the geometric weight recovers the actual pointwise
nonlinear source on that ball.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem stableWeightedSource_value (f : ℕ → V → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n) (x : ℕ →ᵇ V) (hx : ‖x‖ ≤ ρ) (n : ℕ) :
    stableSequenceValue
        (stableWeightedSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero x) n =
      f n (stableSequenceValue x n) := by
  simp only [stableSequenceValue, stableWeightedSource, dite_eq_left hx,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, stableWeightedSourceTerm,
    smul_smul, ← mul_pow]
  norm_num

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stablePairSequence_value (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) (n : ℕ) :
    stableSequenceValue (stablePairSequence x) n =
      (stableSequenceValue x.1 n, stableSequenceValue x.2 n) := rfl

theorem stableFrameAssembly_norm_le (ζ : F →L[ℝ] E) (C : ℝ) (hC : 0 ≤ C)
    (hζ : ‖ζ‖ ≤ C) : ‖stableFrameAssembly ζ‖ ≤ 1 + C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  calc
    ‖stableFrameAssembly ζ v‖ ≤ ‖v.1‖ + ‖ζ v.2‖ := norm_add_le _ _
    _ ≤ ‖v‖ + C * ‖v‖ := add_le_add (norm_fst_le v)
      ((ζ.le_opNorm _).trans (mul_le_mul hζ (norm_snd_le v) (norm_nonneg _) hC))
    _ = (1 + C) * ‖v‖ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphPointSources
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual projected point sources on weighted pair sequences

These definitions package the nonlinear remainder and the linear coordinate
commutation defect. The extension is only outside the fixed sequence ball;
inside that ball their values are exactly the endpoint sources.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem stableWeightedPairSource_dist_le (f : ℕ → E × F → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n)
    (x y : (ℕ →ᵇ E) × (ℕ →ᵇ F)) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    dist (stableWeightedPairSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero x)
      (stableWeightedPairSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero y) ≤ η * dist x y := by
  exact (stableWeightedSource_dist_le f ρ η ε r hρ hη hε hr hrsmall hlip hzero
    _ _ ((norm_stablePairSequence_le x).trans hx) ((norm_stablePairSequence_le y).trans hy)).trans
      (mul_le_mul_of_nonneg_left (stablePairSequence_dist_le x y) hη)

theorem stableWeightedPairSource_zero_bound (f : ℕ → E × F → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n) :
    ‖stableWeightedPairSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero 0‖ ≤ ε := by
  have hz : ‖stablePairSequence (0 : (ℕ →ᵇ E) × (ℕ →ᵇ F))‖ = 0 :=
    le_antisymm (by simpa using norm_stablePairSequence_le (0 : (ℕ →ᵇ E) × (ℕ →ᵇ F)))
      (norm_nonneg _)
  have hh := stableWeightedSource_norm_le f ρ η ε r hρ hη hε hr hrsmall hlip hzero
    (stablePairSequence (0 : (ℕ →ᵇ E) × (ℕ →ᵇ F))) (by rw [hz]; exact hρ)
  simpa only [stableWeightedPairSource, hz, mul_zero, zero_add] using hh

theorem stableWeightedPairSource_value (f : ℕ → E × F → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hlip : ∀ n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f n v - f n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ n, ‖f n 0‖ ≤ ε * r ^ n)
    (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) (hx : ‖x‖ ≤ ρ) (n : ℕ) :
    stableSequenceValue
        (stableWeightedPairSource f ρ η ε r hρ hη hε hr hrsmall hlip hzero x) n =
      f n (stableSequenceValue x.1 n, stableSequenceValue x.2 n) := by
  simpa only [stableWeightedPairSource, stablePairSequence_value] using stableWeightedSource_value
    f ρ η ε r hρ hη hε hr hrsmall hlip hzero (stablePairSequence x)
      ((norm_stablePairSequence_le x).trans hx) n

theorem stableFrameForwardSource_value
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F) (h : ℕ → E → E)
    (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) (n : ℕ) :
    stableFrameForwardSource ζ π h n (stableSequenceValue x.1 n, stableSequenceValue x.2 n) =
      stableFrameProjection (ζ (n + 1)) (π (n + 1))
        (h n (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n)) := rfl

theorem stableFrameCoordinateSource_value
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] E) (D : F →L[ℝ] F) (h : ℕ → E → E)
    (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) (n : ℕ) :
    stableFrameCoordinateSource ζ π A D h n
        (stableSequenceValue x.1 n, stableSequenceValue x.2 n) =
      ((π (n + 1)).comp (A n) - D.comp (π n))
          (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n) +
        π (n + 1)
          (h n (stableFrameState ζ (stableSequenceValue x.1) (stableSequenceValue x.2) n)) := rfl

theorem stableFramePointSources_lipschitz
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] E) (D : F →L[ℝ] F) (h : ℕ → E → E)
    (Cζ CP Cπ τ κ ρ R : ℝ)
    (hCζ : 0 ≤ Cζ) (hCP : 0 ≤ CP) (hCπ : 0 ≤ Cπ)
    (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hζ : ∀ n, ‖ζ n‖ ≤ Cζ)
    (hP : ∀ n, ‖stableFrameProjection (ζ (n + 1)) (π (n + 1))‖ ≤ CP)
    (hπ : ∀ n, ‖π (n + 1)‖ ≤ Cπ)
    (he : ∀ n, ‖(π (n + 1)).comp (A n) - D.comp (π n)‖ ≤ τ)
    (hball : (1 + Cζ) * ρ ≤ R)
    (hh : ∀ n v w, ‖v‖ ≤ R → ‖w‖ ≤ R → ‖h n v - h n w‖ ≤ κ * ‖v - w‖)
    (n : ℕ) (v w : E × F) (hv : ‖v‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖stableFrameForwardSource ζ π h n v - stableFrameForwardSource ζ π h n w‖ ≤
        CP * κ * (1 + Cζ) * ‖v - w‖ ∧
      ‖stableFrameCoordinateSource ζ π A D h n v -
          stableFrameCoordinateSource ζ π A D h n w‖ ≤
        (τ + Cπ * κ) * (1 + Cζ) * ‖v - w‖ := by
  simpa only [stableFrameForwardSource, stableFrameCoordinateSource, one_smul, one_mul]
    using stableGraph_split_source_lipschitz (stableFrameAssembly (ζ n))
      (stableFrameProjection (ζ (n + 1)) (π (n + 1))) (π (n + 1))
      ((π (n + 1)).comp (A n) - D.comp (π n)) (h n)
      (1 + Cζ) CP Cπ τ κ 1 ρ R (by positivity) hCP hCπ hτ hκ (by norm_num)
      (stableFrameAssembly_norm_le (ζ n) Cζ hCζ (hζ n)) (hP n) (hπ n) (he n)
      hball (hh n) v w hv hw

theorem stableFramePointSources_zero
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] E) (D : F →L[ℝ] F) (h : ℕ → E → E)
    (CP Cπ ε r : ℝ) (hCP : 0 ≤ CP) (hCπ : 0 ≤ Cπ)
    (hP : ∀ n, ‖stableFrameProjection (ζ (n + 1)) (π (n + 1))‖ ≤ CP)
    (hπ : ∀ n, ‖π (n + 1)‖ ≤ Cπ)
    (hh : ∀ n, ‖h n 0‖ ≤ ε * r ^ n) (n : ℕ) :
    ‖stableFrameForwardSource ζ π h n 0‖ ≤ (CP * ε) * r ^ n ∧
      ‖stableFrameCoordinateSource ζ π A D h n 0‖ ≤ (Cπ * ε) * r ^ n := by
  simpa only [stableFrameForwardSource, stableFrameCoordinateSource, one_smul, one_mul,
    mul_assoc] using stableGraph_split_source_zero (stableFrameAssembly (ζ n))
      (stableFrameProjection (ζ (n + 1)) (π (n + 1))) (π (n + 1))
      ((π (n + 1)).comp (A n) - D.comp (π n)) (h n)
      CP Cπ 1 (ε * r ^ n) hCP hCπ (by norm_num) (hP n) (hπ n) (hh n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableFrameContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of projected blocks and local nonlinear sources -/

namespace DefocusingNLS

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_stableProjection_apply
    (ζ : P → F →L[ℝ] E) (π : P → E →L[ℝ] F)
    (hζ : Continuous (fun q : P × F => ζ q.1 q.2))
    (hπ : Continuous (fun q : P × E => π q.1 q.2)) :
    Continuous (fun q : P × E => stableFrameProjection (ζ q.1) (π q.1) q.2) :=
  continuous_snd.sub (hζ.comp (continuous_fst.prodMk hπ))

theorem continuous_stableProjectedBlock_apply
    (ζ : P → ℕ → F →L[ℝ] E) (π : P → ℕ → E →L[ℝ] F)
    (A : P → ℕ → E →L[ℝ] E)
    (hζ : ∀ n, Continuous (fun q : P × F => ζ q.1 n q.2))
    (hπ : ∀ n, Continuous (fun q : P × E => π q.1 n q.2))
    (hA : ∀ n, Continuous (fun q : P × E => A q.1 n q.2)) (n : ℕ) :
    Continuous (fun q : P × E => stableProjectedBlock (ζ q.1 n) (ζ q.1 (n + 1))
      (π q.1 n) (π q.1 (n + 1)) (A q.1 n) q.2) := by
  have hp := continuous_stableProjection_apply (fun p => ζ p n) (fun p => π p n) (hζ n) (hπ n)
  exact (continuous_stableProjection_apply (fun p => ζ p (n + 1)) (fun p => π p (n + 1))
    (hζ (n + 1)) (hπ (n + 1))).comp
      (continuous_fst.prodMk ((hA n).comp (continuous_fst.prodMk hp)))

theorem continuous_stableMixedBlock_apply
    (ζ : P → ℕ → F →L[ℝ] E) (π : P → ℕ → E →L[ℝ] F)
    (A : P → ℕ → E →L[ℝ] E)
    (hζ : ∀ n, Continuous (fun q : P × F => ζ q.1 n q.2))
    (hπ : ∀ n, Continuous (fun q : P × E => π q.1 n q.2))
    (hA : ∀ n, Continuous (fun q : P × E => A q.1 n q.2)) (n : ℕ) :
    Continuous (fun q : P × F => stableMixedBlock (ζ q.1 n) (ζ q.1 (n + 1))
      (π q.1 (n + 1)) (A q.1 n) q.2) := by
  exact (continuous_stableProjection_apply (fun p => ζ p (n + 1)) (fun p => π p (n + 1))
    (hζ (n + 1)) (hπ (n + 1))).comp
      (continuous_fst.prodMk ((hA n).comp (continuous_fst.prodMk (hζ n))))

theorem continuous_stableFrameAssembly_apply
    (ζ : P → F →L[ℝ] E) (hζ : Continuous (fun q : P × F => ζ q.1 q.2)) :
    Continuous (fun q : P × (E × F) => stableFrameAssembly (ζ q.1) q.2) :=
  continuous_snd.fst.add (hζ.comp (continuous_fst.prodMk continuous_snd.snd))

theorem continuous_stableFrame_sources_local
    (ζ : P → ℕ → F →L[ℝ] E) (π : P → ℕ → E →L[ℝ] F)
    (A : P → ℕ → E →L[ℝ] E) (D : F →L[ℝ] F) (h : P → ℕ → E → E)
    (hζ : ∀ n, Continuous (fun q : P × F => ζ q.1 n q.2))
    (hπ : ∀ n, Continuous (fun q : P × E => π q.1 n q.2))
    (hA : ∀ n, Continuous (fun q : P × E => A q.1 n q.2))
    (ρ δ C : ℝ) (hC : 0 ≤ C) (hζb : ∀ p n, ‖ζ p n‖ ≤ C)
    (hball : (1 + C) * ρ ≤ δ)
    (hh : ∀ n, Continuous (fun q : P × {v : E // ‖v‖ ≤ δ} => h q.1 n q.2.1)) (n : ℕ) :
    Continuous (fun q : P × {v : E × F // ‖v‖ ≤ ρ} =>
      stableFrameForwardSource (ζ q.1) (π q.1) (h q.1) n q.2.1) ∧
    Continuous (fun q : P × {v : E × F // ‖v‖ ≤ ρ} =>
      stableFrameCoordinateSource (ζ q.1) (π q.1) (A q.1) D (h q.1) n q.2.1) := by
  let v := fun q : P × {v : E × F // ‖v‖ ≤ ρ} => stableFrameAssembly (ζ q.1 n) q.2.1
  have hv : Continuous v := (continuous_stableFrameAssembly_apply (fun p => ζ p n) (hζ n)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hvb (q : P × {v : E × F // ‖v‖ ≤ ρ}) : ‖v q‖ ≤ δ := by
    exact ((stableFrameAssembly (ζ q.1 n)).le_opNorm q.2.1).trans
      ((mul_le_mul (stableFrameAssembly_norm_le _ C hC (hζb q.1 n)) q.2.2
        (norm_nonneg _) (by positivity)).trans hball)
  have hhcv : Continuous (fun q : P × {v : E × F // ‖v‖ ≤ ρ} => h q.1 n (v q)) :=
    (hh n).comp (continuous_fst.prodMk (hv.subtype_mk hvb))
  refine ⟨?_, ?_⟩
  · exact (continuous_stableProjection_apply (fun p => ζ p (n + 1))
      (fun p => π p (n + 1)) (hζ (n + 1)) (hπ (n + 1))).comp
        (continuous_fst.prodMk hhcv)
  · have hva := (hA n).comp (continuous_fst.prodMk hv)
    have hpa := (hπ (n + 1)).comp (continuous_fst.prodMk hva)
    have hpd := D.continuous.comp ((hπ n).comp (continuous_fst.prodMk hv))
    have hph := (hπ (n + 1)).comp (continuous_fst.prodMk hhcv)
    exact (hpa.sub hpd).add hph

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphCoordinateContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Coordinate continuity of the graph iteration

The backward tail is uniformly geometric.  Therefore continuity of each
forcing coordinate suffices, without continuity in the sequence sup norm.
Together with `continuous_contraction_observation`, this supplies the
continuity mechanism stated in the manuscript's graph construction.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

theorem continuous_stableBackward_coordinate
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : P → (ℕ →ᵇ E)) (C : ℝ) (hf : ∀ n, Continuous (fun p => f p n))
    (hbound : ∀ p, ‖f p‖ ≤ C) (n : ℕ) :
    Continuous (fun p => stableBackward R hR (f p) n) := by
  have hc : ∀ j : ℕ, Continuous (fun p =>
      (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f p (n + j))) := by
    intro j
    exact continuous_const.smul ((R ^ (j + 1)).continuous.comp (hf (n + j)))
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_right C
  have ht : Continuous (fun p => ∑' j : ℕ,
      (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f p (n + j))) := by
    apply continuous_tsum hc hs
    intro j p
    exact (stableBackward_term_bound R hR (f p) n j).trans
      (mul_le_mul_of_nonneg_left (hbound p) (by positivity))
  exact ht.neg

theorem continuous_stableForward_coordinate
    {P E F : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : P → ℕ → E →L[ℝ] E) (B : P → ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ p n, ‖A p n‖ ≤ a) (hB : ∀ p n, ‖B p n‖ ≤ b)
    (w₀ : P → E) (w : P → (ℕ →ᵇ E)) (u : P → (ℕ →ᵇ F)) (r : P → (ℕ →ᵇ E))
    (hzero : Continuous w₀)
    (hAw : ∀ n, Continuous (fun p => A p n (w p n)))
    (hBu : ∀ n, Continuous (fun p => B p n (u p n)))
    (hr : ∀ n, Continuous (fun p => r p n)) (n : ℕ) :
    Continuous (fun p => stableForward (A p) (B p) a b ha hb (hA p) (hB p)
      (w₀ p) (w p) (u p) (r p) n) := by
  cases n with
  | zero => exact hzero
  | succ n => exact continuous_const.smul (((hAw n).add (hBu n)).add (hr n))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphParameterSelection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous parameter selection for the contracting stable graph

Only strong continuity of the linear blocks and coordinate continuity of the
sources are used. The backward inverse is fixed while the starting radius
and initial data vary.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "X" => (ℕ →ᵇ E) × (ℕ →ᵇ F)

theorem exists_continuous_stableGraph_selection
    (A : P → ℕ → E →L[ℝ] E) (B : P → ℕ → F →L[ℝ] E)
    (hA : ∀ p n, ‖A p n‖ ≤ 1 / 8) (hB : ∀ p n, ‖B p n‖ ≤ 1 / 16)
    (hAc : ∀ n, Continuous (fun z : P × E => A z.1 n z.2))
    (hBc : ∀ n, Continuous (fun z : P × F => B z.1 n z.2))
    (R : F →L[ℝ] F) (hR : ‖R‖ ≤ 1) (w : P → E) (hw : Continuous w)
    (N : P → X → (ℕ →ᵇ E)) (H : P → X → (ℕ →ᵇ F))
    (ρ ε : ℝ) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hN : ∀ p x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      dist (N p x) (N p y) ≤ (1 / 16 : ℝ) * dist x y)
    (hH : ∀ p x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      dist (H p x) (H p y) ≤ (1 / 16 : ℝ) * dist x y)
    (hN0 : ∀ p, ‖N p 0‖ ≤ ε) (hH0 : ∀ p, ‖H p 0‖ ≤ ε)
    (hNc : ∀ x : P → X, (∀ p, ‖x p‖ ≤ ρ) →
      (∀ n, Continuous (fun p => (x p).1 n)) →
      (∀ n, Continuous (fun p => (x p).2 n)) →
      ∀ n, Continuous (fun p => N p (x p) n))
    (hHc : ∀ x : P → X, (∀ p, ‖x p‖ ≤ ρ) →
      (∀ n, Continuous (fun p => (x p).1 n)) →
      (∀ n, Continuous (fun p => (x p).2 n)) →
      ∀ n, Continuous (fun p => H p (x p) n))
    (hsmall : ∀ p, ‖w p‖ + 2 * ε ≤ ρ / 2) :
    ∃ z : P → X,
      (∀ p, stableGraphMap (A p) (B p) (hA p) (hB p) R hR (w p) (N p) (H p) (z p) = z p) ∧
      (∀ p, ‖z p‖ ≤ ρ) ∧
      (∀ p, ‖z p‖ ≤ 2 * (‖w p‖ + 2 * ε)) ∧
      (∀ p, (z p).1 0 = w p) ∧
      (∀ n, Continuous (fun p => ((z p).1 n, (z p).2 n))) := by
  classical
  choose z hz hfix hbound _huniq using fun p => exists_stableGraph_fixedPoint
    (A p) (B p) (hA p) (hB p) R hR (w p) (N p) (H p) ρ ε hρ hε
    (hN p) (hH p) (hN0 p) (hH0 p) (hsmall p)
  let T := fun p => stableGraphMap (A p) (B p) (hA p) (hB p) R hR (w p) (N p) (H p)
  have hcontract : ∀ p x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      dist (T p x) (T p y) ≤ (1 / 2 : ℝ) * dist x y := by
    intro p x y hx hy
    exact stableGraphMap_dist_le (A p) (B p) (hA p) (hB p) R hR (w p)
      (N p) (H p) x y (hN p x y hx hy) (hH p x y hx hy)
  have hmap : ∀ p x, ‖x‖ ≤ ρ → ‖T p x‖ ≤ ρ := by
    intro p x hx
    have ht := norm_add_le (T p x - T p 0) (T p 0)
    rw [sub_add_cancel] at ht
    have hc := hcontract p x 0 hx (by simpa using hρ)
    rw [dist_zero_right, dist_eq_norm] at hc
    have hzero := stableGraphMap_zero_bound (A p) (B p) (hA p) (hB p) R hR
      (w p) (N p) (H p) ε hε (hN0 p) (hH0 p)
    change ‖T p 0‖ ≤ _ at hzero
    linarith [hsmall p]
  have hi : ∀ j : ℕ,
      (∀ p, ‖(T p)^[j] 0‖ ≤ ρ) ∧
      (∀ n, Continuous (fun p => ((T p)^[j] 0).1 n)) ∧
      (∀ n, Continuous (fun p => ((T p)^[j] 0).2 n)) := by
    intro j
    induction j with
    | zero =>
        simp only [Function.iterate_zero_apply]
        exact ⟨fun _ => by simpa using hρ, fun _ => continuous_const, fun _ => continuous_const⟩
    | succ j ih =>
        refine ⟨fun p => ?_, fun n => ?_, fun n => ?_⟩
        · rw [Function.iterate_succ_apply']
          exact hmap p _ (ih.1 p)
        · simp only [Function.iterate_succ_apply']
          exact continuous_stableForward_coordinate A B (1 / 8) (1 / 16)
            (by norm_num) (by norm_num) hA hB w
            (fun p => ((T p)^[j] 0).1) (fun p => ((T p)^[j] 0).2)
            (fun p => N p ((T p)^[j] 0)) hw
            (fun n => (hAc n).comp (continuous_id.prodMk (ih.2.1 n)))
            (fun n => (hBc n).comp (continuous_id.prodMk (ih.2.2 n)))
            (hNc _ ih.1 ih.2.1 ih.2.2) n
        · simp only [Function.iterate_succ_apply']
          exact continuous_stableBackward_coordinate R hR (fun p => H p ((T p)^[j] 0))
            (ρ / 16 + ε) (hHc _ ih.1 ih.2.1 ih.2.2)
            (fun p => by
              have hh := hH p ((T p)^[j] 0) 0 (ih.1 p) (by simpa using hρ)
              have ht := norm_add_le (H p ((T p)^[j] 0) - H p 0) (H p 0)
              rw [sub_add_cancel] at ht
              rw [dist_zero_right, dist_eq_norm] at hh
              linarith [ih.1 p, hH0 p]) n
  refine ⟨z, hfix, hz, hbound, ?_, fun n => ?_⟩
  · intro p
    have h := congrArg (fun x : X => x.1 0) (hfix p)
    exact h.symm
  · apply continuous_contraction_observation T z (fun x : X => (x.1 n, x.2 n)) ρ hρ hmap
      hcontract hfix hz
    · intro x y
      exact max_le
        ((BoundedContinuousFunction.dist_coe_le_dist n).trans (le_max_left _ _))
        ((BoundedContinuousFunction.dist_coe_le_dist n).trans (le_max_right _ _))
    · intro j
      exact (hi j).2.1 n |>.prodMk ((hi j).2.2 n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableWeightedLocalContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weighted-source continuity only on the ball used by the contraction -/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

theorem continuous_stableWeightedPairSource_local
    {P E F W : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : P → ℕ → E × F → W)
    (ρ η ε r : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hf : ∀ n, Continuous (fun z : P × {v : E × F // ‖v‖ ≤ ρ} => f z.1 n z.2.1))
    (hlip : ∀ p n v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ →
      ‖f p n v - f p n w‖ ≤ η * ‖v - w‖)
    (hzero : ∀ p n, ‖f p n 0‖ ≤ ε * r ^ n)
    (x : P → (ℕ →ᵇ E) × (ℕ →ᵇ F)) (hx : ∀ p, ‖x p‖ ≤ ρ)
    (hxc : ∀ n, Continuous (fun p => (x p).1 n))
    (hyc : ∀ n, Continuous (fun p => (x p).2 n)) (n : ℕ) :
    Continuous (fun p => stableWeightedPairSource (f p) ρ η ε r
      hρ hη hε hr hrsmall (hlip p) (hzero p) (x p) n) := by
  let v := fun p => (stableSequenceValue (x p).1 n, stableSequenceValue (x p).2 n)
  have hv : ∀ p, ‖v p‖ ≤ ρ := by
    intro p
    exact stableSequenceValue_norm_le ρ (stablePairSequence (x p))
      ((norm_stablePairSequence_le _).trans (hx p)) n
  have hvc : Continuous v :=
    (continuous_const.smul (hxc n)).prodMk (continuous_const.smul (hyc n))
  have hfc : Continuous (fun p => f p n (v p)) :=
    (hf n).comp (continuous_id.prodMk (hvc.subtype_mk hv))
  have hscale : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have he (p : P) : stableWeightedPairSource (f p) ρ η ε r
      hρ hη hε hr hrsmall (hlip p) (hzero p) (x p) n = (2 : ℝ) ^ n • f p n (v p) := by
    have hh := stableWeightedPairSource_value (f p) ρ η ε r
      hρ hη hε hr hrsmall (hlip p) (hzero p) (x p) (hx p) n
    calc
      _ = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) •
          stableWeightedPairSource (f p) ρ η ε r
            hρ hη hε hr hrsmall (hlip p) (hzero p) (x p) n := by rw [hscale, one_smul]
      _ = _ := by rw [mul_smul]; exact congrArg ((2 : ℝ) ^ n • ·) hh
  simp_rw [he]
  exact continuous_const.smul hfc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableEndpointContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous families of actual stable endpoint sequences -/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_continuous_stableGraph_endpoints
    (ζ : P → ℕ → F →L[ℝ] E) (π : P → ℕ → E →L[ℝ] F)
    (A : P → ℕ → E →L[ℝ] E) (D R : F →L[ℝ] F)
    (hR : ‖R‖ ≤ 1) (hinv : ∀ v, D (R v) = v)
    (hπζ : ∀ p n v, π p n (ζ p n v) = v)
    (hA : ∀ p n, ‖stableProjectedBlock (ζ p n) (ζ p (n + 1))
      (π p n) (π p (n + 1)) (A p n)‖ ≤ 1 / 8)
    (hB : ∀ p n, ‖stableMixedBlock (ζ p n) (ζ p (n + 1)) (π p (n + 1)) (A p n)‖ ≤ 1 / 16)
    (hζc : ∀ n, Continuous (fun q : P × F => ζ q.1 n q.2))
    (hπc : ∀ n, Continuous (fun q : P × E => π q.1 n q.2))
    (hAc : ∀ n, Continuous (fun q : P × E => A q.1 n q.2))
    (h : P → ℕ → E → E) (w : P → E) (hw : Continuous w) (hwker : ∀ p, π p 0 (w p) = 0)
    (ρ ε C r : ℝ) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1) (hζ : ∀ p n, ‖ζ p n‖ ≤ C)
    (hhc : ∀ n, Continuous (fun q : P × {v : E // ‖v‖ ≤ (1 + C) * ρ} => h q.1 n q.2.1))
    (hN : ∀ p n v u, ‖v‖ ≤ ρ → ‖u‖ ≤ ρ →
      ‖stableFrameForwardSource (ζ p) (π p) (h p) n v -
        stableFrameForwardSource (ζ p) (π p) (h p) n u‖ ≤ (1 / 16 : ℝ) * ‖v - u‖)
    (hH : ∀ p n v u, ‖v‖ ≤ ρ → ‖u‖ ≤ ρ →
      ‖stableFrameCoordinateSource (ζ p) (π p) (A p) D (h p) n v -
        stableFrameCoordinateSource (ζ p) (π p) (A p) D (h p) n u‖ ≤
          (1 / 16 : ℝ) * ‖v - u‖)
    (hN0 : ∀ p n, ‖stableFrameForwardSource (ζ p) (π p) (h p) n 0‖ ≤ ε * r ^ n)
    (hH0 : ∀ p n, ‖stableFrameCoordinateSource (ζ p) (π p) (A p) D (h p) n 0‖ ≤ ε * r ^ n)
    (hsmall : ∀ p, ‖w p‖ + 2 * ε ≤ ρ / 2) :
    ∃ z : P → ℕ → E, (∀ n, Continuous (fun p => z p n)) ∧
      (∀ p, stableFrameProjection (ζ p 0) (π p 0) (z p 0) = w p) ∧
      (∀ p n, z p (n + 1) = A p n (z p n) + h p n (z p n)) ∧
      (∀ p n, ‖z p n‖ ≤ (2 * (‖w p‖ + 2 * ε) * (1 + C)) * (1 / 2 : ℝ) ^ n) := by
  let Nf := fun p => stableFrameForwardSource (ζ p) (π p) (h p)
  let Hf := fun p => stableFrameCoordinateSource (ζ p) (π p) (A p) D (h p)
  let N := fun p => stableWeightedPairSource (Nf p) ρ (1 / 16) ε r
    hρ (by norm_num) hε hr hrsmall (hN p) (hN0 p)
  let H := fun p => stableWeightedPairSource (Hf p) ρ (1 / 16) ε r
    hρ (by norm_num) hε hr hrsmall (hH p) (hH0 p)
  have hc := continuous_stableFrame_sources_local ζ π A D h hζc hπc hAc
    ρ ((1 + C) * ρ) C hC hζ le_rfl hhc
  obtain ⟨x, hfix, hx, hbound, _hinit, hxc⟩ := exists_continuous_stableGraph_selection
    (fun p n => stableProjectedBlock (ζ p n) (ζ p (n + 1)) (π p n) (π p (n + 1)) (A p n))
    (fun p n => stableMixedBlock (ζ p n) (ζ p (n + 1)) (π p (n + 1)) (A p n))
    hA hB
    (continuous_stableProjectedBlock_apply ζ π A hζc hπc hAc)
    (continuous_stableMixedBlock_apply ζ π A hζc hπc hAc)
    R hR w hw N H ρ ε hρ hε
    (fun p v u hv hu => stableWeightedPairSource_dist_le (Nf p) ρ (1 / 16) ε r
      hρ (by norm_num) hε hr hrsmall (hN p) (hN0 p) v u hv hu)
    (fun p v u hv hu => stableWeightedPairSource_dist_le (Hf p) ρ (1 / 16) ε r
      hρ (by norm_num) hε hr hrsmall (hH p) (hH0 p) v u hv hu)
    (fun p => stableWeightedPairSource_zero_bound (Nf p) ρ (1 / 16) ε r
      hρ (by norm_num) hε hr hrsmall (hN p) (hN0 p))
    (fun p => stableWeightedPairSource_zero_bound (Hf p) ρ (1 / 16) ε r
      hρ (by norm_num) hε hr hrsmall (hH p) (hH0 p))
    (fun y hy hy₁ hy₂ n => continuous_stableWeightedPairSource_local Nf ρ (1 / 16) ε r
      hρ (by norm_num) hε hr hrsmall (fun i => (hc i).1) hN hN0 y hy hy₁ hy₂ n)
    (fun y hy hy₁ hy₂ n => continuous_stableWeightedPairSource_local Hf ρ (1 / 16) ε r
      hρ (by norm_num) hε hr hrsmall (fun i => (hc i).2) hH hH0 y hy hy₁ hy₂ n)
    hsmall
  let z := fun p => stableFrameState (ζ p) (stableSequenceValue (x p).1) (stableSequenceValue (x p).2)
  have hz (p : P) := stableGraph_fixedPoint_endpoint (ζ p) (π p) (A p) D R hR hinv
    (hπζ p) (hA p) (hB p) (h p) (w p) (hwker p) (N p) (H p) ε C hC (hζ p)
    (x p) (hfix p) (hbound p)
    (fun n => (stableWeightedPairSource_value (Nf p) ρ (1 / 16) ε r
      hρ (by norm_num) hε hr hrsmall (hN p) (hN0 p) (x p) (hx p) n).trans
        (stableFrameForwardSource_value (ζ p) (π p) (h p) (x p) n))
    (fun n => (stableWeightedPairSource_value (Hf p) ρ (1 / 16) ε r
      hρ (by norm_num) hε hr hrsmall (hH p) (hH0 p) (x p) (hx p) n).trans
        (stableFrameCoordinateSource_value (ζ p) (π p) (A p) D (h p) (x p) n))
  refine ⟨z, ?_, fun p => (hz p).1, fun p => (hz p).2.1, fun p => (hz p).2.2⟩
  intro n
  have hwc : Continuous (fun p => stableSequenceValue (x p).1 n) :=
    continuous_const.smul (continuous_fst.comp (hxc n))
  have huc : Continuous (fun p => stableSequenceValue (x p).2 n) :=
    continuous_const.smul (continuous_snd.comp (hxc n))
  exact hwc.add ((hζc n).comp (continuous_id.prodMk huc))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableSmallRemainderContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous stable endpoints from the quantitative small-remainder bounds -/

namespace DefocusingNLS

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_continuous_stableGraph_small_remainder
    (ζ : P → ℕ → F →L[ℝ] E) (π : P → ℕ → E →L[ℝ] F)
    (A : P → ℕ → E →L[ℝ] E) (D R : F →L[ℝ] F)
    (hR : ‖R‖ ≤ 1) (hinv : ∀ v, D (R v) = v)
    (hπζ : ∀ p n v, π p n (ζ p n v) = v)
    (hA : ∀ p n, ‖stableProjectedBlock (ζ p n) (ζ p (n + 1))
      (π p n) (π p (n + 1)) (A p n)‖ ≤ 1 / 8)
    (hB : ∀ p n, ‖stableMixedBlock (ζ p n) (ζ p (n + 1)) (π p (n + 1)) (A p n)‖ ≤ 1 / 16)
    (hζc : ∀ n, Continuous (fun q : P × F => ζ q.1 n q.2))
    (hπc : ∀ n, Continuous (fun q : P × E => π q.1 n q.2))
    (hAc : ∀ n, Continuous (fun q : P × E => A q.1 n q.2))
    (C ρ ε r : ℝ) (hC : 0 < C) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hrsmall : 2 * r ≤ 1)
    (hζ : ∀ p n, ‖ζ p n‖ ≤ 1) (hπ : ∀ p n, ‖π p n‖ ≤ C)
    (hP : ∀ p n, ‖stableFrameProjection (ζ p n) (π p n)‖ ≤ C)
    (he : ∀ p n, ‖(π p (n + 1)).comp (A p n) - D.comp (π p n)‖ ≤ 1 / 128)
    (h : P → ℕ → E → E)
    (hhc : ∀ n, Continuous (fun q : P × {v : E // ‖v‖ ≤ 2 * ρ} => h q.1 n q.2.1))
    (hlip : ∀ p n v u, ‖v‖ ≤ 2 * ρ → ‖u‖ ≤ 2 * ρ →
      ‖h p n v - h p n u‖ ≤ (1 / (128 * (C + 1))) * ‖v - u‖)
    (hzero : ∀ p n, ‖h p n 0‖ ≤ ε * r ^ n)
    (w : P → E) (hw : Continuous w) (hwker : ∀ p, π p 0 (w p) = 0)
    (hsmall : ∀ p, ‖w p‖ + 2 * (C * ε) ≤ ρ / 2) :
    ∃ z : P → ℕ → E, (∀ n, Continuous (fun p => z p n)) ∧
      (∀ p, stableFrameProjection (ζ p 0) (π p 0) (z p 0) = w p) ∧
      (∀ p n, z p (n + 1) = A p n (z p n) + h p n (z p n)) ∧
      (∀ p n, ‖z p n‖ ≤ (4 * (‖w p‖ + 2 * (C * ε))) * (1 / 2 : ℝ) ^ n) := by
  have hκ : 0 ≤ 1 / (128 * (C + 1)) := by positivity
  have hCκ : C * (1 / (128 * (C + 1))) ≤ 1 / 128 := by
    rw [one_div, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hN (p : P) (n : ℕ) (v u : E × F) (hv : ‖v‖ ≤ ρ) (hu : ‖u‖ ≤ ρ) :=
    stableFramePointSources_lipschitz (ζ p) (π p) (A p) D (h p) 1 C C (1 / 128)
      (1 / (128 * (C + 1))) ρ (2 * ρ) zero_le_one hC.le hC.le (by norm_num) hκ
      (hζ p) (fun n => hP p (n + 1)) (fun n => hπ p (n + 1)) (he p)
      (by ring_nf; rfl) (hlip p) n v u hv hu
  have hz (p : P) (n : ℕ) := stableFramePointSources_zero (ζ p) (π p) (A p) D (h p)
    C C ε r hC.le hC.le (fun n => hP p (n + 1)) (fun n => hπ p (n + 1)) (hzero p) n
  have hhc' : ∀ n, Continuous
      (fun q : P × {v : E // ‖v‖ ≤ (1 + (1 : ℝ)) * ρ} => h q.1 n q.2.1) := by
    rw [show (1 + (1 : ℝ)) * ρ = 2 * ρ by ring]
    exact hhc
  obtain ⟨z, hzc, hz0, hzstep, hzb⟩ := exists_continuous_stableGraph_endpoints ζ π A D R
    hR hinv hπζ hA hB hζc hπc hAc h w hw hwker ρ (C * ε) 1 r hρ
    (mul_nonneg hC.le hε) zero_le_one hr hrsmall hζ hhc'
    (fun p n v u hv hu => (hN p n v u hv hu).1.trans
      (mul_le_mul_of_nonneg_right (by nlinarith : C * (1 / (128 * (C + 1))) * (1 + 1) ≤ 1 / 16)
        (norm_nonneg _)))
    (fun p n v u hv hu => (hN p n v u hv hu).2.trans
      (mul_le_mul_of_nonneg_right (by nlinarith :
        (1 / 128 + C * (1 / (128 * (C + 1)))) * (1 + 1) ≤ 1 / 16) (norm_nonneg _)))
    (fun p n => (hz p n).1) (fun p n => (hz p n).2) hsmall
  refine ⟨z, hzc, hz0, hzstep, fun p n => (hzb p n).trans_eq ?_⟩
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ContinuousCoordinateSequence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous stable sequences with prescribed torus coordinates -/

open scoped NNReal

universe u

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem exists_continuous_coordinateStable_sequence
    {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (a δ B : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hB : 0 ≤ B)
    (T : ℝ≥0) (hratio : 2 * Real.exp (-(2 + a) * T / 2) ≤ 1)
    (A : Radius → FourierL2 →L[ℝ] FourierL2)
    (hAc : Continuous (fun q : Radius × FourierL2 => A q.1 q.2))
    (κ : Radius → FourierL2 →L[ℝ] F)
    (hA : HasContinuousTorusCoordinateData (F := F) T A κ)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ δ ∧
      ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ,
      ∃ ζ : Radius → ℕ → F →L[ℝ] FourierL2,
      ∃ π : Radius → ℕ → FourierL2 →L[ℝ] F,
        (∀ L n, π L n = K • κ (expandingDiscreteRadius L T n)) ∧
        (∀ n, ContinuousOn (fun L => ζ L n) {L : Radius | L₀ ≤ L.1}) ∧
        (∀ n, Continuous (fun p : Radius × FourierL2 => π p.1 n p.2)) ∧
        (∀ L : Radius, L₀ ≤ L.1 → ∀ n, ‖ζ L n‖ ≤ 1 ∧ ‖π L n‖ ≤ C) ∧
        (∀ L : Radius, L₀ ≤ L.1 → ∀ n v, π L n (ζ L n v) = v) ∧
        ∀ (P : Type u) [TopologicalSpace P], ∀ L : P → Radius,
          Continuous L → (∀ p, L₀ ≤ (L p).1) →
          ∀ h : P → ℕ → {v : FourierL2 // ‖v‖ ≤ δ} → FourierL2,
            (∀ n, Continuous (fun q : P × {v : FourierL2 // ‖v‖ ≤ δ} => h q.1 n q.2)) →
            (∀ p n d, 0 < d → d ≤ δ → ∀ v u, ‖v.1‖ ≤ d → ‖u.1‖ ≤ d →
              ‖h p n v - h p n u‖ ≤
                B * (d + (expandingDiscreteRadius (L p) T n).1 ^ (-2 - a)) * ‖v.1 - u.1‖) →
            (∀ p n v, v.1 = 0 → ‖h p n v‖ ≤
              B * (expandingDiscreteRadius (L p) T n).1 ^ (-2 - a)) →
            ∀ w : P → FourierL2, Continuous w → (∀ p, ‖w p‖ ≤ ρ / 4) →
              (∀ p, π (L p) 0 (w p) = 0) →
              ∃ z : P → ℕ → FourierL2,
                (∀ n, Continuous (fun p => z p n)) ∧
                (∀ p, stableFrameProjection (ζ (L p) 0) (π (L p) 0) (z p 0) = w p) ∧
                (∀ p n, z p (n + 1) = A (expandingDiscreteRadius (L p) T n) (z p n) +
                  cutoffRemainderExtension δ (h p) n (z p n)) ∧
                (∀ p n, ‖z p n‖ ≤ (2 * ρ) * (1 / 2 : ℝ) ^ n) ∧
                (∀ p n, ‖z p n‖ ≤ (4 * (‖w p‖ + 2 * η)) * (1 / 2 : ℝ) ^ n) ∧
                (∀ p, ‖π (L p) 0 (z p 0)‖ ≤ ν * (‖w p‖ + 2 * η) + 2 * η) := by
  obtain ⟨K, hK, C, hC, hlinear⟩ := continuous_torusCoordinateData_discrete T A κ hA
  let κ₀ := min (1 / (128 * (C + 1))) (ν / (16 * C))
  let τ := min (1 / 128) (ν / 16)
  have hκ₀ : 0 < κ₀ := lt_min (by positivity) (by positivity)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hκsmall : κ₀ ≤ 1 / (128 * (C + 1)) := min_le_left _ _
  have hτsmall : τ ≤ 1 / 128 := min_le_left _ _
  have hflat : τ + C * κ₀ ≤ ν / 8 := by
    have hkν : C * κ₀ ≤ ν / 16 := by
      apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq
      field_simp [hC.ne']
    have htν : τ ≤ ν / 16 := min_le_right _ _
    linarith
  obtain ⟨σ, Llip, hσ, hσδ, hLlip, hlip⟩ := exists_cutoffRemainder_small_lipschitz
    a B δ κ₀ ha hB hδ hκ₀
  let ρ := σ / 2
  have hρ : 0 < ρ := by dsimp [ρ] <;> positivity
  have h2ρ : 2 * ρ = σ := by dsimp [ρ] <;> ring
  obtain ⟨Llin, ζ, π, hκ, D, R, hinv, hR, hζc, hπc, hdata⟩ := hlinear τ hτ
  have hRD : ∀ v, R (D v) = v := finiteCoordinate_rightInverse_leftInverse D R hinv
  refine ⟨K, hK, C, hC, ρ, hρ, by rw [h2ρ]; exact hσδ, ?_⟩
  intro η hη
  obtain ⟨Lforce, _, hforce⟩ := exists_cutoffResidual_small_scale a (C * B) (min (ρ / 8) η) ha (lt_min (by positivity) hη)
  let L₀ := max Llin (max Llip Lforce)
  have hL₀lip : Llip ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hL₀lin : Llin ≤ L₀ := le_max_left _ _
  have hL₀force : Lforce ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hL₀pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (hLlip.trans hL₀lip)
  let ε := B * L₀ ^ (-2 - a)
  have hε : 0 ≤ ε := mul_nonneg hB (Real.rpow_nonneg hL₀pos.le _)
  have hεmin : C * ε ≤ min (ρ / 8) η := by
    simpa only [ε, ← mul_assoc] using hforce L₀ hL₀force
  have hεsmall : C * ε ≤ ρ / 8 := hεmin.trans (min_le_left _ _)
  have hεη : C * ε ≤ η := hεmin.trans (min_le_right _ _)
  refine ⟨L₀, ζ, π, hκ, ?_, hπc,
    (fun L hL n => ⟨(hdata L (hL₀lin.trans hL)).2.1 n,
      (hdata L (hL₀lin.trans hL)).2.2.1 n⟩),
    (fun L hL => (hdata L (hL₀lin.trans hL)).1), ?_⟩
  · intro n
    apply (hζc n).mono
    intro L hL
    exact hL₀lin.trans hL
  intro P _ L hLc hL h hhc hl hz w hwc hwb hker
  have hd (p : P) := hdata (L p) (hL₀lin.trans (hL p))
  have hZc (n : ℕ) : Continuous (fun p => ζ (L p) n) :=
    (hζc n).comp_continuous hLc (fun p => hL₀lin.trans (hL p))
  have hZjoint (n : ℕ) : Continuous (fun q : P × F => ζ (L q.1) n q.2) :=
    ((hZc n).comp continuous_fst).clm_apply continuous_snd
  have hPjoint (n : ℕ) : Continuous (fun q : P × FourierL2 => π (L q.1) n q.2) :=
    (hπc n).comp ((hLc.comp continuous_fst).prodMk continuous_snd)
  have hAjoint (n : ℕ) : Continuous
      (fun q : P × FourierL2 => A (expandingDiscreteRadius (L q.1) T n) q.2) :=
    hAc.comp ((((continuous_expandingDiscreteRadius T n).comp hLc).comp
      continuous_fst).prodMk continuous_snd)
  have hpow (p : P) : (L p).1 ^ (-2 - a) ≤ L₀ ^ (-2 - a) :=
    Real.rpow_le_rpow_of_nonpos hL₀pos (hL p) (by linarith)
  have hsmall (p : P) : ‖w p‖ + 2 * (C * ε) ≤ ρ / 2 := by
    linarith [hwb p]
  have hLipSharp : ∀ p n v u, ‖v‖ ≤ 2 * ρ → ‖u‖ ≤ 2 * ρ →
      ‖cutoffRemainderExtension δ (h p) n v - cutoffRemainderExtension δ (h p) n u‖ ≤
        κ₀ * ‖v - u‖ := by
    intro p n v u hv hu
    have hh := cutoffRemainderExtension_lipschitz a (L p).1 T δ σ B
      (lt_of_lt_of_le zero_lt_one (L p).2) T.2 ha hσ hσδ hB (h p) (hl p)
      n v u (by rwa [← h2ρ]) (by rwa [← h2ρ])
    exact hh.trans (mul_le_mul_of_nonneg_right
      (hlip (L p).1 (hL₀lip.trans (hL p))) (norm_nonneg _))
  have hZero : ∀ p n, ‖cutoffRemainderExtension δ (h p) n 0‖ ≤
      ε * (Real.exp (-(2 + a) * T / 2)) ^ n := by
    intro p n
    apply (cutoffRemainderExtension_zero_bound a (L p).1 T δ B
      (lt_of_lt_of_le zero_lt_one (L p).2) hδ.le (h p) (hz p) n).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow p) hB) (by positivity)
  obtain ⟨z, hzc, hz0, hzstep, hzn⟩ := exists_continuous_stableGraph_small_remainder
    (fun p => ζ (L p)) (fun p => π (L p))
    (fun p n => A (expandingDiscreteRadius (L p) T n)) D R hR hinv
    (fun p => (hd p).1) (fun p => (hd p).2.2.2.2.1) (fun p => (hd p).2.2.2.2.2.1)
    hZjoint hPjoint hAjoint C ρ ε (Real.exp (-(2 + a) * T / 2)) hC hρ.le hε
    (Real.exp_nonneg _) hratio (fun p => (hd p).2.1) (fun p => (hd p).2.2.1)
    (fun p => (hd p).2.2.2.1)
    (fun p n => ((hd p).2.2.2.2.2.2 n).trans hτsmall)
    (fun p => cutoffRemainderExtension δ (h p))
    (continuous_cutoffRemainderExtension_on_ball δ (2 * ρ) (h2ρ ▸ hσδ) h hhc)
    (fun p n v u hv hu => (hLipSharp p n v u hv hu).trans
      (mul_le_mul_of_nonneg_right hκsmall (norm_nonneg _)))
    hZero w hwc hker hsmall
  refine ⟨z, hzc, hz0, hzstep, ?_, ?_, ?_⟩
  · intro p n
    apply (hzn p n).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [hsmall p]
  · intro p n
    apply (hzn p n).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith

  · intro p
    have hzball (n : ℕ) : ‖z p n‖ ≤ 2 * ρ := by
      apply (hzn p n).trans
      have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc
        _ ≤ 4 * (‖w p‖ + 2 * (C * ε)) :=
          mul_le_of_le_one_right (by positivity) hpow
        _ ≤ 2 * ρ := by linarith [hsmall p]
    have hhpoint : ∀ n : ℕ,
        ‖cutoffRemainderExtension δ (h p) n (z p n) -
          cutoffRemainderExtension δ (h p) n 0‖ ≤ κ₀ * ‖z p n‖ := by
      intro n
      simpa only [sub_zero] using
        hLipSharp p n (z p n) 0 (hzball n) (by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hρ.le)
    have hb := stableEndpoint_coordinate_bound (E := FourierL2) (F := F) (π (L p))
      (fun n => A (expandingDiscreteRadius (L p) T n)) D R hRD hR
      C τ κ₀ ε (4 * (‖w p‖ + 2 * (C * ε)))
      (Real.exp (-(2 + a) * T / 2)) hC.le hτ.le hκ₀.le hε (by positivity)
      (Real.exp_nonneg _) (by linarith) (fun n => (hd p).2.2.1 n)
      ((hd p).2.2.2.2.2.2) (cutoffRemainderExtension δ (h p)) (z p)
      (hzstep p) (hzn p) hhpoint (hZero p)
    apply hb.trans
    calc
      _ ≤ 2 * ((ν / 8) * (4 * (‖w p‖ + 2 * (C * ε))) + C * ε) := by
        gcongr
      _ = ν * (‖w p‖ + 2 * (C * ε)) + 2 * (C * ε) := by ring
      _ ≤ ν * (‖w p‖ + 2 * η) + 2 * η := by gcongr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelFamily
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint scale and forcing continuity of the finite-slab Duhamel operator

The operator has a uniform finite-slab bound and is strongly continuous in
the starting radius.  These two properties give joint continuity in the
radius and the forcing path, without operator-norm continuity of the free
Schrödinger propagator.
-/

open Set Filter Topology

namespace DefocusingNLS

theorem expandingDuhamelSlab_norm_le (a b k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 ≤ M) :
    ‖expandingDuhamelSlab a b k L M ha hk hL hM‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg f))).2
  intro t
  apply (expandingDuhamel_norm_le_mul a b k L ha hk hL t ‖f‖ t.2.1
    (expandingForcingExtension M hM f)
    (continuous_expandingForcingExtension M hM f).continuousOn
    (fun τ _ => ContinuousMap.norm_coe_le_norm f _)).trans
  exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg f)

theorem continuous_expandingDuhamelSlab_strong (a b k M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hM : 0 ≤ M)
    (f : C(Icc (0 : ℝ) M, FourierL2)) :
    Continuous (fun L : {L : ℝ // 1 ≤ L} => expandingDuhamelSlab a b k L.1 M ha hk L.2 hM f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let p : {L : ℝ // 1 ≤ L} × Icc (0 : ℝ) M → ExpandingFreeParameters :=
    fun z => (z.1, ⟨z.2.1, z.2.2.1⟩)
  have hp : Continuous p :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  exact (continuous_expandingDuhamel a b k ha hk _
    (continuous_expandingForcingExtension M hM f)).comp hp

theorem continuous_expandingDuhamelSlab (a b k M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hM : 0 ≤ M) :
    Continuous (fun p : {L : ℝ // 1 ≤ L} × C(Icc (0 : ℝ) M, FourierL2) =>
      expandingDuhamelSlab a b k p.1.1 M ha hk p.1.2 hM p.2) :=
  continuous_operator_apply_of_uniform_bound
    (fun L : {L : ℝ // 1 ≤ L} => expandingDuhamelSlab a b k L.1 M ha hk L.2 hM) M
    (fun L => expandingDuhamelSlab_norm_le a b k L.1 M ha hk L.2 hM)
    (continuous_expandingDuhamelSlab_strong a b k M ha hk hM)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPicardContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of the actual moving-scale Picard operator

The reaction is allowed to vary with the parameter in the topology of joint
point evaluation.  Compactness of the time slab turns this into continuity
of its forcing history.  Together with the strongly continuous free family
and the uniformly bounded Duhamel operator this gives the required path
continuity without an operator-norm assertion for Schrödinger evolution.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem continuous_expandingReactionSlab
    {P : Type*} [TopologicalSpace P] (T : ℝ)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2)) :
    Continuous (fun z : P × C(Icc (0 : ℝ) T, FourierL2) =>
      expandingReactionSlab T (F z.1) z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hF.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk (continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

theorem continuous_expandingFreeSlab (a b k T : ℝ) (ha : 0 < a) (hk : 8 < k) :
    Continuous (fun z : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingFreeSlab a b k z.1.1 T ha hk z.1.2 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let p : ({L : ℝ // 1 ≤ L} × FourierL2) × Icc (0 : ℝ) T →
      ExpandingFreeParameters × FourierL2 :=
    fun z => ((z.1.1, ⟨z.2.1, z.2.2.1⟩), z.1.2)
  have hp : Continuous p :=
    (((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_fst))
  exact (continuous_expandingFreeFamily_uncurry a b k ha hk).comp hp

theorem expandingPicard_eq_slab (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (u : C(Icc (0 : ℝ) T, FourierL2)) :
    expandingPicard a b k L T ha hk hL hT F u₀ u =
      expandingFreeSlab a b k L T ha hk hL u₀ +
        expandingDuhamelSlab a b k L T ha hk hL hT (expandingReactionSlab T F u) := by
  apply ContinuousMap.ext
  intro t
  change expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F u) =
    expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t
        (expandingForcingExtension T hT (expandingReactionSlab T F u))
  rfl

theorem continuous_expandingPicard_family
    {P : Type*} [TopologicalSpace P] (a b k T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hT : 0 ≤ T)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2))
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀) :
    Continuous (fun z : P × C(Icc (0 : ℝ) T, FourierL2) =>
      expandingPicard a b k (L z.1).1 T ha hk (L z.1).2 hT (F z.1) (u₀ z.1) z.2) := by
  simp only [expandingPicard_eq_slab]
  exact ((continuous_expandingFreeSlab a b k T ha hk).comp
    ((hL.comp continuous_fst).prodMk (hu₀.comp continuous_fst))).add
    ((continuous_expandingDuhamelSlab a b k T ha hk hT).comp
      ((hL.comp continuous_fst).prodMk (continuous_expandingReactionSlab T F hF)))

theorem continuous_expandingTimeWeight (T η : ℝ) :
    Continuous (expandingTimeWeight T η) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (Real.continuous_exp.comp
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul continuous_eval

theorem continuous_expandingBieleckiPicard_family
    {P : Type*} [TopologicalSpace P] (a b k T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hT : 0 ≤ T)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2))
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀) :
    Continuous (fun z : P × C(Icc (0 : ℝ) T, FourierL2) =>
      expandingBieleckiPicard a b k (L z.1).1 T η ha hk (L z.1).2 hT
        (F z.1) (u₀ z.1) z.2) :=
  (continuous_expandingTimeWeight T (-η)).comp
    ((continuous_expandingPicard_family a b k T ha hk hT L hL F hF u₀ hu₀).comp
      (continuous_fst.prodMk ((continuous_expandingTimeWeight T η).comp continuous_snd)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSolutionContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of bounded actual mild-solution families

The local polynomial Lipschitz estimate is used only along the actual two
solutions.  Exponential weighting gives a uniform pair contraction, so
continuity follows from continuity of the Picard map at a fixed path.  No
globally Lipschitz extension of the reaction is introduced.
-/

open Set Filter Topology

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep expandingDuhamel expandingPicard
  expandingBieleckiPicard expandingTimeWeight

theorem continuous_fixed_family_of_pair_contraction
    {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    (T : P → X → X) (z : P → X)
    (hT : ∀ x, Continuous (fun p => T p x))
    (hz : ∀ p, T p (z p) = z p)
    (hpair : ∀ p q, dist (T p (z p)) (T p (z q)) ≤ (1 / 2 : ℝ) * dist (z p) (z q)) :
    Continuous z := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ q in 𝓝 p, dist (T q (z p)) (T p (z p)) < ε / 2 :=
    (hT (z p)).continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds _ (by linarith))
  filter_upwards [he] with q hq
  have ht := dist_triangle (T q (z q)) (T q (z p)) (T p (z p))
  rw [hz q, hz p] at ht
  have hp := hpair q p
  rw [hz q] at hp
  rw [hz p] at hq
  linarith

theorem continuous_expandingMild_family
    {P : Type*} [TopologicalSpace P] (a b k T K : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2))
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀)
    (u : P → C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ p, u p = expandingPicard a b k (L p).1 T ha hk (L p).2 hT
      (F p) (u₀ p) (u p))
    (hlocal : ∀ p q t,
      ‖F p (t, u p t) - F p (t, u q t)‖ ≤ K * ‖u p t - u q t‖) :
    Continuous u := by
  let η := 2 * K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  let z : P → C(Icc (0 : ℝ) T, FourierL2) :=
    fun p => expandingTimeWeight T (-η) (u p)
  let A : P → C(Icc (0 : ℝ) T, FourierL2) → C(Icc (0 : ℝ) T, FourierL2) :=
    fun p => expandingBieleckiPicard a b k (L p).1 T η ha hk (L p).2 hT (F p) (u₀ p)
  have hA : ∀ x, Continuous (fun p => A p x) := by
    intro x
    dsimp only [A]
    exact (continuous_expandingBieleckiPicard_family a b k T η ha hk hT L hL F hF
      u₀ hu₀).comp (continuous_id.prodMk continuous_const)
  have hfix : ∀ p, A p (z p) = z p := by
    intro p
    dsimp only [A, z]
    rw [expandingBieleckiPicard]
    rw [expandingTimeWeight_cancel, ← hu p]
  have hpair : ∀ p q, dist (A p (z p)) (A p (z q)) ≤
      (1 / 2 : ℝ) * dist (z p) (z q) := by
    intro p q
    have hb := expandingBieleckiPicard_pair_dist_le a b k (L p).1 T η ha hk (L p).2
      hT hη (F p) (u₀ p) K hK (z p) (z q) (by
        intro t
        simpa only [z, expandingTimeWeight_cancel] using hlocal p q t)
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hη).mpr (by dsimp [η] <;> linarith)) dist_nonneg)
  have hz : Continuous z := continuous_fixed_family_of_pair_contraction A z hA hfix hpair
  have hc := (continuous_expandingTimeWeight T η).comp hz
  simpa only [Function.comp_def, z, expandingTimeWeight_cancel] using hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPerturbationContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of the actual nonlinear perturbation with varying scale

The profile, residual and initial perturbation may all vary continuously.
Every bounded family solving the actual local polynomial equation is then
continuous in the finite-slab norm.  This applies to the small solutions
already constructed by the uniform nonlinear step theorem.
-/

open Set

namespace DefocusingNLS

theorem continuous_expandingRadiusCurve_family
    {P : Type*} [TopologicalSpace P] (T : ℝ)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L) :
    Continuous (fun z : P × Icc (0 : ℝ) T =>
      expandingRadiusCurve (L z.1).1 T (L z.1).2 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (hL.comp continuous_fst)).mul
    (Real.continuous_exp.comp ((continuous_subtype_val.comp continuous_snd).div_const 2))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint scale and data continuity of the actual profile propagator

The potential is the derivative of the actual odd-power map.  Its strong
joint continuity and uniform boundedness suffice on a finite slab; the
Schrödinger group is never required to be continuous in operator norm.
-/

open Set

namespace DefocusingNLS

theorem continuous_expandingProfileReaction_family
    {P : Type*} [TopologicalSpace P] (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (q g : P → C(Icc (0 : ℝ) T, FourierL2)) (hq : Continuous q) (hg : Continuous g) :
    Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) =>
      expandingProfileReaction a k T ha ha1 hk m
        (expandingRadiusCurve (L z.1).1 T (L z.1).2) (q z.1) (g z.1) z.2) := by
  have hl : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) =>
      expandingRadiusCurve (L z.1).1 T (L z.1).2 z.2.1) :=
    (continuous_expandingRadiusCurve_family T L hL).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hqv : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => q z.1 z.2.1) :=
    continuous_eval.comp ((hq.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hgv : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => g z.1 z.2.1) :=
    continuous_eval.comp ((hg.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  exact (((continuous_expandingLinearization_scale a k ha ha1 hk m).comp
    (hl.prodMk (hqv.prodMk (continuous_snd.comp continuous_snd)))).const_smul
      (-Complex.I : ℂ)).add hgv

theorem continuous_expandingProfileTrajectory_family
    {P : Type*} [TopologicalSpace P] (a b k T R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (hR : 0 ≤ R)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (q : P → C(Icc (0 : ℝ) T, FourierL2)) (hq : Continuous q)
    (hqbound : ∀ p t, ‖q p t‖ ≤ R)
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀) :
    Continuous (fun p => expandingProfileTrajectory a b k (L p).1 T ha ha1 hk
      (L p).2 hT m R hR (q p) (hqbound p) (u₀ p)) := by
  obtain ⟨K, hK, hbound⟩ := exists_expandingProfileReaction_lipschitz a k ha ha1 hk m R hR
  let u := fun p => expandingProfileTrajectory a b k (L p).1 T ha ha1 hk
    (L p).2 hT m R hR (q p) (hqbound p) (u₀ p)
  apply continuous_expandingMild_family a b k T K ha hk hT hK L hL
    (fun p => expandingProfileReaction a k T ha ha1 hk m
      (expandingRadiusCurve (L p).1 T (L p).2) (q p) 0)
    (continuous_expandingProfileReaction_family a k T ha ha1 hk m L hL q (fun _ => 0)
      hq continuous_const) u₀ hu₀ u
  · intro p
    apply ContinuousMap.ext
    intro t
    exact expandingProfileTrajectory_eq a b k (L p).1 T ha ha1 hk (L p).2 hT m R hR
      (q p) (hqbound p) (u₀ p) t
  · intro p j t
    exact hbound T (expandingRadiusCurve (L p).1 T (L p).2) (q p) 0 (hqbound p)
      t (u p t) (u j t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffPathContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scale continuity of the actual sampled cutoff histories

The smooth profile and exact cutoff residual vary continuously in the
finite-time path norm.  This supplies the concrete parameter hypotheses
for the nonlinear step continuity theorem.
-/

open Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_sampledCutoffProfilePath (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fun L : {L : ℝ // 1 ≤ L} =>
      sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2 χ hχ Q hQ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_cutoffProfile_sample a k ha ha1 hk χ hχ Q hQ).comp
    (continuous_expandingRadiusCurve_family T id continuous_id)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffEndpointContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of the actual cutoff linear endpoint -/

open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] cutoffProfileEndpoint expandingProfileTrajectory

theorem continuous_cutoffProfileEndpoint (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (m : ℕ) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk χ hχ Qp hQp L‖ ≤ Q)
    (T : ℝ≥0) :
    Continuous (fun p : Radius × FourierL2 =>
      cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T p.1 p.2) := by
  have hq := (continuous_sampledCutoffProfilePath a k T ha ha1 hk χ hχ Qp hQp).comp
    (continuous_fst : Continuous (fun p : Radius × FourierL2 => p.1))
  have hc := continuous_expandingProfileTrajectory_family a b k T Q ha ha1 hk T.2 m hQ
    (fun p : Radius × FourierL2 => p.1) continuous_fst
    (fun p : Radius × FourierL2 => sampledCutoffProfilePath a k p.1.1 T ha ha1 hk p.1.2 χ hχ Qp hQp)
    hq (fun p t => hqb (expandingRadiusCurve p.1.1 T p.1.2 t))
    (fun p : Radius × FourierL2 => p.2) continuous_snd
  simpa only [cutoffProfileEndpoint_apply, Function.comp_def] using
    (continuous_eval_const ⟨T, T.2, le_rfl⟩).comp hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSlabGluing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Gluing the finite trajectories selected by a stable endpoint sequence

Adjacent closed slabs agree at their endpoints.  Their locally finite cover
therefore gives one continuous trajectory, with the same geometric decay
between the discrete times.  This is a supporting construction; its inputs
are actual finite trajectories and their proved endpoint identities.
-/

open Set Filter Topology

namespace DefocusingNLS

section Topological

variable {E : Type*} [TopologicalSpace E]

theorem gluedSlabPath_at (M : ℝ) (hM : 0 < M)
    (u : ℕ → C(Icc (0 : ℝ) M, E))
    (hjoin : ∀ n, u n ⟨M, hM.le, le_rfl⟩ = u (n + 1) ⟨0, le_rfl, hM.le⟩)
    (n : ℕ) (s : Icc (0 : ℝ) M) :
    gluedSlabPath M hM u hjoin ((n : ℝ) * M + s) = u n s := by
  rw [gluedSlabPath_eq M hM u hjoin n _ ⟨by linarith [s.2.1], by linarith [s.2.2]⟩]
  unfold equalSlabPiece
  rw [add_sub_cancel_left, projIcc_of_mem _ s.2]

end Topological

theorem gluedSlabPath_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    (M : ℝ) (hM : 0 < M) (u : ℕ → C(Icc (0 : ℝ) M, E))
    (hjoin : ∀ n, u n ⟨M, hM.le, le_rfl⟩ = u (n + 1) ⟨0, le_rfl, hM.le⟩)
    (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ n s, ‖u n s‖ ≤ C * r ^ n) :
    Tendsto (gluedSlabPath M hM u hjoin) atTop (𝓝 0) := by
  have hfloor : Tendsto (fun t : ℝ => ⌊t / M⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hM)
  have hdecay : Tendsto (fun t : ℝ => C * r ^ ⌊t / M⌋₊) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp hfloor).const_mul C
  apply squeeze_zero_norm' _ hdecay
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [gluedSlabPath_eq M hM u hjoin _ t (equalSlabInterval_floor M hM t ht)]
  exact hu _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSlabMild
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # From adjacent mild equations to the global similarity equation

The exact restart identity transports the actual forcing at each successive
radius.  Consequently a continuous path satisfying the equation on every
equal slab satisfies the original mild equation on every finite interval.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

@[simp] theorem expandingPicard_initial (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (u : C(Icc (0 : ℝ) T, FourierL2)) :
    expandingPicard a b k L T ha hk hL hT F u₀ u ⟨0, le_rfl, hT⟩ = u₀ := by
  change expandingFreeStep a b k L 0 ha hk hL le_rfl u₀ +
    expandingDuhamel a b k L ha hk hL 0 _ = u₀
  rw [expandingFreeStep_zero]
  simp [expandingDuhamel]

theorem expandingDuhamel_congr_on (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (r q : ℝ → FourierL2)
    (heq : EqOn r q (Icc 0 t)) :
    expandingDuhamel a b k L ha hk hL t r =
      expandingDuhamel a b k L ha hk hL t q := by
  unfold expandingDuhamel
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simp only [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hs, heq hs]

theorem expandingMild_global_of_local (a b k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 < M)
    (u r : ℝ → FourierL2) (hr : ContinuousOn r (Ici 0))
    (hloc : ∀ (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 M),
      u ((n : ℝ) * M + s) =
        expandingFreeStep a b k (expandingRadius L ((n : ℝ) * M)) s ha hk
          (hL.trans (expandingRadius_ge L _ hL (by positivity))) hs.1
          (u ((n : ℝ) * M)) +
        expandingDuhamel a b k (expandingRadius L ((n : ℝ) * M)) ha hk
          (hL.trans (expandingRadius_ge L _ hL (by positivity))) s
          (fun τ => r ((n : ℝ) * M + τ)))
    (t : ℝ) (ht : 0 ≤ t) :
    u t = expandingFreeStep a b k L t ha hk hL ht (u 0) +
      expandingDuhamel a b k L ha hk hL t r := by
  have hgrid (n : ℕ) :
      u ((n : ℝ) * M) =
        expandingFreeStep a b k L ((n : ℝ) * M) ha hk hL (by positivity) (u 0) +
          expandingDuhamel a b k L ha hk hL ((n : ℝ) * M) r := by
    induction n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, expandingFreeStep_zero,
          ContinuousLinearMap.id_apply]
        simp [expandingDuhamel]
    | succ n ih =>
        have hn : 0 ≤ (n : ℝ) * M := by positivity
        have hrestart := expandingMild_restart a b k L ((n : ℝ) * M) M
          ha hk hL hn hM.le r (hr.mono (fun _ hx => hx.1)) (u 0)
        have he := hloc n M ⟨hM.le, le_rfl⟩
        rw [ih] at he
        have hresult := he.trans hrestart.symm
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hresult
  let n := ⌊t / M⌋₊
  let s := t - (n : ℝ) * M
  have hn : 0 ≤ (n : ℝ) * M := by positivity
  have hinterval := equalSlabInterval_floor M hM t ht
  have hs : s ∈ Icc 0 M := by
    constructor <;> dsimp [s, n] <;> linarith [hinterval.1, hinterval.2]
  have he : (n : ℝ) * M + s = t := by dsimp [s] <;> ring
  have hrestart := expandingMild_restart a b k L ((n : ℝ) * M) s ha hk hL hn hs.1 r
    (hr.mono (fun _ hx => hx.1)) (u 0)
  have hresult := hloc n s hs
  rw [hgrid n] at hresult
  simpa only [he] using hresult.trans hrestart.symm

theorem continuousOn_expandingGlobalReaction (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (m : ℕ) (u : ℝ → FourierL2) (hu : ContinuousOn u (Ici 0)) :
    ContinuousOn (expandingGlobalReaction a k L ha ha1 hk hL m u) (Ici 0) := by
  let R : ℝ → {R : ℝ // 1 ≤ R} := fun t =>
    ⟨expandingRadius L (max 0 t),
      hL.trans (expandingRadius_ge L _ hL (le_max_left _ _))⟩
  have hR : Continuous R := by
    apply Continuous.subtype_mk
    unfold expandingRadius
    fun_prop
  exact ((continuous_expandingOddPower_scale a k ha ha1 hk m).comp_continuousOn
    (hR.continuousOn.prodMk hu)).const_smul (-Complex.I)

theorem expandingGlobalReaction_history (a k L S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hS : 0 ≤ S)
    (m : ℕ) (u : ℝ → FourierL2) (hu : ContinuousOn u (Ici 0))
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    expandingGlobalReaction a k L ha ha1 hk hL m u t =
      expandingReactionHistory S hS
        (expandingNonlinearReaction a k L S ha ha1 hk hL m)
        (expandingSlabRestriction u hu S) t := by
  simp only [expandingReactionHistory, projIcc_of_mem _ ht]
  change (-Complex.I) • expandingOddPower a k (expandingRadius L (max 0 t))
    ha ha1 hk _ m (u t) =
      (-Complex.I) • expandingOddPower a k (expandingRadius L t) ha ha1 hk _ m (u t)
  simp only [max_eq_right ht.1]

theorem expandingGlobal_picard_of_local (a b k L M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 < M)
    (m : ℕ) (u : ℝ → FourierL2) (hu : ContinuousOn u (Ici 0))
    (hloc : ∀ (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 M),
      u ((n : ℝ) * M + s) =
        expandingFreeStep a b k (expandingRadius L ((n : ℝ) * M)) s ha hk
          (hL.trans (expandingRadius_ge L _ hL (by positivity))) hs.1
          (u ((n : ℝ) * M)) +
        expandingDuhamel a b k (expandingRadius L ((n : ℝ) * M)) ha hk
          (hL.trans (expandingRadius_ge L _ hL (by positivity))) s
          (fun τ => expandingGlobalReaction a k L ha ha1 hk hL m u ((n : ℝ) * M + τ)))
    (S : ℝ) (hS : 0 < S) :
    expandingSlabRestriction u hu S =
      expandingPicard a b k L S ha hk hL hS.le
        (expandingNonlinearReaction a k L S ha ha1 hk hL m) (u 0)
        (expandingSlabRestriction u hu S) := by
  apply ContinuousMap.ext
  intro t
  change u t = expandingFreeStep a b k L t ha hk hL t.2.1 (u 0) + _
  rw [expandingMild_global_of_local a b k L M ha hk hL hM u
    (expandingGlobalReaction a k L ha ha1 hk hL m u)
    (continuousOn_expandingGlobalReaction a k L ha ha1 hk hL m u hu) hloc t t.2.1]
  congr 1
  apply expandingDuhamel_congr_on
  intro τ hτ
  exact expandingGlobalReaction_history a k L S ha ha1 hk hL hS.le m u hu τ
    ⟨hτ.1, hτ.2.trans t.2.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSlabTrajectory
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joining actual nonlinear similarity slabs

The finite paths here solve the polynomial equation at the correctly
advanced radius.  Their endpoint identity produces a global path solving
that same equation on every finite interval.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep gluedSlabPath

theorem expandingGluedSlabs_local (a b k L M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 < M)
    (m : ℕ) (W : ℕ → C(Icc (0 : ℝ) M, FourierL2))
    (hjoin : ∀ n, W n ⟨M, hM.le, le_rfl⟩ = W (n + 1) ⟨0, le_rfl, hM.le⟩)
    (hsol : ∀ n,
      W n = expandingPicard a b k (expandingRadius L ((n : ℝ) * M)) M ha hk
        (hL.trans (expandingRadius_ge L _ hL (by positivity))) hM.le
        (expandingNonlinearReaction a k (expandingRadius L ((n : ℝ) * M)) M ha ha1 hk
          (hL.trans (expandingRadius_ge L _ hL (by positivity))) m)
        (W n ⟨0, le_rfl, hM.le⟩) (W n))
    (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 M) :
    let u := gluedSlabPath M hM W hjoin
    u ((n : ℝ) * M + s) =
      expandingFreeStep a b k (expandingRadius L ((n : ℝ) * M)) s ha hk
        (hL.trans (expandingRadius_ge L _ hL (by positivity))) hs.1
        (u ((n : ℝ) * M)) +
      expandingDuhamel a b k (expandingRadius L ((n : ℝ) * M)) ha hk
        (hL.trans (expandingRadius_ge L _ hL (by positivity))) s
        (fun τ => expandingGlobalReaction a k L ha ha1 hk hL m u ((n : ℝ) * M + τ)) := by
  intro u
  let Ln := expandingRadius L ((n : ℝ) * M)
  have hLn : 1 ≤ Ln := hL.trans (expandingRadius_ge L _ hL (by positivity))
  let r := expandingReactionHistory M hM.le
    (expandingNonlinearReaction a k Ln M ha ha1 hk hLn m) (W n)
  have he := congrArg (fun f : C(Icc (0 : ℝ) M, FourierL2) => f ⟨s, hs⟩) (hsol n)
  change W n ⟨s, hs⟩ = expandingFreeStep a b k Ln s ha hk hLn hs.1
    (W n ⟨0, le_rfl, hM.le⟩) + expandingDuhamel a b k Ln ha hk hLn s r at he
  have hzero : u ((n : ℝ) * M) = W n ⟨0, le_rfl, hM.le⟩ := by
    simpa only [add_zero] using gluedSlabPath_at M hM W hjoin n ⟨0, le_rfl, hM.le⟩
  rw [show u ((n : ℝ) * M + s) = W n ⟨s, hs⟩ from
    gluedSlabPath_at M hM W hjoin n ⟨s, hs⟩, hzero, he]
  congr 1
  apply expandingDuhamel_congr_on
  intro τ hτ
  have hτM : τ ∈ Icc 0 M := ⟨hτ.1, hτ.2.trans hs.2⟩
  have hpos : 0 ≤ (n : ℝ) * M + τ := add_nonneg (by positivity) hτ.1
  have huτ : u ((n : ℝ) * M + τ) = W n ⟨τ, hτM⟩ :=
    gluedSlabPath_at M hM W hjoin n ⟨τ, hτM⟩
  dsimp only [r, expandingReactionHistory]
  rw [projIcc_of_mem _ hτM]
  change (-Complex.I) • expandingOddPower a k (expandingRadius Ln τ) ha ha1 hk _ m
    (W n ⟨τ, hτM⟩) = _
  simp only [expandingGlobalReaction, max_eq_right hpos, huτ]
  simp only [Ln, expandingRadius_add]

theorem expandingGluedSlabs_picard (a b k L M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 < M)
    (m : ℕ) (W : ℕ → C(Icc (0 : ℝ) M, FourierL2))
    (hjoin : ∀ n, W n ⟨M, hM.le, le_rfl⟩ = W (n + 1) ⟨0, le_rfl, hM.le⟩)
    (hsol : ∀ n,
      W n = expandingPicard a b k (expandingRadius L ((n : ℝ) * M)) M ha hk
        (hL.trans (expandingRadius_ge L _ hL (by positivity))) hM.le
        (expandingNonlinearReaction a k (expandingRadius L ((n : ℝ) * M)) M ha ha1 hk
          (hL.trans (expandingRadius_ge L _ hL (by positivity))) m)
        (W n ⟨0, le_rfl, hM.le⟩) (W n))
    (S : ℝ) (hS : 0 < S) :
    let u := gluedSlabPath M hM W hjoin
    expandingSlabRestriction u (continuousOn_gluedSlabPath M hM W hjoin) S =
      expandingPicard a b k L S ha hk hL hS.le
        (expandingNonlinearReaction a k L S ha ha1 hk hL m) (u 0)
        (expandingSlabRestriction u (continuousOn_gluedSlabPath M hM W hjoin) S) := by
  exact expandingGlobal_picard_of_local a b k L M ha ha1 hk hL hM m _
    (continuousOn_gluedSlabPath M hM W hjoin)
    (expandingGluedSlabs_local a b k L M ha ha1 hk hL hM m W hjoin hsol) S hS

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffGlobalOrbit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A global cutoff orbit from compatible nonlinear steps

The profile is the actual sampled cutoff of the smooth stationary function.
Compatible step solutions with geometric perturbation bounds give a global
nonlinear trajectory, with vanishing error relative to that same profile.
The stable graph supplies these endpoint data in the subsequent application.
-/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem sampledCutoffProfileOrbit_at (a k L M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 < M)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : ℕ) (s : Icc (0 : ℝ) M) :
    sampledCutoffProfileOrbit a k L ha1 hk hL χ hχ Q hQ ((n : ℝ) * M + s) =
      sampledCutoffProfilePath a k (expandingRadius L ((n : ℝ) * M)) M ha ha1 hk
        (hL.trans (expandingRadius_ge L _ hL (by positivity))) χ hχ Q hQ s := by
  have hpos : 0 ≤ (n : ℝ) * M + s := add_nonneg (by positivity) s.2.1
  unfold sampledCutoffProfileOrbit
  simp only [max_eq_right hpos]
  change sampledCutoffProfileAtRadius a k ha1 hk χ hχ Q hQ _ =
    sampledCutoffProfileAtRadius a k ha1 hk χ hχ Q hQ _
  congr 1
  apply Subtype.ext
  exact (expandingRadius_add L ((n : ℝ) * M) s).symm

theorem exists_cutoffGlobal_orbit_of_steps (a b k L M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 < M) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (x : ℕ → FourierL2) (V : ℕ → C(Icc (0 : ℝ) M, FourierL2))
    (hVM : ∀ n, V n ⟨M, hM.le, le_rfl⟩ = x (n + 1))
    (hsol : ∀ n : ℕ,
      let Ln := expandingRadius L ((n : ℝ) * M)
      let hLn := hL.trans (expandingRadius_ge L ((n : ℝ) * M) hL (by positivity))
      let q := sampledCutoffProfilePath a k Ln M ha ha1 hk hLn χ hχ Q hQ
      q + V n = expandingPicard a b k Ln M ha hk hLn hM.le
        (expandingNonlinearReaction a k Ln M ha ha1 hk hLn m)
        (q ⟨0, le_rfl, hM.le⟩ + x n) (q + V n))
    (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hVbound : ∀ n, ‖V n‖ ≤ C * r ^ n) :
    ∃ u : ℝ → FourierL2, ∃ hu : ContinuousOn u (Ici 0),
      u 0 = sampledCutoffProfileOrbit a k L ha1 hk hL χ hχ Q hQ 0 + x 0 ∧
      (∀ (S : ℝ) (hS : 0 < S), expandingSlabRestriction u hu S =
        expandingPicard a b k L S ha hk hL hS.le
          (expandingNonlinearReaction a k L S ha ha1 hk hL m) (u 0)
          (expandingSlabRestriction u hu S)) ∧
      Tendsto (fun s => ‖u s - sampledCutoffProfileOrbit a k L ha1 hk hL χ hχ Q hQ s‖)
        atTop (𝓝 0) := by
  let q : ℕ → C(Icc (0 : ℝ) M, FourierL2) := fun n =>
    sampledCutoffProfilePath a k (expandingRadius L ((n : ℝ) * M)) M ha ha1 hk
      (hL.trans (expandingRadius_ge L _ hL (by positivity))) χ hχ Q hQ
  let W := fun n => q n + V n
  let qglob := sampledCutoffProfileOrbit a k L ha1 hk hL χ hχ Q hQ
  have hV0 (n : ℕ) : V n ⟨0, le_rfl, hM.le⟩ = x n := by
    have hz := congrArg (fun f : C(Icc (0 : ℝ) M, FourierL2) => f ⟨0, le_rfl, hM.le⟩)
      (hsol n)
    simp only [ContinuousMap.add_apply, expandingPicard_initial] at hz
    exact add_left_cancel hz
  have hq (n : ℕ) (s : Icc (0 : ℝ) M) :
      qglob ((n : ℝ) * M + s) = q n s :=
    sampledCutoffProfileOrbit_at a k L M ha ha1 hk hL hM χ hχ Q hQ n s
  have hqjoin (n : ℕ) : q n ⟨M, hM.le, le_rfl⟩ = q (n + 1) ⟨0, le_rfl, hM.le⟩ := by
    rw [← hq n, ← hq (n + 1)]
    congr 1
    push_cast
    ring
  have hjoinV (n : ℕ) : V n ⟨M, hM.le, le_rfl⟩ = V (n + 1) ⟨0, le_rfl, hM.le⟩ :=
    (hVM n).trans (hV0 (n + 1)).symm
  have hjoinW (n : ℕ) : W n ⟨M, hM.le, le_rfl⟩ = W (n + 1) ⟨0, le_rfl, hM.le⟩ := by
    change q n _ + V n _ = q (n + 1) _ + V (n + 1) _
    rw [hqjoin n, hjoinV n]
  let u := gluedSlabPath M hM W hjoinW
  let v := gluedSlabPath M hM V hjoinV
  have hu : ContinuousOn u (Ici 0) := continuousOn_gluedSlabPath M hM W hjoinW
  have hWsol (n : ℕ) :
      W n = expandingPicard a b k (expandingRadius L ((n : ℝ) * M)) M ha hk
        (hL.trans (expandingRadius_ge L _ hL (by positivity))) hM.le
        (expandingNonlinearReaction a k (expandingRadius L ((n : ℝ) * M)) M ha ha1 hk
          (hL.trans (expandingRadius_ge L _ hL (by positivity))) m)
        (W n ⟨0, le_rfl, hM.le⟩) (W n) := by
    simpa only [W, ContinuousMap.add_apply, hV0] using hsol n
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · have hu0 := gluedSlabPath_at M hM W hjoinW 0 ⟨0, le_rfl, hM.le⟩
    have hq0 := hq 0 ⟨0, le_rfl, hM.le⟩
    simp only [Nat.cast_zero, zero_mul, add_zero] at hu0 hq0
    change u 0 = W 0 ⟨0, le_rfl, hM.le⟩ at hu0
    change u 0 = qglob 0 + x 0
    rw [hu0]
    change q 0 _ + V 0 _ = _
    rw [hV0, hq0]
  · intro S hS
    exact expandingGluedSlabs_picard a b k L M ha ha1 hk hL hM m W hjoinW hWsol S hS
  · have hv : Tendsto v atTop (𝓝 0) := gluedSlabPath_tendsto_zero M hM V hjoinV C r hr hr1
      (fun n s => (ContinuousMap.norm_coe_le_norm (V n) s).trans (hVbound n))
    have heq : (fun s => u s - qglob s) =ᶠ[atTop] v := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      let n := ⌊t / M⌋₊
      let s : Icc (0 : ℝ) M := ⟨t - (n : ℝ) * M, by
        have hh := equalSlabInterval_floor M hM t ht
        constructor <;> dsimp [n] <;> linarith [hh.1, hh.2]⟩
      have he : (n : ℝ) * M + s = t := by dsimp [s] <;> ring
      have hut := gluedSlabPath_at M hM W hjoinW n s
      have hvt := gluedSlabPath_at M hM V hjoinV n s
      have hqt := hq n s
      rw [he] at hut hvt hqt
      change u t = W n s at hut
      change v t = V n s at hvt
      change u t - qglob t = v t
      rw [hut, hvt, hqt]
      change q n s + V n s - q n s = V n s
      abel
    simpa using (hv.congr' heq.symm).norm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphStepDecay
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Endpoint decay controls the actual nonlinear path between steps -/

open Set

namespace DefocusingNLS

theorem cutoffStep_path_geometric_bound (a L M A B : ℝ)
    (hL : 0 < L) (hA : 0 ≤ A)
    (hratio : Real.exp (-(2 + a) * M / 2) ≤ 1 / 2)
    (x : ℕ → FourierL2) (V : ℕ → C(Icc (0 : ℝ) M, FourierL2))
    (hx : ∀ n, ‖x n‖ ≤ B * (1 / 2 : ℝ) ^ n)
    (hV : ∀ n, ‖V n‖ ≤ A * (‖x n‖ + (expandingRadius L ((n : ℝ) * M)) ^ (-2 - a))) :
    ∀ n, ‖V n‖ ≤ (A * (B + L ^ (-2 - a))) * (1 / 2 : ℝ) ^ n := by
  intro n
  have hp : (Real.exp (-(2 + a) * M / 2)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hratio n
  have hres : (expandingRadius L ((n : ℝ) * M)) ^ (-2 - a) ≤
      L ^ (-2 - a) * (1 / 2 : ℝ) ^ n := by
    rw [expandingRadius_discrete_residual a L M hL n]
    exact mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hL.le _)
  calc
    ‖V n‖ ≤ A * (‖x n‖ + (expandingRadius L ((n : ℝ) * M)) ^ (-2 - a)) := hV n
    _ ≤ A * (B * (1 / 2 : ℝ) ^ n + L ^ (-2 - a) * (1 / 2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (add_le_add (hx n) hres) hA
    _ = (A * (B + L ^ (-2 - a))) * (1 / 2 : ℝ) ^ n := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ContinuousCoordinateStableOrbit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The global stable graph retains its localized physical coordinates -/

open Set Filter Topology
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] HasContinuousCoordinateStableOrbits
  HasContinuousTorusCoordinateData cutoffProfileEndpoint expandingPicard
  sampledCutoffProfileOrbit expandingNonlinearReaction

theorem exists_continuous_coordinateStable_orbits {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk χ hχ Qp hQp L‖ ≤ Q)
    (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (hratio : 2 * Real.exp (-(2 + a) * T / 2) ≤ 1)
    (κ : Radius → FourierL2 →L[ℝ] F)
    (hlinear : HasContinuousTorusCoordinateData (F := F) T
      (cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T) κ)
    (hnonlinear : HasContinuousCutoffNonlinearSteps a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T) :
    HasContinuousCoordinateStableOrbits (F := F) a b k ha ha1 hk m χ hχ Qp hQp κ := by
  classical
  unfold HasContinuousCoordinateStableOrbits
  intro ν hν
  obtain ⟨δ, Lnl, B, hδ, _, hB, V, h, hcV, hch, hsol, hV, hend, hzero, hlip⟩ := hnonlinear
  obtain ⟨K, hK, C, hC, ρ, hρ, hρδ, hfamily⟩ :=
    exists_continuous_coordinateStable_sequence a δ B ha hδ hB.le T hratio
      (cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T)
      (continuous_cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T) κ hlinear ν hν
  refine ⟨ρ, hρ, C, hC, K, hK, ?_⟩
  intro η hη
  obtain ⟨Lg, ζ, π, hκ, hζc, hπc, hbound, hπζ, hseq⟩ := hfamily η hη
  let L₀ := max Lg Lnl
  let ζ₀ := fun L => ζ L 0
  let π₀ := fun L => K • κ L
  have hpizero (L : Radius) : π L 0 = π₀ L :=
    (hκ L 0).trans (by rw [expandingDiscreteRadius_zero])
  let P := CutoffStableParameter ρ L₀ π₀
  let l : P → Radius := fun p => p.1.1
  let w : P → FourierL2 := fun p => p.1.2
  have hlc : Continuous l := continuous_fst.comp continuous_subtype_val
  have hwc : Continuous w := continuous_snd.comp continuous_subtype_val
  have hl (p : P) : Lg ≤ (l p).1 := (le_max_left _ _).trans p.2.1
  let ln := fun n (p : P) => expandingDiscreteRadius (l p) T n
  have hln (n : ℕ) (p : P) : Lnl ≤ (ln n p).1 :=
    ((le_max_right _ _).trans p.2.1).trans (expandingDiscreteRadius_ge (l p) T n)
  let r := fun n (p : P) => (⟨(ln n p).1, (ln n p).2, hln n p⟩ : {R : ℝ // 1 ≤ R ∧ Lnl ≤ R})
  have hrc (n : ℕ) : Continuous (r n) :=
    (continuous_subtype_val.comp ((continuous_expandingDiscreteRadius T n).comp hlc)).subtype_mk _
  let H := fun p n v => h (r n p, v)
  have hHc (n : ℕ) : Continuous (fun q : P × {v : FourierL2 // ‖v‖ ≤ δ} => H q.1 n q.2) :=
    hch.comp (((hrc n).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨z, hzc, hz0, hzstep, hzn, hsharp, hflat⟩ := hseq P l hlc hl H hHc
    (fun p n d hd hdδ v u hv hu => hlip d hd hdδ (r n p) v u hv hu)
    (fun p n v hv => hzero (r n p, v) hv)
    w hwc (fun p => p.2.2.1) (fun p => by
      rw [hpizero]
      exact p.2.2.2)
  refine ⟨L₀, ζ₀, ?_, ?_, ?_, (fun p => z p 0), hzc 0, ?_⟩
  · apply (hζc 0).mono
    intro L hL
    exact (le_max_left Lg Lnl).trans hL
  · have he : (fun p : Radius × FourierL2 => π₀ p.1 p.2) =
        (fun p : Radius × FourierL2 => π p.1 0 p.2) := by
      funext p
      rw [hpizero]
    rw [he]
    exact hπc 0
  · intro L hL
    have hLg : Lg ≤ L.1 := (le_max_left _ _).trans hL
    simpa only [hpizero] using
      (show (∀ v, π L 0 (ζ L 0 v) = v) ∧ ‖ζ L 0‖ ≤ 1 ∧ ‖π L 0‖ ≤ C from
        ⟨hπζ L hLg 0, (hbound L hLg 0).1, (hbound L hLg 0).2⟩)
  · intro p
    refine ⟨by simpa using hzn p 0, by simpa using hsharp p 0, ?_, ?_, ?_⟩
    · simpa only [hpizero] using hz0 p
    · simpa only [hpizero] using hflat p
    · have hzδ (n : ℕ) : ‖z p n‖ ≤ δ := (hzn p n).trans ((mul_le_of_le_one_right
        (by positivity : 0 ≤ 2 * ρ) (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).trans hρδ)
      let Z := fun n => (⟨z p n, hzδ n⟩ : {f : FourierL2 // ‖f‖ ≤ δ})
      let W := fun n => V (r n p, Z n)
      have hWM (n : ℕ) : W n ⟨T, T.2, le_rfl⟩ = z p (n + 1) := by
        calc
          _ = cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T (ln n p) (z p n) +
              H p n (Z n) := hend (r n p, Z n)
          _ = cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T (ln n p) (z p n) +
              cutoffRemainderExtension δ (H p) n (z p n) := by
            rw [cutoffRemainderExtension, dite_eq_left (hzδ n)]
          _ = _ := (hzstep p n).symm
      have hWbound (n : ℕ) : ‖W n‖ ≤ B * (‖z p n‖ +
          (expandingRadius (l p).1 ((n : ℝ) * T)) ^ (-2 - a)) := hV (r n p, Z n)
      have hr : Real.exp (-(2 + a) * T / 2) ≤ 1 / 2 := by linarith
      have hWgeo := cutoffStep_path_geometric_bound a (l p).1 T B (2 * ρ)
        (lt_of_lt_of_le zero_lt_one (l p).2) hB.le hr (z p) W (hzn p) hWbound
      exact exists_cutoffGlobal_orbit_of_steps a b k (l p).1 T ha ha1 hk (l p).2 hT m χ hχ Qp hQp
        (z p) W hWM (fun n => hsol (r n p, Z n))
        (B * (2 * ρ + (l p).1 ^ (-2 - a))) (1 / 2) (by norm_num) (by norm_num) hWgeo

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteCoordinateComplete
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Completeness of the image of finite-dimensional real coordinates. -/

namespace DefocusingNLS

theorem finiteCoordinate_complete {H F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : H →L[ℝ] F) : CompleteSpace c.range :=
  FiniteDimensional.complete ℝ c.range

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_DiagonalCoordinateStableOrbit
attribute [-simp] _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Global stable orbits in the retained diagonal coordinates -/

open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local irreducible] HasContinuousCoordinateStableOrbits HasContinuousTorusCoordinateData

theorem continuousDiagonalCoordinateOrbits_of_linear_oai
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk χ hχ Qp hQp L‖ ≤ Q)
    (π : HomogeneousY a k →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (hlinear : HasContinuousDiagonalCoordinateData a k ha ha1 hk π G hspan hspec χ
      (cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb))
    (hnonlinear : ∀ T : ℝ≥0, HasContinuousCutoffNonlinearSteps a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T) :
    HasContinuousDiagonalCoordinateOrbits a b k ha ha1 hk m χ hχ Qp hQp π G hspan hspec := by
  obtain ⟨T₀, _, hT₀⟩ := hlinear
  let c := diagonalRealCoordinates π G hspan hspec
  let : FiniteDimensional ℝ (SymmetryCoordinates G) :=
    FiniteDimensional.trans ℝ ℂ (SymmetryCoordinates G)
  let : CompleteSpace c.range := finiteCoordinate_complete c
  obtain ⟨M₀, hM₀, hM⟩ := exists_cutoffStep_geometric_ratio a ha
  let T : ℝ≥0 := ⟨max T₀ M₀, hM₀.le.trans (le_max_right _ _)⟩
  have hT : 0 < (T : ℝ) := hM₀.trans_le (le_max_right _ _)
  have hr : 2 * Real.exp (-(2 + a) * T / 2) ≤ 1 :=
    (hM T (le_max_right _ _)).trans (by norm_num)
  have hlin := hT₀ T (le_max_left _ _)
  exact exists_continuous_coordinateStable_orbits a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T hT hr
    (expandingCoordinates a k ha ha1 hk χ c.rangeRestrict) hlin (hnonlinear T)

end DefocusingNLS

end OAI
end

theorem solution.{u_1} : type_of% @OAI.DefocusingNLS.continuousDiagonalCoordinateOrbits_of_linear_oai.{u_1} := @OAI.DefocusingNLS.continuousDiagonalCoordinateOrbits_of_linear_oai.{u_1}
