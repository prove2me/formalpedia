-- Prove2me | solution 1 for OAI.DefocusingNLS.stable_blowup
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:24.433906+00:00
-- url     : https://prove2.me/submissions/37bb334c-cd0e-436b-9a74-71a1a2be07db

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Calculus.LogDeriv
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
import Mathlib.Analysis.Meromorphic.FactorizedRational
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
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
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
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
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
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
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
import Mathlib.Topology.MetricSpace.Isometry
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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_47.hex_a2.Thm_OAI_DefocusingNLS_physicalCoordinateStableOrbits_open
import Theorems.hex_42.hex_aa.Thm_OAI_DefocusingNLS_radialMatched_exists_coordinate_stable_orbits

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleRoucheInput
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Rouché's theorem on the spectral counting rectangle

The rectangle specialization of Rouché's theorem is formulated as a proposition.
See L. V. Ahlfors, *Complex Analysis*, third edition, McGraw-Hill, 1979,
Chapter 4, §5.2, p. 153, Corollary following Theorem 18.
The zero count uses analytic vanishing orders, including multiplicity.
-/

open Set

namespace DefocusingNLS

theorem isOpen_countingRectangle (V : ℝ) : IsOpen (countingRectangle V) := by
  convert isOpen_Ioo.reProdIm (isOpen_Ioo (a := -V) (b := V)) using 1
  all_goals try with_reducible_and_instances rfl
  ext z
  simp only [countingRectangle, Complex.mem_reProdIm, mem_ofPred_eq, mem_Ioo]
  tauto

theorem mem_countingRectangleBoundary_iff (V : ℝ) (z : ℂ) :
    z ∈ countingRectangleBoundary V ↔
      z ∈ closedCountingRectangle V ∧
        (z.re = -(1 / 32 : ℝ) ∨ z.re = 8 ∨ z.im = -V ∨ z.im = V) := by
  simp only [countingRectangleBoundary, closedCountingRectangle, countingRectangle,
    mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_contra h
    push Not at h
    exact hn ⟨lt_of_le_of_ne hz.1 h.1.symm, lt_of_le_of_ne hz.2.1 h.2.1,
      lt_of_le_of_ne hz.2.2.1 h.2.2.1.symm, lt_of_le_of_ne hz.2.2.2 h.2.2.2⟩
  · rintro ⟨hz, he⟩
    refine ⟨hz, ?_⟩
    rintro ⟨ha, hb, hc, hd⟩
    rcases he with he | he | he | he <;> linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleAnalyticFactorization
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite analytic divisors in the one counting rectangle -/

open Set Filter Function
namespace DefocusingNLS

theorem convex_closedCountingRectangle (V : ℝ) : Convex ℝ (closedCountingRectangle V) := by
  change Convex ℝ ({z : ℂ | -(1 / 32 : ℝ) ≤ z.re} ∩
    ({z : ℂ | z.re ≤ 8} ∩ ({z : ℂ | -V ≤ z.im} ∩ {z : ℂ | z.im ≤ V})))
  exact (convex_halfSpace_re_ge _).inter ((convex_halfSpace_re_le _).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)))

theorem isConnected_closedCountingRectangle (V : ℝ) (hV : 0 < V) :
    IsConnected (closedCountingRectangle V) := by
  apply (convex_closedCountingRectangle V).isConnected
  refine ⟨0, ?_⟩
  simp only [closedCountingRectangle, mem_ofPred_eq, Complex.zero_re, Complex.zero_im]
  constructor
  · norm_num
  exact ⟨by norm_num, by linarith, hV.le⟩

theorem eight_mem_countingRectangleBoundary (V : ℝ) (hV : 0 < V) :
    (8 : ℂ) ∈ countingRectangleBoundary V := by
  rw [mem_countingRectangleBoundary_iff]
  constructor
  · change -(1 / 32 : ℝ) ≤ 8 ∧ (8 : ℝ) ≤ 8 ∧ -V ≤ 0 ∧ (0 : ℝ) ≤ V
    exact ⟨by norm_num, le_rfl, by linarith, hV.le⟩
  · exact Or.inr (Or.inl rfl)

theorem rectangle_analyticOrder_ne_top (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0) :
    ∀ z ∈ closedCountingRectangle V, analyticOrderAt f z ≠ ⊤ := by
  have hz := eight_mem_countingRectangleBoundary V hV
  have ho : analyticOrderAt f (8 : ℂ) = 0 := (hf _ hz.1).analyticOrderAt_eq_zero.mpr (hn _ hz)
  have hall := (hf.exists_analyticOrderAt_ne_top_iff_forall
    (isConnected_closedCountingRectangle V hV)).mp
      ⟨⟨8, hz.1⟩, by rw [ho]; exact ENat.zero_ne_top⟩
  exact fun z hz => hall ⟨z, hz⟩

theorem rectangle_extract_zeros (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedCountingRectangle V) ∧
      (∀ z ∈ closedCountingRectangle V, g z ≠ 0) ∧
      f =ᶠ[codiscreteWithin (closedCountingRectangle V)]
        (∏ᶠ z, (· - z) ^ MeromorphicOn.divisor f (closedCountingRectangle V) z) • g := by
  have ho := rectangle_analyticOrder_ne_top V hV f hf hn
  have hm : ∀ z : closedCountingRectangle V, meromorphicOrderAt f z ≠ ⊤ := by
    intro z
    rw [(hf z z.2).meromorphicOrderAt_eq]
    simpa using ho z z.2
  obtain ⟨g, hg, hgn, he⟩ := hf.meromorphicOn.extract_zeros_poles hm
    ((MeromorphicOn.divisor f (closedCountingRectangle V)).finiteSupport
      (isCompact_closedCountingRectangle V))
  exact ⟨g, hg, fun z hz => hgn ⟨z, hz⟩, he⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleBoundaryIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.countingBoundaryIntegral_zero _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Cauchy's theorem on the exact spectral counting rectangle -/

open Set MeasureTheory
namespace DefocusingNLS

theorem countingBoundaryIntegral_eq_zero (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V)) :
    countingBoundaryIntegral V f = 0 := by
  let z : ℂ := -(1 / 32 : ℂ) - (V : ℂ) * Complex.I
  let w : ℂ := 8 + (V : ℂ) * Complex.I
  have hzre : z.re = -(1 / 32 : ℝ) := by simp [z]
  have hzim : z.im = -V := by simp [z]
  have hwre : w.re = 8 := by simp [w]
  have hwim : w.im = V := by simp [w]
  have hrect : (uIcc z.re w.re ×ℂ uIcc z.im w.im) = closedCountingRectangle V := by
    rw [hzre, hzim, hwre, hwim, uIcc_of_le (by norm_num : -(1 / 32 : ℝ) ≤ 8),
      uIcc_of_le (by linarith : -V ≤ V)]
    ext u
    simp only [Complex.mem_reProdIm, mem_Icc, closedCountingRectangle, mem_ofPred_eq]
    tauto
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (hrect.symm ▸ hf.differentiableOn)
  simpa [hzre, hzim, hwre, hwim, sub_eq_add_neg, smul_eq_mul,
    countingBoundaryIntegral] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleBoundaryPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.countingBoundaryIntegral_zero _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrating derivatives on the spectral rectangle -/

open Set MeasureTheory
namespace DefocusingNLS

theorem integral_segment_deriv (f : ℂ → ℂ) (u v : ℂ) (l r : ℝ)
    (hf : ∀ t ∈ uIcc l r, AnalyticAt ℂ f (u + (t : ℂ) * v)) :
    (∫ t : ℝ in l..r, v * deriv f (u + (t : ℂ) * v)) =
      f (u + (r : ℂ) * v) - f (u + (l : ℂ) * v) := by
  have hd (t : ℝ) (ht : t ∈ uIcc l r) :
      HasDerivAt (fun s : ℝ => f (u + (s : ℂ) * v))
        (v * deriv f (u + (t : ℂ) * v)) t := by
    simpa only [Function.comp_def, smul_eq_mul, id_eq, Complex.ofReal_one, one_mul] using!
      (hf t ht).differentiableAt.hasDerivAt.scomp t
        (((hasDerivAt_id t).ofReal_comp.mul_const v).const_add u)
  have hi : IntervalIntegrable (fun t : ℝ => v * deriv f (u + (t : ℂ) * v))
      volume l r := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro t ht
    have hp : ContinuousAt (fun s : ℝ => u + (s : ℂ) * v) t := by fun_prop
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (f := fun s : ℝ => u + (s : ℂ) * v)
        (g := deriv f) (hf t ht).deriv.continuousAt hp)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

theorem horizontal_mem_countingBoundary (V y x : ℝ) (hV : 0 < V)
    (hy : y = -V ∨ y = V) (hx : x ∈ uIcc (-(1/32 : ℝ)) 8) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ countingRectangleBoundary V := by
  rw [uIcc_of_le (by norm_num : -(1/32 : ℝ) ≤ 8)] at hx
  rw [mem_countingRectangleBoundary_iff]
  simp only [closedCountingRectangle, mem_ofPred_eq,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  rcases hy with rfl | rfl <;>
    exact ⟨⟨hx.1, hx.2, by linarith, by linarith⟩, by tauto⟩

theorem vertical_mem_countingBoundary (V x y : ℝ) (hV : 0 < V)
    (hx : x = -(1/32 : ℝ) ∨ x = 8) (hy : y ∈ uIcc (-V) V) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ countingRectangleBoundary V := by
  rw [uIcc_of_le (by linarith : -V ≤ V)] at hy
  rw [mem_countingRectangleBoundary_iff]
  simp only [closedCountingRectangle, mem_ofPred_eq,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  rcases hx with rfl | rfl <;>
    exact ⟨⟨by norm_num, by norm_num, hy.1, hy.2⟩, by tauto⟩

theorem countingBoundaryIntegral_deriv (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (countingRectangleBoundary V)) :
    countingBoundaryIntegral V (deriv f) = 0 := by
  have hb := integral_segment_deriv f (-(V : ℂ) * Complex.I) 1 (-(1/32 : ℝ)) 8
    (fun t ht => by simpa [mul_one, add_comm, neg_mul, sub_eq_add_neg] using
      (hf _ (horizontal_mem_countingBoundary V (-V) t hV (Or.inl rfl) ht)))
  have ht := integral_segment_deriv f ((V : ℂ) * Complex.I) 1 (-(1/32 : ℝ)) 8
    (fun t ht => by simpa [mul_one, add_comm] using
      (hf _ (horizontal_mem_countingBoundary V V t hV (Or.inr rfl) ht)))
  have hr := integral_segment_deriv f 8 Complex.I (-V) V
    (fun t ht => hf _ (vertical_mem_countingBoundary V 8 t hV (Or.inr rfl) ht))
  have hl := integral_segment_deriv f (-(1/32 : ℂ)) Complex.I (-V) V
    (fun t ht => by simpa using
      (hf _ (vertical_mem_countingBoundary V (-(1/32 : ℝ)) t hV (Or.inl rfl) ht)))
  simp only [mul_one, one_mul] at hb ht
  simp only [add_comm ((V : ℂ) * Complex.I)] at ht
  rw [intervalIntegral.integral_const_mul] at hr hl
  simp only [countingBoundaryIntegral]
  have hb' : (∫ x : ℝ in (-(1/32 : ℝ))..8, deriv f ((x : ℂ) - (V : ℂ) * Complex.I)) =
      f (8 - (V : ℂ) * Complex.I) - f (-(1/32 : ℂ) - (V : ℂ) * Complex.I) := by
    simpa [add_comm, neg_mul, sub_eq_add_neg] using hb
  rw [hb', ht, hr, hl]
  simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_div,
    Complex.ofReal_one, neg_mul, sub_eq_add_neg]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleBoundaryLinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linearity and locality of the rectangular contour integral -/

open Set MeasureTheory
namespace DefocusingNLS

theorem countingBoundary_edge_integrable (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : ContinuousOn f (countingRectangleBoundary V)) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) - (V : ℂ) * Complex.I)) volume (-(1/32)) 8 ∧
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (V : ℂ) * Complex.I)) volume (-(1/32)) 8 ∧
    IntervalIntegrable (fun y : ℝ => f (8 + (y : ℂ) * Complex.I)) volume (-V) V ∧
    IntervalIntegrable (fun y : ℝ => f (-(1/32 : ℂ) + (y : ℂ) * Complex.I)) volume (-V) V := by
  have hh (y : ℝ) (hy : y = -V ∨ y = V) :
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume (-(1/32)) 8 := by
    apply ContinuousOn.intervalIntegrable
    exact hf.comp (by fun_prop) (fun x hx => horizontal_mem_countingBoundary V y x hV hy hx)
  have hv (x : ℝ) (hx : x = -(1/32 : ℝ) ∨ x = 8) :
      IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume (-V) V := by
    apply ContinuousOn.intervalIntegrable
    exact hf.comp (by fun_prop) (fun y hy => vertical_mem_countingBoundary V x y hV hx hy)
  refine ⟨?_, hh V (Or.inr rfl), ?_, ?_⟩
  · simpa [sub_eq_add_neg] using hh (-V) (Or.inl rfl)
  · simpa using hv 8 (Or.inr rfl)
  · simpa using hv (-(1/32)) (Or.inl rfl)

theorem countingBoundaryIntegral_congr (V : ℝ) (hV : 0 < V) {f g : ℂ → ℂ}
    (he : EqOn f g (countingRectangleBoundary V)) :
    countingBoundaryIntegral V f = countingBoundaryIntegral V g := by
  have hh (y : ℝ) (hy : y = -V ∨ y = V) :
      (∫ x : ℝ in (-(1/32))..8, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ x : ℝ in (-(1/32))..8, g ((x : ℂ) + (y : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact he (horizontal_mem_countingBoundary V y x hV hy hx)
  have hv (x : ℝ) (hx : x = -(1/32 : ℝ) ∨ x = 8) :
      (∫ y : ℝ in (-V)..V, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (-V)..V, g ((x : ℂ) + (y : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact he (vertical_mem_countingBoundary V x y hV hx hy)
  have hb := hh (-V) (Or.inl rfl)
  have hr := hv 8 (Or.inr rfl)
  have hl := hv (-(1/32)) (Or.inl rfl)
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hb
  norm_num only [Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one] at hr hl
  unfold countingBoundaryIntegral
  rw [hb, hh V (Or.inr rfl), hr, hl]

theorem countingBoundaryIntegral_sub (V : ℝ) (hV : 0 < V) (f g : ℂ → ℂ)
    (hf : ContinuousOn f (countingRectangleBoundary V))
    (hg : ContinuousOn g (countingRectangleBoundary V)) :
    countingBoundaryIntegral V (fun z => f z - g z) =
      countingBoundaryIntegral V f - countingBoundaryIntegral V g := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := countingBoundary_edge_integrable V hV f hf
  obtain ⟨hg₁, hg₂, hg₃, hg₄⟩ := countingBoundary_edge_integrable V hV g hg
  simp only [countingBoundaryIntegral, intervalIntegral.integral_sub hf₁ hg₁,
    intervalIntegral.integral_sub hf₂ hg₂, intervalIntegral.integral_sub hf₃ hg₃,
    intervalIntegral.integral_sub hf₄ hg₄]
  ring

theorem countingBoundaryIntegral_add (V : ℝ) (hV : 0 < V) (f g : ℂ → ℂ)
    (hf : ContinuousOn f (countingRectangleBoundary V))
    (hg : ContinuousOn g (countingRectangleBoundary V)) :
    countingBoundaryIntegral V (fun z => f z + g z) =
      countingBoundaryIntegral V f + countingBoundaryIntegral V g := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := countingBoundary_edge_integrable V hV f hf
  obtain ⟨hg₁, hg₂, hg₃, hg₄⟩ := countingBoundary_edge_integrable V hV g hg
  simp only [countingBoundaryIntegral, intervalIntegral.integral_add hf₁ hg₁,
    intervalIntegral.integral_add hf₂ hg₂, intervalIntegral.integral_add hf₃ hg₃,
    intervalIntegral.integral_add hf₄ hg₄]
  ring

theorem countingBoundaryIntegral_const_mul (V : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    countingBoundaryIntegral V (fun z => c * f z) = c * countingBoundaryIntegral V f := by
  simp only [countingBoundaryIntegral, intervalIntegral.integral_const_mul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleRatioSlit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Ratios associated to two interior points avoid the logarithm's cut -/

open Set
namespace DefocusingNLS

theorem countingBoundary_ne_interior {V : ℝ} {z a : ℂ}
    (hz : z ∈ countingRectangleBoundary V) (ha : a ∈ countingRectangle V) : z ≠ a := by
  rintro rfl
  exact hz.2 ha

theorem countingBoundary_ratio_mem_slitPlane {V : ℝ} {z a b : ℂ}
    (hz : z ∈ countingRectangleBoundary V) (ha : a ∈ countingRectangle V)
    (hb : b ∈ countingRectangle V) : (z - a) / (z - b) ∈ Complex.slitPlane := by
  have hzb : z - b ≠ 0 := sub_ne_zero.mpr (countingBoundary_ne_interior hz hb)
  by_contra hc
  have hc' : ((z - a) / (z - b)).re ≤ 0 ∧ ((z - a) / (z - b)).im = 0 := by
    simpa only [Complex.slitPlane, mem_ofPred_eq, not_or, not_lt, not_not] using hc
  let q : ℝ := ((z - a) / (z - b)).re
  have hq : q ≤ 0 := hc'.1
  have he : (q : ℂ) * (z - b) = z - a := by
    have heq : (q : ℂ) = (z - a) / (z - b) := by
      apply Complex.ext <;> simp [q, hc'.2]
    rw [heq, div_mul_cancel₀ _ hzb]
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre him
  rcases (mem_countingRectangleBoundary_iff V z).mp hz with ⟨hz, hside⟩
  change -(1/32 : ℝ) < a.re ∧ a.re < 8 ∧ -V < a.im ∧ a.im < V at ha
  change -(1/32 : ℝ) < b.re ∧ b.re < 8 ∧ -V < b.im ∧ b.im < V at hb
  rcases hside with hs | hs | hs | hs
  · rw [hs] at hre
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr hb.1.le)]
  · rw [hs] at hre
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr hb.2.1.le)]
  · rw [hs] at him
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr hb.2.2.1.le)]
  · rw [hs] at him
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr hb.2.2.2.le)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleLogPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Boundary logarithms compare logarithmic-derivative integrals -/

open Set
namespace DefocusingNLS

theorem countingBoundaryIntegral_logDeriv_eq_of_ratio (V : ℝ) (hV : 0 < V)
    (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (countingRectangleBoundary V))
    (hg : AnalyticOnNhd ℂ g (countingRectangleBoundary V))
    (hnf : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0)
    (hng : ∀ z ∈ countingRectangleBoundary V, g z ≠ 0)
    (hs : ∀ z ∈ countingRectangleBoundary V, f z / g z ∈ Complex.slitPlane) :
    countingBoundaryIntegral V (logDeriv f) = countingBoundaryIntegral V (logDeriv g) := by
  have hr : AnalyticOnNhd ℂ (fun z => f z / g z) (countingRectangleBoundary V) :=
    fun z hz => (hf z hz).div (hg z hz) (hng z hz)
  have hl := hr.clog hs
  have he : EqOn (deriv (fun z => Complex.log (f z / g z)))
      (fun z => logDeriv f z - logDeriv g z) (countingRectangleBoundary V) := by
    intro z hz
    change deriv (Complex.log ∘ (fun z => f z / g z)) z = _
    rw [Complex.deriv_log_comp_eq_logDeriv (hr z hz).differentiableAt (hs z hz)]
    exact logDeriv_div z (hnf z hz) (hng z hz)
      (hf z hz).differentiableAt (hg z hz).differentiableAt
  have hlf : ContinuousOn (logDeriv f) (countingRectangleBoundary V) :=
    (hf.deriv.div hf hnf).continuousOn
  have hlg : ContinuousOn (logDeriv g) (countingRectangleBoundary V) :=
    (hg.deriv.div hg hng).continuousOn
  have hi := countingBoundaryIntegral_deriv V hV _ hl
  rw [countingBoundaryIntegral_congr V hV he,
    countingBoundaryIntegral_sub V hV _ _ hlf hlg] at hi
  exact sub_eq_zero.mp hi

theorem countingBoundaryIntegral_rouche (V : ℝ) (hV : 0 < V) (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hg : AnalyticOnNhd ℂ g (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, ‖g z - f z‖ < ‖f z‖) :
    countingBoundaryIntegral V (logDeriv f) = countingBoundaryIntegral V (logDeriv g) := by
  have hnf (z : ℂ) (hz : z ∈ countingRectangleBoundary V) : f z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hn z hz))
  have hng (z : ℂ) (hz : z ∈ countingRectangleBoundary V) : g z ≠ 0 := by
    intro he
    have hi := hn z hz
    simp [he] at hi
  symm
  apply countingBoundaryIntegral_logDeriv_eq_of_ratio V hV g f
    (fun z hz => hg z hz.1) (fun z hz => hf z hz.1) hng hnf
  intro z hz
  have he : g z / f z = 1 + (g z - f z) / f z := by field_simp [hnf z hz] <;> ring
  rw [he]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (hnf z hz))).mpr (hn z hz)

theorem countingBoundaryIntegral_inv_sub_eq (V : ℝ) (hV : 0 < V) (a b : ℂ)
    (ha : a ∈ countingRectangle V) (hb : b ∈ countingRectangle V) :
    countingBoundaryIntegral V (fun z => (z - a)⁻¹) =
      countingBoundaryIntegral V (fun z => (z - b)⁻¹) := by
  have hi := countingBoundaryIntegral_logDeriv_eq_of_ratio V hV
    (fun z => z - a) (fun z => z - b) (analyticOnNhd_id.sub analyticOnNhd_const)
    (analyticOnNhd_id.sub analyticOnNhd_const)
    (fun z hz => sub_ne_zero.mpr (countingBoundary_ne_interior hz ha))
    (fun z hz => sub_ne_zero.mpr (countingBoundary_ne_interior hz hb))
    (fun z hz => countingBoundary_ratio_mem_slitPlane hz ha hb)
  have he (c : ℂ) : logDeriv (fun z : ℂ => z - c) = fun z => (z - c)⁻¹ := by
    funext z
    simp [logDeriv_apply]
  simpa only [he a, he b] using hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleKernelNonzero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Nonvanishing of the Cauchy-kernel integral in the counting rectangle -/

open Set MeasureTheory
namespace DefocusingNLS

theorem zero_mem_countingRectangle (V : ℝ) (hV : 0 < V) :
    (0 : ℂ) ∈ countingRectangle V := by
  change -(1/32 : ℝ) < 0 ∧ (0 : ℝ) < 8 ∧ -V < 0 ∧ (0 : ℝ) < V
  exact ⟨by norm_num, by norm_num, by linarith, hV⟩

theorem countingBoundaryIntegral_inv_im_pos (V : ℝ) (hV : 0 < V) :
    0 < (countingBoundaryIntegral V (fun z => z⁻¹)).im := by
  have hn (z : ℂ) (hz : z ∈ countingRectangleBoundary V) : z ≠ 0 :=
    countingBoundary_ne_interior hz (zero_mem_countingRectangle V hV)
  have hc : ContinuousOn (fun z : ℂ => z⁻¹) (countingRectangleBoundary V) :=
    continuousOn_id.inv₀ hn
  obtain ⟨hb, ht, hr, hl⟩ := countingBoundary_edge_integrable V hV _ hc
  have hbpos (x : ℝ) : 0 < (((x : ℂ) - (V : ℂ) * Complex.I)⁻¹).im := by
    rw [Complex.inv_im]
    have he : ((x : ℂ) - (V : ℂ) * Complex.I).im = -V := by simp
    rw [he, neg_neg]
    apply div_pos hV
    apply Complex.normSq_pos.mpr
    intro heq
    have := congrArg Complex.im heq
    simp only [he, Complex.zero_im] at this
    linarith
  have hbc : ContinuousOn (fun x : ℝ => (((x : ℂ) - (V : ℂ) * Complex.I)⁻¹).im)
      (uIcc (-(1/32 : ℝ)) 8) := by
    apply Complex.continuous_im.comp_continuousOn
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx heq
    have he := congrArg Complex.im heq
    simp at he
    linarith
  have hbi : 0 < (∫ x : ℝ in (-(1/32 : ℝ))..8,
      (((x : ℂ) - (V : ℂ) * Complex.I)⁻¹).im) :=
    intervalIntegral.intervalIntegral_pos_of_pos hbc.intervalIntegrable hbpos (by norm_num)
  have hti : (∫ x : ℝ in (-(1/32 : ℝ))..8,
      (((x : ℂ) + (V : ℂ) * Complex.I)⁻¹).im) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    simp only [Complex.inv_im]
    have he : ((x : ℂ) + (V : ℂ) * Complex.I).im = V := by simp
    rw [he, neg_div, neg_neg]
    exact div_nonneg hV.le (Complex.normSq_nonneg _)
  have hri : 0 ≤ (∫ y : ℝ in (-V)..V, ((8 + (y : ℂ) * Complex.I)⁻¹).re) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro y hy
    simp only [Complex.inv_re]
    have he : (8 + (y : ℂ) * Complex.I).re = 8 := by simp
    rw [he]
    exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hli : (∫ y : ℝ in (-V)..V, ((-(1/32 : ℂ) + (y : ℂ) * Complex.I)⁻¹).re) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg (by linarith)
    intro y hy
    simp only [Complex.inv_re]
    have he : (-(1/32 : ℂ) + (y : ℂ) * Complex.I).re = -(1/32 : ℝ) := by norm_num
    rw [he, neg_div, neg_neg]
    exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hbEq : (∫ x : ℝ in (-(1/32))..8, ((x : ℂ) - (V : ℂ) * Complex.I)⁻¹).im =
      ∫ x : ℝ in (-(1/32))..8, (((x : ℂ) - (V : ℂ) * Complex.I)⁻¹).im := by
    simpa using! (intervalIntegral.intervalIntegral_im hb).symm
  have htEq : (∫ x : ℝ in (-(1/32))..8, ((x : ℂ) + (V : ℂ) * Complex.I)⁻¹).im =
      ∫ x : ℝ in (-(1/32))..8, (((x : ℂ) + (V : ℂ) * Complex.I)⁻¹).im := by
    simpa using! (intervalIntegral.intervalIntegral_im ht).symm
  have hrEq : (∫ y : ℝ in (-V)..V, (8 + (y : ℂ) * Complex.I)⁻¹).re =
      ∫ y : ℝ in (-V)..V, ((8 + (y : ℂ) * Complex.I)⁻¹).re := by
    simpa using! (intervalIntegral.intervalIntegral_re hr).symm
  have hlEq : (∫ y : ℝ in (-V)..V, (-(1/32 : ℂ) + (y : ℂ) * Complex.I)⁻¹).re =
      ∫ y : ℝ in (-V)..V, ((-(1/32 : ℂ) + (y : ℂ) * Complex.I)⁻¹).re := by
    simpa using! (intervalIntegral.intervalIntegral_re hl).symm
  rw [← hbEq] at hbi
  rw [← htEq] at hti
  rw [← hrEq] at hri
  rw [← hlEq] at hli
  simp only [countingBoundaryIntegral, Complex.sub_im, Complex.add_im, Complex.I_mul_im]
  linarith

theorem countingBoundaryIntegral_inv_ne_zero (V : ℝ) (hV : 0 < V) :
    countingBoundaryIntegral V (fun z => z⁻¹) ≠ 0 := by
  intro he
  have hp := countingBoundaryIntegral_inv_im_pos V hV
  simp [he] at hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleDivisorGeometry
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite divisor has support strictly inside the counting rectangle -/

open Set Filter Function MeromorphicOn
open scoped Topology
namespace DefocusingNLS

theorem countingRectangle_subset_closed (V : ℝ) :
    countingRectangle V ⊆ closedCountingRectangle V := by
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

theorem closure_countingRectangle (V : ℝ) (hV : 0 < V) :
    closure (countingRectangle V) = closedCountingRectangle V := by
  have ho : countingRectangle V = Ioo (-(1/32 : ℝ)) 8 ×ℂ Ioo (-V) V := by
    ext z
    simp only [countingRectangle, mem_ofPred_eq, Complex.mem_reProdIm, mem_Ioo]
    tauto
  rw [ho, Complex.closure_reProdIm, closure_Ioo (by norm_num : -(1/32 : ℝ) ≠ 8),
    closure_Ioo (by linarith : -V ≠ V)]
  ext z
  simp only [closedCountingRectangle, mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc]
  tauto

theorem counting_divisor_eq_orderNat (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0)
    (z : ℂ) (hz : z ∈ closedCountingRectangle V) :
    MeromorphicOn.divisor f (closedCountingRectangle V) z = (analyticOrderNatAt f z : ℤ) := by
  rw [hf.divisor_apply hz,
    ← Nat.cast_analyticOrderNatAt (rectangle_analyticOrder_ne_top V hV f hf hn z hz)]
  simp

theorem counting_divisor_support_interior (V : ℝ) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0) :
    (MeromorphicOn.divisor f (closedCountingRectangle V)).support ⊆ countingRectangle V := by
  intro z hz
  have hc := (MeromorphicOn.divisor f (closedCountingRectangle V)).supportWithinDomain hz
  by_contra hi
  have ho := (hf z hc).analyticOrderAt_eq_zero.mpr (hn z ⟨hc, hi⟩)
  have he : MeromorphicOn.divisor f (closedCountingRectangle V) z = 0 := by
    rw [hf.divisor_apply hc, ho]
    simp
  exact hz he

theorem analytic_eqOn_of_rectangle_codiscrete (V : ℝ) (hV : 0 < V) (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hg : AnalyticOnNhd ℂ g (closedCountingRectangle V))
    (he : f =ᶠ[codiscreteWithin (closedCountingRectangle V)] g) :
    EqOn f g (closedCountingRectangle V) := by
  have h₀ := zero_mem_countingRectangle V hV
  have hc₀ := countingRectangle_subset_closed V h₀
  have he₀ : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ closedCountingRectangle V → f y = g y := by
    filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 he 0 hc₀] with y hy hys
    rcases hy with h | h
    exacts [h, (h hys).elim]
  have hm₀ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ countingRectangle V :=
    (isOpen_countingRectangle V).mem_nhds h₀
  have hm : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ closedCountingRectangle V :=
    (hm₀.filter_mono nhdsWithin_le_nhds).mono
      (fun _ hz => countingRectangle_subset_closed V hz)
  have heq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    filter_upwards [he₀, hm] with z he hz using he hz
  exact hf.eqOn_of_preconnected_of_frequently_eq hg
    (isConnected_closedCountingRectangle V hV).isPreconnected hc₀ heq.frequently

theorem rectangle_eqOn_deriv (V : ℝ) (hV : 0 < V) (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hg : AnalyticOnNhd ℂ g (closedCountingRectangle V))
    (he : EqOn f g (closedCountingRectangle V)) :
    EqOn (deriv f) (deriv g) (closedCountingRectangle V) := by
  have ho := (he.mono (countingRectangle_subset_closed V)).deriv (isOpen_countingRectangle V)
  apply ho.of_subset_closure hf.deriv.continuousOn hg.deriv.continuousOn
    (countingRectangle_subset_closed V)
  rw [closure_countingRectangle V hV]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleZeroDegree
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The analytic zero count is a finite natural degree -/

open Set Function MeromorphicOn
namespace DefocusingNLS

theorem countingDivisorPoints_subset (V : ℝ) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0) :
    ∀ z ∈ countingDivisorPoints V f, z ∈ countingRectangle V := by
  intro z hz
  exact counting_divisor_support_interior V f hf hn ((mem_countingDivisorPoints V f z).mp hz)

theorem rectangleZeroCount_eq_degree (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0) :
    rectangleZeroCount V f = (countingZeroDegree V f : ℕ∞) := by
  classical
  have ho := rectangle_analyticOrder_ne_top V hV f hf hn
  unfold rectangleZeroCount
  rw [tsum_subtype]
  rw [tsum_eq_sum (s := countingDivisorPoints V f)]
  · unfold countingZeroDegree
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have hm := countingDivisorPoints_subset V f hf hn z hz
    rw [indicator_of_mem hm]
    have hd := counting_divisor_eq_orderNat V hV f hf hn z (countingRectangle_subset_closed V hm)
    rw [hd, Int.toNat_natCast, Nat.cast_analyticOrderNatAt (ho z (countingRectangle_subset_closed V hm))]
  · intro z hz
    by_cases hm : z ∈ countingRectangle V
    · rw [indicator_of_mem hm]
      have hd : divisor f (closedCountingRectangle V) z = 0 := by
        simpa only [mem_countingDivisorPoints, not_not] using hz
      have he := counting_divisor_eq_orderNat V hV f hf hn z (countingRectangle_subset_closed V hm)
      have hn0 : analyticOrderNatAt f z = 0 := by exact_mod_cast (he.symm.trans hd)
      rw [← Nat.cast_analyticOrderNatAt (ho z (countingRectangle_subset_closed V hm)), hn0]
      rfl
    · simp [hm]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleFiniteFactor
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial factorization and its boundary logarithmic derivative -/

open Set Function MeromorphicOn
namespace DefocusingNLS

theorem countingDivisorFactor_analytic (V : ℝ) (f : ℂ → ℂ) :
    AnalyticOnNhd ℂ (countingDivisorFactor V f) univ := by
  intro z _
  unfold countingDivisorFactor
  fun_prop

theorem countingDivisorFactor_eq_finprod (V : ℝ) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V)) :
    countingDivisorFactor V f = ∏ᶠ a, (· - a) ^ divisor f (closedCountingRectangle V) a := by
  classical
  have hs : (fun a : ℂ => (· - a) ^ divisor f (closedCountingRectangle V) a).mulSupport ⊆
      (countingDivisorPoints V f : Set ℂ) := by
    rw [FactorizedRational.mulSupport]
    intro a ha
    exact (mem_countingDivisorPoints V f a).mpr ha
  rw [finprod_eq_prod_of_mulSupport_subset _ hs]
  funext z
  simp only [countingDivisorFactor, Finset.prod_apply, Pi.pow_apply]
  apply Finset.prod_congr rfl
  intro a ha
  symm
  simpa only [zpow_natCast] using congrArg (fun n : ℤ => (z - a) ^ n)
    (Int.toNat_of_nonneg (hf.divisor_nonneg a)).symm

theorem rectangle_finite_factorization (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedCountingRectangle V) ∧
      (∀ z ∈ closedCountingRectangle V, g z ≠ 0) ∧
      EqOn f (fun z => countingDivisorFactor V f z * g z) (closedCountingRectangle V) := by
  obtain ⟨g, hg, hgn, he⟩ := rectangle_extract_zeros V hV f hf hn
  have hp := countingDivisorFactor_analytic V f
  refine ⟨g, hg, hgn, analytic_eqOn_of_rectangle_codiscrete V hV f _ hf
    ((hp.mono (subset_univ _)).mul hg) ?_⟩
  simpa only [← countingDivisorFactor_eq_finprod V f hf, Pi.smul_apply, smul_eq_mul] using! he

theorem countingDivisorFactor_ne_zero (V : ℝ) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0)
    (z : ℂ) (hz : z ∈ countingRectangleBoundary V) : countingDivisorFactor V f z ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  exact pow_ne_zero _ (sub_ne_zero.mpr (countingBoundary_ne_interior hz
    (countingDivisorPoints_subset V f hf hn a ha)))

theorem countingDivisorFactor_logDeriv (V : ℝ) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0)
    (z : ℂ) (hz : z ∈ countingRectangleBoundary V) :
    logDeriv (countingDivisorFactor V f) z =
      ∑ a ∈ countingDivisorPoints V f,
        ((divisor f (closedCountingRectangle V) a).toNat : ℂ) * (z - a)⁻¹ := by
  classical
  unfold countingDivisorFactor
  rw [logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv_apply]
  · intro a ha
    exact pow_ne_zero _ (sub_ne_zero.mpr (countingBoundary_ne_interior hz
      (countingDivisorPoints_subset V f hf hn a ha)))
  · intro a ha
    fun_prop

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleContourDegree
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The rectangular contour integral counts the finite analytic divisor -/

open Set Function MeromorphicOn
namespace DefocusingNLS

theorem countingBoundaryIntegral_sum {ι : Type*} (V : ℝ) (hV : 0 < V)
    (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, ContinuousOn (F i) (countingRectangleBoundary V)) :
    countingBoundaryIntegral V (fun z => ∑ i ∈ s, F i z) =
      ∑ i ∈ s, countingBoundaryIntegral V (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hF
      simp only [Finset.sum_insert ha]
      rw [countingBoundaryIntegral_add V hV _ _ hF.1 (continuousOn_finsetSum s hF.2), ih hF.2]

theorem countingBoundaryIntegral_eq_degree (V : ℝ) (hV : 0 < V) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedCountingRectangle V))
    (hn : ∀ z ∈ countingRectangleBoundary V, f z ≠ 0) :
    countingBoundaryIntegral V (logDeriv f) =
      (countingZeroDegree V f : ℂ) * countingBoundaryIntegral V (fun z => z⁻¹) := by
  classical
  obtain ⟨g, hg, hgn, he⟩ := rectangle_finite_factorization V hV f hf hn
  have hp : AnalyticOnNhd ℂ (countingDivisorFactor V f) (closedCountingRectangle V) :=
    (countingDivisorFactor_analytic V f).mono (subset_univ _)
  have hm := hp.mul hg
  have hd := rectangle_eqOn_deriv V hV f _ hf hm he
  have hlog : EqOn (logDeriv f)
      (fun z => logDeriv (countingDivisorFactor V f) z + logDeriv g z)
      (countingRectangleBoundary V) := by
    intro z hz
    calc
      logDeriv f z = logDeriv (fun w => countingDivisorFactor V f w * g w) z := by
        simp only [logDeriv_apply, hd hz.1, he hz.1]
      _ = _ := logDeriv_mul z (countingDivisorFactor_ne_zero V f hf hn z hz)
        (hgn z hz.1) (hp z hz.1).differentiableAt (hg z hz.1).differentiableAt
  have hpc : ContinuousOn (logDeriv (countingDivisorFactor V f)) (countingRectangleBoundary V) :=
    ((hp.mono fun _ hz => hz.1).deriv.div (hp.mono fun _ hz => hz.1)
      (countingDivisorFactor_ne_zero V f hf hn)).continuousOn
  have hgc : ContinuousOn (logDeriv g) (countingRectangleBoundary V) :=
    ((hg.deriv.div hg hgn).mono fun _ hz => hz.1).continuousOn
  have hgzero : countingBoundaryIntegral V (logDeriv g) = 0 := by
    change countingBoundaryIntegral V (fun z => deriv g z / g z) = 0
    exact countingBoundaryIntegral_eq_zero V hV _ (hg.deriv.div hg hgn)
  rw [countingBoundaryIntegral_congr V hV hlog,
    countingBoundaryIntegral_add V hV _ _ hpc hgc,
    hgzero, add_zero]
  rw [countingBoundaryIntegral_congr V hV (fun z hz => countingDivisorFactor_logDeriv V f hf hn z hz)]
  have hcont (a : ℂ) (ha : a ∈ countingDivisorPoints V f) :
      ContinuousOn (fun z : ℂ => ((divisor f (closedCountingRectangle V) a).toNat : ℂ) * (z - a)⁻¹)
        (countingRectangleBoundary V) := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (by fun_prop)
    intro z hz
    exact sub_ne_zero.mpr (countingBoundary_ne_interior hz (countingDivisorPoints_subset V f hf hn a ha))
  rw [countingBoundaryIntegral_sum V hV _ _ hcont]
  calc
    _ = ∑ a ∈ countingDivisorPoints V f, ((divisor f (closedCountingRectangle V) a).toNat : ℂ) *
        countingBoundaryIntegral V (fun z => z⁻¹) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [countingBoundaryIntegral_const_mul]
      congr 1
      simpa only [sub_zero] using countingBoundaryIntegral_inv_sub_eq V hV a 0
        (countingDivisorPoints_subset V f hf hn a ha) (zero_mem_countingRectangle V hV)
    _ = _ := by rw [← Finset.sum_mul, countingZeroDegree, Nat.cast_sum]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleRouche
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Rouché's theorem for the spectral counting rectangle

The specialization of Ahlfors, *Complex Analysis*, third edition,
Chapter 4, §5.2, p. 153, Corollary following Theorem 18 follows from the finite
analytic divisor, Cauchy's theorem, and the boundary logarithm of the quotient.
-/

namespace DefocusingNLS

theorem rectangle_rouche : RectangleRouche := by
  intro V hV f g hf hg hn
  have hnf (z : ℂ) (hz : z ∈ countingRectangleBoundary V) : f z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hn z hz))
  have hng (z : ℂ) (hz : z ∈ countingRectangleBoundary V) : g z ≠ 0 := by
    intro he
    have hi := hn z hz
    simp [he] at hi
  have he := countingBoundaryIntegral_rouche V hV f g hf hg hn
  rw [countingBoundaryIntegral_eq_degree V hV f hf hnf,
    countingBoundaryIntegral_eq_degree V hV g hg hng] at he
  have hd : countingZeroDegree V f = countingZeroDegree V g := by
    exact_mod_cast mul_right_cancel₀ (countingBoundaryIntegral_inv_ne_zero V hV) he
  rw [rectangleZeroCount_eq_degree V hV f hf hnf,
    rectangleZeroCount_eq_degree V hV g hg hng, hd]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_BlowupRate
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# A nonzero self-similar amplitude prevents continuous continuation

A positive self-similar amplitude excludes continuous continuation through
the singular time.
-/

open Filter Topology

namespace DefocusingNLS

/-- A positive power times a function with a finite left limit tends to zero. -/
theorem vanishing_rescaled_norm_of_left_limit {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (T a : ℝ) (ha : 0 < a) (v : E)
    (hu : Tendsto u (𝓝[<] T) (𝓝 v)) :
    Tendsto (fun t => (T - t) ^ a * ‖u t‖) (𝓝[<] T) (𝓝 0) := by
  have hbase : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => T) (𝓝[<] T) (𝓝 T) := tendsto_const_nhds
    simpa using (hconst.sub (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T)))
  have hpow : Tendsto (fun t : ℝ => (T - t) ^ a) (𝓝[<] T) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow ha.ne'] using
      (Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp hbase
  simpa using hpow.mul hu.norm

/-- In particular, the positive rescaled limit in the paper excludes a finite left limit. -/
theorem no_left_limit_of_positive_rescaled_norm {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (T a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hblowup : Tendsto (fun t => (T - t) ^ a * ‖u t‖) (𝓝[<] T) (𝓝 c)) :
    ¬ ∃ v, Tendsto u (𝓝[<] T) (𝓝 v) := by
  rintro ⟨v, hv⟩
  have hzero := vanishing_rescaled_norm_of_left_limit u T a ha v hv
  have heq : c = 0 := tendsto_nhds_unique hblowup hzero
  exact hc.ne' heq

/-- Continuous observations of a continuously extendible trajectory have a finite left limit.
Hence a positive self-similar pointwise amplitude rules out such an extension. -/
theorem no_continuous_extension_of_positive_rescaled_norm
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    (u : ℝ → E) (observe : E → F) (T a c : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hobs : Continuous observe)
    (hblowup : Tendsto (fun t => (T - t) ^ a * ‖observe (u t)‖)
      (𝓝[<] T) (𝓝 c)) :
    ¬ ContinuousWithinAt u (Set.Iio T) T := by
  intro hu
  apply no_left_limit_of_positive_rescaled_norm (fun t => observe (u t)) T a c ha hc
    hblowup
  exact ⟨observe (u T), hobs.continuousAt.tendsto.comp hu⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_SimilarityLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# From a convergent similarity orbit to pointwise blowup

Convergence of the similarity-time error, followed by the physical time change
and phase cancellation, gives the rescaled pointwise blowup limit.
-/

open Filter Topology

namespace DefocusingNLS

theorem similarityTime_tendsto (T : ℝ) (hT : 0 < T) :
    Tendsto (similarityTime T) (𝓝[<] T) atTop := by
  change Tendsto (fun t : ℝ => Real.log (T / (T - t))) (𝓝[<] T) atTop
  have hb : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Tendsto (fun _ : ℝ => T) (𝓝[<] T) (𝓝 T) := tendsto_const_nhds
      simpa using hc.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (Set.mem_Iio.mp ht)
  have hi := hb.inv_tendsto_nhdsGT_zero
  have hr := Tendsto.const_mul_atTop hT hi
  simpa only [div_eq_mul_inv, Function.comp_def, Pi.inv_apply] using
    Real.tendsto_log_atTop.comp hr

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerGenerator
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Two-derivative loss for the free Schrödinger evolution

In the common weighted-ℓ² model, the inclusion from `H^k` to `H^(k-2)`
multiplies by `(1+|n|²)⁻¹`. The time derivative is the bounded multiplier
`-i |n|²/(1+|n|²)`. Finite Fourier sums give the derivative of the full
flow by uniform convergence of their derivatives.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

/-- Applying the free group to one coordinate keeps that coordinate. -/
theorem schrodingerFlow_single (t : ℝ) (n : frequencyLattice) (c : ℂ) :
    schrodingerFlow t (lp.single 2 n c) =
      lp.single 2 n (schrodingerMultiplier t n * c) := by
  ext j
  by_cases h : j = n
  · subst j
    simp
  · simp [lp.single_apply, h]

/-- Uniform-in-time convergence of the finite Fourier approximations. -/
theorem tendstoUniformly_schrodingerFlow_partials (f : FourierL2) :
    TendstoUniformly
      (fun S : Finset frequencyLattice => fun t : ℝ =>
        ∑ n ∈ S, lp.single 2 n (schrodingerMultiplier t n * f n))
      (fun t => schrodingerFlow t f) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hs := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f
  rw [HasSum, Metric.tendsto_nhds] at hs
  filter_upwards [hs ε hε] with S hS t
  have heq : (∑ n ∈ S, lp.single 2 n (schrodingerMultiplier t n * f n)) =
      schrodingerFlow t (∑ n ∈ S, lp.single 2 n (f n)) := by
    simp only [map_sum, schrodingerFlow_single]
  rw [heq, (schrodingerFlow t).isometry.dist_eq]
  simpa only [dist_comm] using hS

/-- The scalar phase has the exact Schrödinger derivative. -/
theorem hasDerivAt_schrodingerMultiplier_mul (n : frequencyLattice) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => schrodingerMultiplier s n * c)
      (schrodingerMultiplier t n * (-Complex.I * ((‖n‖ ^ 2 : ℝ) : ℂ) * c)) t := by
  have h := (((((hasDerivAt_id (t : ℂ)).mul_const ((‖n‖ ^ 2 : ℝ) : ℂ)).const_mul
    (-Complex.I)).cexp).mul_const c).comp_ofReal
  simpa [schrodingerMultiplier, mul_assoc] using h

/-- Coordinatewise Schrödinger differentiation yields differentiation in ℓ²
when the derivative coordinates also form an ℓ² vector. -/
theorem hasDerivAt_schrodingerFlow_of_generator (f v : FourierL2)
    (hv : ∀ n, v n = -Complex.I * ((‖n‖ ^ 2 : ℝ) : ℂ) * f n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => schrodingerFlow s f) (schrodingerFlow t v) t := by
  apply hasDerivAt_of_tendstoUniformly (tendstoUniformly_schrodingerFlow_partials v)
    (Filter.Eventually.of_forall ?_) (fun s =>
      (tendstoUniformly_schrodingerFlow_partials f).tendsto_at s) t
  intro S s
  apply HasDerivAt.fun_sum
  intro n _
  let L := (lp.singleContinuousLinearMap ℂ (fun _ : frequencyLattice => ℂ) 2 n).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_schrodingerMultiplier_mul n (f n) s)
  simpa only [hv n, L, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    lp.singleContinuousLinearMap_apply] using h

/-- The free evolution is differentiable as an `H^(k-2)`-valued function. -/
theorem hasDerivAt_lowerSobolev_schrodingerFlow (f : FourierL2) (t : ℝ) :
    HasDerivAt (fun s => schrodingerFlow s (lowerSobolevInclusion f))
      (schrodingerFlow t (lowerSobolevGenerator f)) t := by
  apply hasDerivAt_schrodingerFlow_of_generator
  intro n
  simp only [lowerSobolevGenerator_apply, lowerSobolevInclusion_apply, Complex.ofReal_div,
    Complex.ofReal_inv]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Weighted convolution for Sobolev multiplication

The frequency weight inequality and Young's inequality give an explicit ℓ²
majorant for the Fourier coefficients of a product.
-/

open scoped ENNReal

namespace DefocusingNLS

theorem sobolevProduct_coefficient (k : ℝ) (hk : 6 < k) (f g : FourierL2)
    (n : frequencyLattice) :
    sobolevFourierCoefficient k (sobolevProduct k hk f g) n =
      sobolevProductCoefficient k f g n := by
  apply mul_left_cancel₀ (show (sobolevProductWeight k n : ℂ) ≠ 0 from
    Complex.ofReal_ne_zero.mpr (sobolevProductWeight_pos k n).ne')
  simpa only [sobolevProduct_apply] using
    weight_mul_sobolevFourierCoefficient k (sobolevProduct k hk f g) n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerTorus
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The free equation on the actual twelve-torus

The Fourier Sobolev model embeds continuously into continuous functions for
`k>6`. For `k>8`, free evolution is differentiable in the continuous-function
norm, and its derivative is `i` times the continuous Fourier Laplacian.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

theorem lowerSobolevInclusion_schrodingerFlow (t : ℝ) (f : FourierL2) :
    lowerSobolevInclusion (schrodingerFlow t f) =
      schrodingerFlow t (lowerSobolevInclusion f) := by
  ext n
  simp only [lowerSobolevInclusion_apply, schrodingerFlow_apply]
  ring

theorem lowerSobolevGenerator_schrodingerFlow (t : ℝ) (f : FourierL2) :
    lowerSobolevGenerator (schrodingerFlow t f) =
      schrodingerFlow t (lowerSobolevGenerator f) := by
  ext n
  simp only [lowerSobolevGenerator_apply, schrodingerFlow_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coordinate derivatives of the torus Fourier series

For `k>8`, the continuous Fourier Laplacian agrees with the sum of the
ordinary second derivatives along the twelve coordinate circles.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

theorem torusCharacter_add (n : frequencyLattice) (x y : SchrodingerTorus) :
    torusCharacter n (x + y) = torusCharacter n x * torusCharacter n y := by
  simp only [torusCharacter, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevMultiplication
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sobolev multiplication agrees with pointwise multiplication on the torus -/

namespace DefocusingNLS

theorem frequencyCoordinates_add (m n : frequencyLattice) (j : Fin 12) :
    frequencyCoordinates (m + n) j = frequencyCoordinates m j + frequencyCoordinates n j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_add, frequencyCoordinates_coe]
  rfl

theorem torusCharacter_frequency_add (m n : frequencyLattice) (x : SchrodingerTorus) :
    torusCharacter (m + n) x = torusCharacter m x * torusCharacter n x := by
  change (∏ j, fourier (frequencyCoordinates (m + n) j) (x j)) = _
  simp only [frequencyCoordinates_add, fourier_add]
  exact Finset.prod_mul_distrib

lemma sobolevTorusFunction_eq_tsum (k : ℝ) (hk : 6 < k) (f : FourierL2)
    (x : SchrodingerTorus) :
    sobolevTorusFunction k f x =
      ∑' n, sobolevFourierCoefficient k f n * torusCharacter n x := by
  rw [sobolevTorusFunction_apply k hk]
  exact (hasSum_sobolevPointEvaluation k hk x f).tsum_eq.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation in the Fourier Sobolev model -/

open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

theorem sobolevFourierCoefficient_conjugate (k : ℝ) (f : FourierL2)
    (n : frequencyLattice) :
    sobolevFourierCoefficient k (fourierConjugate f) n =
      conj (sobolevFourierCoefficient k f (-n)) := by
  simp [sobolevFourierCoefficient, Algebra.smul_def]

theorem frequencyCoordinates_neg (n : frequencyLattice) (j : Fin 12) :
    frequencyCoordinates (-n) j = -frequencyCoordinates n j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_neg, frequencyCoordinates_coe]
  rfl

theorem torusCharacter_neg (n : frequencyLattice) (x : SchrodingerTorus) :
    torusCharacter (-n) x = conj (torusCharacter n x) := by
  change (∏ j, fourier (frequencyCoordinates (-n) j) (x j)) =
    conj (∏ j, fourier (frequencyCoordinates n j) (x j))
  simp only [frequencyCoordinates_neg, fourier_neg, map_prod]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The odd-power nonlinearity on the Fourier Sobolev space

The convolution product and frequency-reversing conjugation realize the actual
pointwise polynomial `|u|^(2m) u`. The induced map is smooth and locally Lipschitz
on `H^k` whenever `k > 6`.
-/

open scoped ComplexConjugate

namespace DefocusingNLS

/-- The Banach-space nonlinearity is smooth as a real map. -/
theorem contDiff_sobolevOddPower (k : ℝ) (hk : 6 < k) (m : ℕ) :
    ContDiff ℝ ⊤ (sobolevOddPower k hk m) := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih =>
    have hconj : ContDiff ℝ ⊤ (fourierConjugate : FourierL2 → FourierL2) :=
      sobolevConjugation.contDiff
    exact ((sobolevRealBilinearProduct k hk).contDiff.comp
      (((sobolevRealBilinearProduct k hk).contDiff.comp ih).clm_apply hconj)).clm_apply
      contDiff_id

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevPolynomialBounds
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform polynomial bounds on Sobolev balls -/

namespace DefocusingNLS

/-- The bilinear difference estimate in the Sobolev algebra. -/
theorem norm_sobolevProduct_sub_le (k : ℝ) (hk : 6 < k)
    (u v u' v' : FourierL2) :
    ‖sobolevProduct k hk u v - sobolevProduct k hk u' v'‖ ≤
      ‖sobolevBilinearProduct k hk‖ *
        (‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖) := by
  let B := sobolevBilinearProduct k hk
  have heq : B u v - B u' v' = B (u - u') v + B u' (v - v') := by
    simp only [map_sub, sub_apply]
    abel
  change ‖B u v - B u' v'‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖B (u - u') v‖ + ‖B u' (v - v')‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖u - u'‖ * ‖v‖ + ‖B‖ * ‖u'‖ * ‖v - v'‖ :=
      add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ = _ := by ring

/-- Polynomial bounds are uniform on every norm ball, including in infinite dimension. -/
theorem exists_sobolevOddPower_ball_bounds (k : ℝ) (hk : 6 < k) (m : ℕ)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
      (∀ f : FourierL2, ‖f‖ ≤ R → ‖sobolevOddPower k hk m f‖ ≤ A) ∧
      (∀ f g : FourierL2, ‖f‖ ≤ R → ‖g‖ ≤ R →
        ‖sobolevOddPower k hk m f - sobolevOddPower k hk m g‖ ≤ K * ‖f - g‖) := by
  let C := ‖sobolevBilinearProduct k hk‖
  have hC : 0 ≤ C := norm_nonneg (sobolevBilinearProduct k hk)
  have hprod (u v : FourierL2) : ‖sobolevProduct k hk u v‖ ≤ C * ‖u‖ * ‖v‖ :=
    (sobolevBilinearProduct k hk).le_opNorm₂ u v
  have hconj (f g : FourierL2) :
      ‖fourierConjugate f - fourierConjugate g‖ = ‖f - g‖ := by
    change ‖sobolevConjugation f - sobolevConjugation g‖ = _
    rw [← map_sub, sobolevConjugation_apply, fourierConjugate_norm]
  induction m with
  | zero =>
    exact ⟨R, 1, hR, by positivity, (by simp [sobolevOddPower]),
      (by intros; simp [sobolevOddPower])⟩
  | succ m ih =>
    obtain ⟨A, K, hA, hK, hbound, hlip⟩ := ih
    let M : FourierL2 → FourierL2 := fun f =>
      sobolevProduct k hk (sobolevOddPower k hk m f) (fourierConjugate f)
    let B := C * A * R
    let L := C * (K * R + A)
    have hB : 0 ≤ B := by positivity
    have hL : 0 ≤ L := by positivity
    have hMbound (f : FourierL2) (hf : ‖f‖ ≤ R) : ‖M f‖ ≤ B := by
      calc
        _ ≤ C * ‖sobolevOddPower k hk m f‖ * ‖fourierConjugate f‖ := hprod _ _
        _ ≤ B := by
          simp only [fourierConjugate_norm]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound f hf) hC) hf
            (norm_nonneg f) (mul_nonneg hC hA)
    have hMlip (f g : FourierL2) (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
        ‖M f - M g‖ ≤ L * ‖f - g‖ := by
      calc
        _ ≤ C * (‖sobolevOddPower k hk m f - sobolevOddPower k hk m g‖ *
            ‖fourierConjugate f‖ + ‖sobolevOddPower k hk m g‖ *
              ‖fourierConjugate f - fourierConjugate g‖) :=
          norm_sobolevProduct_sub_le k hk _ _ _ _
        _ ≤ C * ((K * ‖f - g‖) * R + A * ‖f - g‖) := by
          rw [fourierConjugate_norm, hconj]
          gcongr
          · exact hlip f g hf hg
          · exact hbound g hg
        _ = L * ‖f - g‖ := by dsimp [L] <;> ring
    refine ⟨C * B * R, C * (L * R + B), by positivity, by positivity, ?_, ?_⟩
    · intro f hf
      change ‖sobolevProduct k hk (M f) f‖ ≤ _
      exact (hprod _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hMbound f hf) hC) hf (norm_nonneg f)
        (mul_nonneg hC hB))
    · intro f g hf hg
      change ‖sobolevProduct k hk (M f) f - sobolevProduct k hk (M g) g‖ ≤ _
      calc
        _ ≤ C * (‖M f - M g‖ * ‖f‖ + ‖M g‖ * ‖f - g‖) :=
          norm_sobolevProduct_sub_le k hk _ _ _ _
        _ ≤ C * ((L * ‖f - g‖) * R + B * ‖f - g‖) := by
          gcongr
          · exact hMlip f g hf hg
          · exact hMbound g hg
        _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerInteraction
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The interaction representation of the semilinear Schrödinger equation -/

open Filter Topology

namespace DefocusingNLS

/-- Strong continuity and the uniform isometry bound give joint continuity. -/
theorem continuous_schrodingerFlow_uncurry :
    Continuous (fun p : ℝ × FourierL2 => schrodingerFlow p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∀ᶠ q : ℝ × FourierL2 in 𝓝 p, dist q.2 p.2 < ε / 2 :=
    (continuous_snd.continuousAt.tendsto).eventually
      (Metric.ball_mem_nhds p.2 (by linarith))
  have hs : ∀ᶠ q : ℝ × FourierL2 in 𝓝 p,
      dist (schrodingerFlow q.1 p.2) (schrodingerFlow p.1 p.2) < ε / 2 :=
    (((continuous_schrodingerFlow p.2).comp continuous_fst).continuousAt.tendsto).eventually
      (Metric.ball_mem_nhds _ (by linarith))
  filter_upwards [hu, hs] with q hqu hqs
  calc
    _ ≤ dist (schrodingerFlow q.1 q.2) (schrodingerFlow q.1 p.2) +
        dist (schrodingerFlow q.1 p.2) (schrodingerFlow p.1 p.2) := dist_triangle _ _ _
    _ = dist q.2 p.2 + dist (schrodingerFlow q.1 p.2) (schrodingerFlow p.1 p.2) := by
      rw [(schrodingerFlow q.1).dist_map]
    _ < ε := by linarith

theorem continuous_schrodingerInteractionField (k : ℝ) (hk : 6 < k) (m : ℕ) :
    Continuous (fun p : ℝ × FourierL2 => schrodingerInteractionField k hk m p.1 p.2) := by
  have hN : Continuous (fun p : ℝ × FourierL2 =>
      sobolevOddPower k hk m (schrodingerFlow p.1 p.2)) :=
    (contDiff_sobolevOddPower k hk m).continuous.comp continuous_schrodingerFlow_uncurry
  exact (continuous_schrodingerFlow_uncurry.comp
    ((continuous_fst.neg).prodMk hN)).const_smul (-Complex.I)

theorem norm_schrodingerInteractionField (k : ℝ) (hk : 6 < k) (m : ℕ)
    (t : ℝ) (f : FourierL2) :
    ‖schrodingerInteractionField k hk m t f‖ =
      ‖sobolevOddPower k hk m (schrodingerFlow t f)‖ := by
  simp [schrodingerInteractionField, norm_smul]

theorem norm_schrodingerInteractionField_sub (k : ℝ) (hk : 6 < k) (m : ℕ)
    (t : ℝ) (f g : FourierL2) :
    ‖schrodingerInteractionField k hk m t f - schrodingerInteractionField k hk m t g‖ =
      ‖sobolevOddPower k hk m (schrodingerFlow t f) -
        sobolevOddPower k hk m (schrodingerFlow t g)‖ := by
  unfold schrodingerInteractionField
  rw [← smul_sub, ← map_sub, norm_smul, LinearIsometry.norm_map]
  simp

/-- The interaction vector field has time-uniform bounds and Lipschitz constants on norm balls. -/
theorem exists_schrodingerInteractionField_ball_bounds (k : ℝ) (hk : 6 < k) (m : ℕ)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
      (∀ t (f : FourierL2), ‖f‖ ≤ R → ‖schrodingerInteractionField k hk m t f‖ ≤ A) ∧
      (∀ t (f g : FourierL2), ‖f‖ ≤ R → ‖g‖ ≤ R →
        ‖schrodingerInteractionField k hk m t f -
          schrodingerInteractionField k hk m t g‖ ≤ K * ‖f - g‖) := by
  obtain ⟨A, K, hA, hK, hbound, hlip⟩ := exists_sobolevOddPower_ball_bounds k hk m R hR
  refine ⟨A, K, hA, hK, ?_, ?_⟩
  · intro t f hf
    rw [norm_schrodingerInteractionField]
    exact hbound _ (by simpa using hf)
  · intro t f g hf hg
    rw [norm_schrodingerInteractionField_sub]
    have h := hlip (schrodingerFlow t f) (schrodingerFlow t g)
      (by simpa using hf) (by simpa using hg)
    simpa only [← map_sub, LinearIsometry.norm_map] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevTranslation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Spatial translations on the actual Fourier Sobolev space -/

open Filter Topology
open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

theorem sobolevTranslation_add (x y : SchrodingerTorus) (f : FourierL2) :
    sobolevTranslation (x + y) f = sobolevTranslation x (sobolevTranslation y f) := by
  ext n
  simp only [sobolevTranslation_apply, torusCharacter_add, mul_assoc]

/-- The Fourier action represents translation of the continuous torus function. -/
theorem sobolevTorusFunction_translation (k : ℝ) (hk : 6 < k)
    (x y : SchrodingerTorus) (f : FourierL2) :
    sobolevTorusFunction k (sobolevTranslation x f) y = sobolevTorusFunction k f (x + y) := by
  simp only [sobolevTorusFunction_eq_tsum k hk]
  apply tsum_congr
  intro n
  simp only [sobolevFourierCoefficient, sobolevTranslation_apply, torusCharacter_add,
    Algebra.smul_def]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingTorus
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform point observation for the expanding-torus norm

Torus coordinates are normalized by the expanding scale. The coefficient norm
is exactly the volume-weighted `Y_L` norm, with no change of Fourier weight.
-/

open Filter Topology

namespace DefocusingNLS

theorem expandingTorusFunction_point_bound (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : SchrodingerTorus) :
    ‖expandingTorusFunction a k L f x‖ ≤ expandingEmbeddingBound a k * ‖f‖ :=
  (ContinuousMap.norm_coe_le_norm _ x).trans
    (expandingTorusFunction_norm_le a k L ha ha1 hk hL f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded observation for the exact expanding-torus model -/

open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

/-- Evaluation has one operator-norm bound for every expanding torus and every point. -/
theorem expandingPointEvaluation_norm_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (x : SchrodingerTorus) :
    ‖expandingPointEvaluation a k L ha ha1 hk hL x‖ ≤ expandingEmbeddingBound a k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  rw [← expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL]
  exact expandingTorusFunction_point_bound a k L ha ha1 hk hL f x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeStep
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Inhomogeneous propagation in the exact expanding Sobolev norms

The forcing at time `τ` is represented in `Y_(L exp(τ/2))`.  Its free transport
therefore lands in the same final space `Y_(L exp(t/2))` for every `τ ∈ [0,t]`.
The estimate keeps the exact exponential kernel and is uniform in `L ≥ 1`.
-/

open MeasureTheory Set

namespace DefocusingNLS

/-- Every forcing time is transported into the prescribed final expanding torus. -/
theorem expandingDuhamel_destination (L t τ : ℝ) :
    expandingRadius (expandingRadius L τ) (t - τ) = expandingRadius L t := by
  rw [expandingRadius_add]
  congr 1
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier-mode variation of constants on the moving torus

The normalized Hilbert-space Duhamel construction has the exact physical
Fourier integrating factor.  The Fourier modes refer to fixed `y/L_s`, as
in the manuscript's interpretation of the expanding-torus equation.
-/

open Set MeasureTheory

namespace DefocusingNLS

theorem expandingFreeMode_ne_zero (a b L s : ℝ) (n : frequencyLattice) :
    expandingFreeMode a b L s n ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)

theorem expandingFreeMode_add (a b L s t : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingFreeMode a b L (s + t) n =
      expandingFreeMode a b L s n * expandingFreeMode a b (expandingRadius L s) t n := by
  unfold expandingFreeMode
  rw [expandingFreeAmplitude_add, expandingFreeTime_add L s t hL, schrodingerMultiplier_add]
  ring

theorem expandingFreeMode_kernel (a b L s τ : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingFreeMode a b (expandingRadius L τ) (s - τ) n =
      expandingFreeMode a b L s n * (expandingFreeMode a b L τ n)⁻¹ := by
  have h := expandingFreeMode_add a b L τ (s - τ) hL n
  rw [add_sub_cancel] at h
  apply (eq_mul_inv_iff_mul_eq₀ (expandingFreeMode_ne_zero a b L τ n)).2
  rw [mul_comm, ← h]

/-- The physical Fourier coefficient of Duhamel is its scalar variation of constants. -/
theorem expandingDuhamel_coefficient (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (r : ℝ → FourierL2)
    (hr : ContinuousOn r (Icc 0 t)) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L t)
        (expandingDuhamel a b k L ha hk hL t r) n =
      expandingFreeMode a b L t n * ∫ τ in Icc 0 t,
        (expandingFreeMode a b L τ n)⁻¹ *
          expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n := by
  let E := expandingCoefficientCLM a k (expandingRadius L t) n
  have hI := integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr
  calc
    _ = ∫ τ in Icc 0 t, E (expandingDuhamelIntegrand a b k L ha hk hL t r τ) :=
      (E.integral_comp_comm hI).symm
    _ = ∫ τ in Icc 0 t, expandingFreeMode a b L t n *
        ((expandingFreeMode a b L τ n)⁻¹ *
          expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      change expandingFourierCoefficient a k (expandingRadius L t)
        (expandingDuhamelIntegrand a b k L ha hk hL t r τ) n = _
      rw [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ]
      have h := expandingFreeStep_coefficient a b k (expandingRadius L τ) (t - τ)
        ha hk (hL.trans (expandingRadius_ge L τ hL hτ.1)) (sub_nonneg.mpr hτ.2) (r τ) n
      rw [expandingDuhamel_destination] at h
      rw [h]
      change expandingFreeMode a b (expandingRadius L τ) (t - τ) n * _ = _
      rw [expandingFreeMode_kernel a b L t τ hL n, mul_assoc]
    _ = _ := integral_const_mul _ _

/-- Every continuous mild trajectory satisfies the exact modewise integral equation. -/
theorem expandingMild_coefficient (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 t))
    (u₀ : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L t)
      (expandingFreeStep a b k L t ha hk hL ht u₀ +
        expandingDuhamel a b k L ha hk hL t r) n =
      expandingFreeMode a b L t n *
        (expandingFourierCoefficient a k L u₀ n + ∫ τ in Icc 0 t,
          (expandingFreeMode a b L τ n)⁻¹ *
            expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n) := by
  rw [← expandingCoefficientCLM_apply, map_add, expandingCoefficientCLM_apply,
    expandingCoefficientCLM_apply, expandingDuhamel_coefficient a b k L t ha hk hL r hr n,
    expandingFreeStep_coefficient a b k L t ha hk hL ht u₀ n]
  change expandingFreeMode a b L t n * _ + expandingFreeMode a b L t n * _ = _
  exact (mul_add _ _ _).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual Fourier-mode equation on an expanding torus

At fixed normalized torus position, each physical coefficient solves the
Schrödinger equation with the expected frequency factor `L_s⁻² |n|²`.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem hasDerivAt_expandingFreeTime (L s : ℝ) :
    HasDerivAt (expandingFreeTime L) (L ^ (-2 : ℝ) * Real.exp (-s)) s := by
  have h := ((hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_id s).neg).exp)).const_mul (L ^ (-2 : ℝ))
  refine h.congr_deriv (Eq.symm ?_)
  · dsimp
    ring

theorem hasDerivAt_expandingFreeAmplitude (a b s : ℝ) :
    HasDerivAt (expandingFreeAmplitude a b)
      ((-(a : ℂ) + Complex.I * b) * expandingFreeAmplitude a b s) s := by
  let C : ℂ := -(a : ℂ) + Complex.I * b
  have h : HasDerivAt (fun t : ℝ => Complex.exp (C * (t : ℂ)))
      (Complex.exp (C * (s : ℂ)) * C) s := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (s : ℂ)).const_mul C).cexp).comp_ofReal
  have heq : (fun t : ℝ => Complex.exp (C * (t : ℂ))) = expandingFreeAmplitude a b := by
    funext t
    unfold expandingFreeAmplitude
    congr 1
    dsimp [C]
    push_cast
    ring
  rw [heq] at h
  apply h.congr_deriv
  have hs : Complex.exp (C * (s : ℂ)) = expandingFreeAmplitude a b s := congrFun heq s
  rw [hs]
  exact mul_comm _ _

theorem hasDerivAt_expandingFreeMode (a b L s : ℝ) (n : frequencyLattice) :
    HasDerivAt (fun t => expandingFreeMode a b L t n)
      (expandingModeRate a b L s n * expandingFreeMode a b L s n) s := by
  have hp := (hasDerivAt_schrodingerMultiplier_mul n 1 (expandingFreeTime L s)).scomp s
    (hasDerivAt_expandingFreeTime L s)
  simp only [mul_one] at hp
  have h := (hasDerivAt_expandingFreeAmplitude a b s).mul hp
  refine h.congr_deriv (Eq.symm ?_)
  · unfold expandingModeRate expandingFreeMode
    simp only [Complex.real_smul, Function.comp_def]
    push_cast
    ring

theorem continuous_expandingFreeMode (a b L : ℝ) (n : frequencyLattice) :
    Continuous (fun t => expandingFreeMode a b L t n) :=
  continuous_iff_continuousAt.mpr (fun t =>
    (hasDerivAt_expandingFreeMode a b L t n).continuousAt)

/-- Physical coefficient evaluation is jointly continuous in the radius and vector. -/
theorem continuous_expandingFourierCoefficient (a k : ℝ) (n : frequencyLattice) :
    Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingFourierCoefficient a k p.1.1 p.2 n) := by
  have hL : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1 ^ (2 * a)) :=
    hL.rpow_const (fun p => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one p.1.2)))
  have hh : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1 ^ (12 - 2 * k)) :=
    hL.rpow_const (fun p => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one p.1.2)))
  have hw : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingSobolevWeight a k p.1.1 n) := by
    unfold expandingSobolevWeight expandingSobolevWeightSq
    exact continuous_const.mul (Real.continuous_sqrt.comp
      ((hl.mul continuous_const).add (hh.mul continuous_const)))
  exact (Complex.continuous_ofReal.comp
    (hw.inv₀ (fun p => (expandingSobolevWeight_pos a k p.1.1 p.1.2 n).ne'))).mul
    ((lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n).continuous.comp continuous_snd)

theorem continuousOn_expandingPhysicalCoefficient (a k L T : ℝ) (hL : 1 ≤ L)
    (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 T)) (n : frequencyLattice) :
    ContinuousOn (fun t => expandingFourierCoefficient a k (expandingRadius L t) (r t) n)
      (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_expandingFourierCoefficient a k n).comp
    ((expandingRadiusCurve L T hL).continuous.prodMk hr.domRestrict)

/-- Differentiating the exact mild formula gives the actual moving Fourier equation. -/
theorem hasDerivAt_expandingMild_coefficient (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u r : ℝ → FourierL2) (u₀ : FourierL2) (hr : ContinuousOn r (Icc 0 T))
    (hu : ∀ (s : ℝ) (hs : s ∈ Icc 0 T), u s = expandingFreeStep a b k L s ha hk hL hs.1 u₀ +
      expandingDuhamel a b k L ha hk hL s r)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (n : frequencyLattice) :
    HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n)
      (expandingModeRate a b L t n *
        expandingFourierCoefficient a k (expandingRadius L t) (u t) n +
        expandingFourierCoefficient a k (expandingRadius L t) (r t) n) t := by
  let c := expandingFourierCoefficient a k L u₀ n
  let f := fun s => (expandingFreeMode a b L s n)⁻¹ *
    expandingFourierCoefficient a k (expandingRadius L s) (r s) n
  have hf : ContinuousOn f (Icc 0 T) :=
    ((continuous_expandingFreeMode a b L n).inv₀
      (expandingFreeMode_ne_zero a b L · n)).continuousOn.mul
        (continuousOn_expandingPhysicalCoefficient a k L T hL r hr n)
  have hI := intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) t ht)
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hd := (hasDerivAt_expandingFreeMode a b L t n).mul
    ((hasDerivAt_const t c).add hI)
  have heq : (fun s => expandingFreeMode a b L s n * (c + ∫ τ in 0..s, f τ)) =ᶠ[𝓝 t]
      (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [hu s ⟨hs.1.le, hs.2.le⟩,
      expandingMild_coefficient a b k L s ha hk hL hs.1.le r
        (hr.mono (Icc_subset_Icc le_rfl hs.2.le)) u₀ n]
    congr 2
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_Icc_eq_integral_Ioc]
  have heqt := heq.eq_of_nhds
  apply (hd.congr_of_eventuallyEq heq.symm).congr_deriv
  rw [← heqt]
  dsimp [f]
  have hc : expandingFreeMode a b L t n *
      ((expandingFreeMode a b L t n)⁻¹ *
        expandingFourierCoefficient a k (expandingRadius L t) (r t) n) =
      expandingFourierCoefficient a k (expandingRadius L t) (r t) n := by
    rw [← mul_assoc, mul_inv_cancel₀ (expandingFreeMode_ne_zero a b L t n), one_mul]
  rw [zero_add, hc]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevLocalFlow
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Local Sobolev solutions in the Schrödinger interaction representation

The actual polynomial field satisfies the Banach-space Picard–Lindelöf
hypotheses. This establishes local existence without treating the nonlinear
Cauchy theory as an external assumption.
-/

open Filter Topology Set Metric

namespace DefocusingNLS

/-- Local existence for the actual interaction equation in `H^k`. -/
theorem exists_sobolevInteractionSolution (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) :
    ∃ T : ℝ, 0 < T ∧ ∃ v : ℝ → FourierL2, v 0 = f₀ ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt v (schrodingerInteractionField k hk m t (v t)) t := by
  obtain ⟨A, K, hA, hK, hbound, hlip⟩ :=
    exists_schrodingerInteractionField_ball_bounds k hk m (‖f₀‖ + 1) (by positivity)
  let T : ℝ := 1 / (A + 1)
  have hT : 0 < T := by dsimp [T] <;> positivity
  have hnorm (f : FourierL2) (hf : f ∈ closedBall f₀ 1) : ‖f‖ ≤ ‖f₀‖ + 1 := by
    have hd : ‖f - f₀‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hf
    calc
      ‖f‖ = ‖(f - f₀) + f₀‖ := by congr 1; abel
      _ ≤ ‖f - f₀‖ + ‖f₀‖ := norm_add_le _ _
      _ ≤ ‖f₀‖ + 1 := by linarith
  let t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have hpl : IsPicardLindelof (schrodingerInteractionField k hk m)
      t₀ f₀ 1 0 ⟨A, hA⟩ ⟨K, hK⟩ := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro f hf g hg
      rw [dist_eq_norm, dist_eq_norm]
      change ‖schrodingerInteractionField k hk m t f - schrodingerInteractionField k hk m t g‖ ≤
        K * ‖f - g‖
      exact hlip t f g (hnorm f hf) (hnorm g hg)
    · intro f hf
      exact ((continuous_schrodingerInteractionField k hk m).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    · intro t ht f hf
      exact hbound t f (hnorm f hf)
    · change A * max (T - 0) (0 - -T) ≤ (1 : ℝ) - 0
      simp only [sub_zero, sub_neg_eq_add, zero_add, max_self]
      dsimp [T]
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : 0 < A + 1)).2
      linarith
  obtain ⟨v, hv₀, hv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨T, hT, v, hv₀, ?_⟩
  intro t ht
  exact (hv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerNonlinearEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Returning from the interaction equation to the Schrödinger equation -/

open Filter Topology Set

namespace DefocusingNLS

/-- A differentiable Sobolev curve under the free group loses exactly two derivatives. -/
theorem hasDerivAt_lowerSobolev_schrodingerCurve
    (v : ℝ → FourierL2) (v' : FourierL2) (t : ℝ) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => schrodingerFlow s (lowerSobolevInclusion (v s)))
      (schrodingerFlow t (lowerSobolevGenerator (v t)) +
        schrodingerFlow t (lowerSobolevInclusion v')) t := by
  let w : ℝ → FourierL2 := fun s =>
    schrodingerFlow s (lowerSobolevInclusion (v s - v t))
  have hw : HasDerivAt w (schrodingerFlow t (lowerSobolevInclusion v')) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hl := ((lowerSobolevInclusion.restrictScalars ℝ).continuous.tendsto v').comp
      hv.tendsto_slope
    have hp := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)).prodMk_nhds hl
    have h := continuous_schrodingerFlow_uncurry.continuousAt.tendsto.comp hp
    change Tendsto (fun s => schrodingerFlow s (lowerSobolevInclusion (slope v t s)))
      (𝓝[≠] t) (𝓝 (schrodingerFlow t (lowerSobolevInclusion v'))) at h
    have hreal (s c : ℝ) (z : FourierL2) : schrodingerFlow s (c • z) = c • schrodingerFlow s z :=
      (schrodingerFlow s).toLinearMap.map_smul_of_tower c z
    apply h.congr'
    filter_upwards with s
    simp [w, slope, hreal]
  have hfixed := hasDerivAt_lowerSobolev_schrodingerFlow (v t) t
  convert hfixed.add hw using 1
  all_goals try with_reducible_and_instances rfl
  funext s
  dsimp [w]
  rw [← map_add, ← map_add]
  congr 2
  abel

/-- The local interaction solution gives the nonlinear Schrödinger equation in `H^(k-2)`. -/
theorem hasDerivAt_of_schrodingerInteraction
    (k : ℝ) (hk : 6 < k) (m : ℕ) (v : ℝ → FourierL2) (t : ℝ)
    (hv : HasDerivAt v (schrodingerInteractionField k hk m t (v t)) t) :
    HasDerivAt (fun s => lowerSobolevInclusion (schrodingerFlow s (v s)))
      (lowerSobolevGenerator (schrodingerFlow t (v t)) -
        Complex.I • lowerSobolevInclusion
          (sobolevOddPower k hk m (schrodingerFlow t (v t)))) t := by
  have h := hasDerivAt_lowerSobolev_schrodingerCurve v _ t hv
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    exact lowerSobolevInclusion_schrodingerFlow s (v s)
  · rw [lowerSobolevGenerator_schrodingerFlow]
    unfold schrodingerInteractionField
    rw [map_smul, lowerSobolevInclusion_schrodingerFlow, map_smul,
      ← schrodingerFlow_add]
    simp [sub_eq_add_neg]

/-- A continuous Sobolev curve remains continuous after free evolution. -/
theorem continuousOn_schrodingerFlow_curve (v : ℝ → FourierL2) (J : Set ℝ)
    (hv : ContinuousOn v J) : ContinuousOn (fun s => schrodingerFlow s (v s)) J := by
  intro t ht
  have hp : ContinuousWithinAt (fun s : ℝ => (s, v s)) J t :=
    (continuousWithinAt_id : ContinuousWithinAt (id : ℝ → ℝ) J t).prodMk (hv t ht)
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun s : ℝ => (s, v s))
    (g := fun p : ℝ × FourierL2 => schrodingerFlow p.1 p.2)
    (continuous_schrodingerFlow_uncurry.continuousAt (x := (t, v t))) hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevTranslationEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Translation covariance of the strong nonlinear Schrödinger equation -/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem sobolevFourierCoefficient_translation (k : ℝ) (x : SchrodingerTorus)
    (f : FourierL2) (n : frequencyLattice) :
    sobolevFourierCoefficient k (sobolevTranslation x f) n =
      torusCharacter n x * sobolevFourierCoefficient k f n := by
  simp only [sobolevFourierCoefficient, sobolevTranslation_apply, Algebra.smul_def]
  ring

theorem sobolevProduct_translation (k : ℝ) (hk : 6 < k) (x : SchrodingerTorus)
    (f g : FourierL2) :
    sobolevProduct k hk (sobolevTranslation x f) (sobolevTranslation x g) =
      sobolevTranslation x (sobolevProduct k hk f g) := by
  ext n
  simp only [sobolevTranslation_apply, sobolevProduct_apply, sobolevProductCoefficient]
  simp only [sobolevFourierCoefficient_translation]
  have heq (j : frequencyLattice) :
      (torusCharacter j x * sobolevFourierCoefficient k f j) *
        (torusCharacter (n - j) x * sobolevFourierCoefficient k g (n - j)) =
      torusCharacter n x * (sobolevFourierCoefficient k f j *
        sobolevFourierCoefficient k g (n - j)) := by
    have hchar : torusCharacter j x * torusCharacter (n - j) x = torusCharacter n x := by
      rw [← torusCharacter_frequency_add, add_sub_cancel]
    calc
      _ = (torusCharacter j x * torusCharacter (n - j) x) *
        (sobolevFourierCoefficient k f j * sobolevFourierCoefficient k g (n - j)) := by ring
      _ = _ := by rw [hchar]
  simp_rw [heq]
  rw [tsum_mul_left]
  ring

theorem fourierConjugate_translation (x : SchrodingerTorus) (f : FourierL2) :
    fourierConjugate (sobolevTranslation x f) = sobolevTranslation x (fourierConjugate f) := by
  ext n
  simp [torusCharacter_neg]

/-- Translation commutes with the actual polynomial Sobolev nonlinearity. -/
theorem sobolevOddPower_translation (k : ℝ) (hk : 6 < k) (m : ℕ)
    (x : SchrodingerTorus) (f : FourierL2) :
    sobolevOddPower k hk m (sobolevTranslation x f) =
      sobolevTranslation x (sobolevOddPower k hk m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sobolevOddPower, ih, fourierConjugate_translation, sobolevProduct_translation]

theorem schrodingerFlow_translation (t : ℝ) (x : SchrodingerTorus) (f : FourierL2) :
    schrodingerFlow t (sobolevTranslation x f) =
      sobolevTranslation x (schrodingerFlow t f) := by
  ext n
  simp only [schrodingerFlow_apply, sobolevTranslation_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevPhase
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Unit-phase covariance of the Sobolev Schrödinger equation -/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem fourierConjugate_smul (c : ℂ) (f : FourierL2) :
    fourierConjugate (c • f) = conj c • fourierConjugate f := by
  ext n
  simp

/-- Odd powers commute with every constant phase of modulus one. -/
theorem sobolevOddPower_phase (k : ℝ) (hk : 6 < k) (m : ℕ) (c : Circle) (f : FourierL2) :
    sobolevOddPower k hk m (sobolevPhase c f) =
      sobolevPhase c (sobolevOddPower k hk m f) := by
  have hc : (c : ℂ) * conj (c : ℂ) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm]
    simp [Circle.norm_coe]
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sobolevOddPower, sobolevPhase_apply] at ih ⊢
    rw [ih, fourierConjugate_smul]
    simp only [sobolevProduct_smul_left, sobolevProduct_smul_right, smul_smul]
    congr 1
    calc
      _ = ((c : ℂ) * conj (c : ℂ)) * (c : ℂ) := by ring
      _ = (c : ℂ) := by rw [hc, one_mul]

theorem sobolevTorusFunction_phase (k : ℝ) (hk : 6 < k) (c : Circle)
    (f : FourierL2) (x : SchrodingerTorus) :
    sobolevTorusFunction k (sobolevPhase c f) x = (c : ℂ) * sobolevTorusFunction k f x := by
  simp only [sobolevTorusFunction_apply k hk, sobolevPhase_apply, map_smul, smul_eq_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevAmplitude
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scalar amplitude covariance of the Sobolev nonlinearity

This exact scaling identity supplies the amplitude factor in the passage from
similarity time to physical Schrödinger time.
-/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem sobolevOddPower_smul (k : ℝ) (hk : 6 < k) (m : ℕ)
    (c : ℂ) (f : FourierL2) :
    sobolevOddPower k hk m (c • f) =
      ((c * conj c) ^ m * c) • sobolevOddPower k hk m f := by
  induction m with
  | zero => simp [sobolevOddPower]
  | succ m ih =>
    simp only [sobolevOddPower, ih, fourierConjugate_smul,
      sobolevProduct_smul_left, sobolevProduct_smul_right, smul_smul]
    congr 1
    rw [pow_succ]
    ring

theorem sobolevOddPower_smul_norm (k : ℝ) (hk : 6 < k) (m : ℕ)
    (c : ℂ) (f : FourierL2) :
    sobolevOddPower k hk m (c • f) =
      ((‖c‖ ^ (2 * m) : ℝ) : ℂ) • (c • sobolevOddPower k hk m f) := by
  rw [sobolevOddPower_smul, smul_smul, Complex.mul_conj, ← Complex.sq_norm]
  congr 1
  rw [← Complex.ofReal_pow, ← pow_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalAmplitude
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The amplitude restoring physical Schrödinger time

For `2 a m = 1`, the factor below has precisely the nonlinear scaling
required by the clock `L⁻² (1 - exp(-s))`.
-/

namespace DefocusingNLS

theorem expandingPhysicalAmplitude_norm (a b L s : ℝ) (hL : 0 < L) :
    ‖expandingPhysicalAmplitude a b L s‖ = L ^ (2 * a) * Real.exp (a * s) := by
  rw [expandingPhysicalAmplitude, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _), expandingFreeAmplitude_norm]
  simp only [neg_neg]

theorem hasDerivAt_expandingPhysicalAmplitude (a b L s : ℝ) :
    HasDerivAt (expandingPhysicalAmplitude a b L)
      (((a : ℂ) - Complex.I * b) * expandingPhysicalAmplitude a b L s) s := by
  have h := (hasDerivAt_expandingFreeAmplitude (-a) (-b) s).const_mul
    ((L ^ (2 * a) : ℝ) : ℂ)
  refine h.congr_deriv (Eq.symm ?_)
  · unfold expandingPhysicalAmplitude
    push_cast
    ring

theorem expandingPhysicalAmplitude_power (a b L s : ℝ) (hL : 0 < L)
    (m : ℕ) (ham : 2 * a * m = 1) :
    ‖expandingPhysicalAmplitude a b L s‖ ^ (2 * m) = L ^ 2 * Real.exp s := by
  have he : 2 * a * ((2 * m : ℕ) : ℝ) = 2 := by
    push_cast
    nlinarith [ham]
  have hes : a * s * ((2 * m : ℕ) : ℝ) = s := by
    calc
      _ = (2 * a * (m : ℝ)) * s := by push_cast <;> ring
      _ = s := by rw [ham, one_mul]
  rw [expandingPhysicalAmplitude_norm a b L s hL, mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hL.le, he, Real.rpow_two,
    ← Real.exp_nat_mul]
  congr 2
  simpa only [mul_comm] using hes

theorem expandingPhysicalAmplitude_clock (a b L s : ℝ) (hL : 0 < L)
    (m : ℕ) (ham : 2 * a * m = 1) :
    (L ^ (-2 : ℝ) * Real.exp (-s)) *
      ‖expandingPhysicalAmplitude a b L s‖ ^ (2 * m) = 1 := by
  rw [expandingPhysicalAmplitude_power a b L s hL m ham]
  have hLp : L ^ (-2 : ℝ) * L ^ 2 = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hL]
    norm_num
  have he : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = (L ^ (-2 : ℝ) * L ^ 2) * (Real.exp (-s) * Real.exp s) := by ring
    _ = 1 := by rw [hLp, he, one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalClock
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The inverse clock for the physical Schrödinger solution -/

namespace DefocusingNLS

theorem hasDerivAt_expandingInverseClock (L t : ℝ) (ht : 0 < 1 - L ^ 2 * t) :
    HasDerivAt (expandingInverseClock L) (L ^ 2 / (1 - L ^ 2 * t)) t := by
  have h := ((((hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_id t).const_mul (L ^ 2))).log ht.ne').neg)
  refine h.congr_deriv (Eq.symm ?_)
  · dsimp
    ring

theorem expandingInverseClock_derivative_cancel (L t : ℝ) (hL : 0 < L)
    (ht : 0 < 1 - L ^ 2 * t) :
    (L ^ (-2 : ℝ) * Real.exp (-expandingInverseClock L t)) *
      (L ^ 2 / (1 - L ^ 2 * t)) = 1 := by
  rw [exp_neg_expandingInverseClock L t ht]
  have hc := radius_clock_cancel L hL
  have hb := ht.ne'
  calc
    _ = (L ^ (-2 : ℝ) * L ^ 2) * ((1 - L ^ 2 * t) / (1 - L ^ 2 * t)) := by ring
    _ = 1 := by rw [mul_comm (L ^ (-2 : ℝ)) (L ^ 2), hc, div_self hb, one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalPath
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous identification with a fixed Fourier Sobolev space

Inverse weight transfer keeps physical Fourier coefficients unchanged.
It permits strong time derivatives to be stated in one fixed Banach space.
-/

open Set Filter Topology

namespace DefocusingNLS

theorem expandingPhysicalPath_coefficient (a k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (t : Icc (0 : ℝ) T) (n : frequencyLattice) :
    expandingPhysicalPath a k L T ha hk hL u t n =
      (expandingSobolevWeight a k 1 n : ℂ) *
        expandingFourierCoefficient a k (expandingRadius L t) (u t) n := by
  change (expandingInverseRatio a k (expandingRadius L t) n : ℂ) * u t n = _
  unfold expandingInverseRatio expandingFourierCoefficient
  push_cast
  rw [div_eq_mul_inv, mul_assoc]

/-- A physical Fourier-coordinate derivative transports into the fixed weighted model. -/
theorem hasDerivAt_expandingPhysicalPath_coordinate (a k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (t : ℝ) (ht : t ∈ Ioo 0 T)
    (n : frequencyLattice) (d : ℂ)
    (hd : HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s)
      (u (projIcc 0 T hT s)) n) d t) :
    HasDerivAt (fun s => expandingPhysicalPath a k L T ha hk hL u (projIcc 0 T hT s) n)
      ((expandingSobolevWeight a k 1 n : ℂ) * d) t := by
  apply (hd.const_mul _).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [projIcc_of_mem _ ⟨hs.1.le, hs.2.le⟩,
    expandingPhysicalPath_coefficient a k L T ha hk hL u ⟨s, hs.1.le, hs.2.le⟩ n]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_FourierCoordinateDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierContraction_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.lowerSobolevGenerator_apply _root_.OAI.DefocusingNLS.lowerSobolevInclusion_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schrodingerFlow_apply _root_.OAI.DefocusingNLS.schrodingerFlow_zero _root_.OAI.DefocusingNLS.schrodingerMultiplier_norm _root_.OAI.DefocusingNLS.schrodingerMultiplier_zero _root_.OAI.DefocusingNLS.schrodingerUnitary_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm_apply _root_.OAI.DefocusingNLS.torusCharacter_zero _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recovering a strong Fourier-space derivative from continuous coordinates

For the Schrödinger application the candidate derivative loses two Sobolev
orders. Once that derivative is a continuous Hilbert-space curve, its
coordinate identities imply the strong derivative by the fundamental
theorem of calculus.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem hasDerivAt_fourierL2_of_coordinates (u v : ℝ → FourierL2) (a b t : ℝ)
    (hv : ContinuousOn v (Ioo a b))
    (hu : ∀ s ∈ Ioo a b, ∀ n : frequencyLattice,
      HasDerivAt (fun x => u x n) (v s n) s)
    (ht : t ∈ Ioo a b) : HasDerivAt u (v t) t := by
  have hvt : ContinuousAt v t := (hv t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hmeas := hv.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t ht
  have hi : IntervalIntegrable v volume t t := by simp
  have hd := (intervalIntegral.integral_hasDerivAt_right hi hmeas hvt).const_add (u t)
  have heq : u =ᶠ[𝓝 t] (fun s => u t + ∫ x in t..s, v x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hseg : uIcc t s ⊆ Ioo a b := by
      intro x hx
      exact ⟨(lt_min ht.1 hs.1).trans_le hx.1,
        hx.2.trans_lt (max_lt ht.2 hs.2)⟩
    have hvi : IntervalIntegrable v volume t s := (hv.mono hseg).intervalIntegrable
    ext n
    let E := lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n
    have hvin : IntervalIntegrable (fun x => v x n) volume t s :=
      (E.continuous.comp_continuousOn (hv.mono hseg)).intervalIntegrable
    have hn := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => u x n) (f' := fun x => v x n)
      (fun x hx => hu x (hseg hx) n) hvin
    have hE : (∫ x in t..s, v x) n = ∫ x in t..s, v x n :=
      (E.intervalIntegral_comp_comm hvi).symm
    change u s n = u t n + (∫ x in t..s, v x) n
    rw [hE, hn]
    abel
  simpa only [zero_add] using hd.congr_of_eventuallyEq heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingStrongEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong derivatives for the moving-torus equation

The time-dependent Laplacian loses two Sobolev orders.  After this loss,
continuity of the candidate derivative upgrades the Fourier-mode equation
to a strong Hilbert-space equation.
-/

open Set Filter Topology

namespace DefocusingNLS

theorem continuousOn_expandingReducedField (a b L : ℝ) (u r : ℝ → FourierL2)
    (J : Set ℝ) (hu : ContinuousOn u J) (hr : ContinuousOn r J) :
    ContinuousOn (expandingReducedField a b L u r) J := by
  have hlow := lowerSobolevInclusion.continuous.comp_continuousOn hu
  have hgen := lowerSobolevGenerator.continuous.comp_continuousOn hu
  have hsource := lowerSobolevInclusion.continuous.comp_continuousOn hr
  have hcoef : Continuous (fun t : ℝ => L ^ (-2 : ℝ) * Real.exp (-t)) := by fun_prop
  exact ((hlow.const_smul (-(a : ℂ) + Complex.I * b)).add
    (hcoef.continuousOn.smul hgen)).add hsource

/-- A continuous Fourier solution of the exact mode equations is a strong solution
in the space with two fewer Sobolev derivatives. -/
theorem hasDerivAt_expandingReducedField (a b L A B : ℝ) (u r : ℝ → FourierL2)
    (hu : ContinuousOn u (Ioo A B)) (hr : ContinuousOn r (Ioo A B))
    (hmode : ∀ t ∈ Ioo A B, ∀ n : frequencyLattice,
      HasDerivAt (fun s => u s n) (expandingModeRate a b L t n * u t n + r t n) t)
    (t : ℝ) (ht : t ∈ Ioo A B) :
    HasDerivAt (fun s => lowerSobolevInclusion (u s))
      (expandingReducedField a b L u r t) t := by
  apply hasDerivAt_fourierL2_of_coordinates _ _ A B t
    (continuousOn_expandingReducedField a b L u r (Ioo A B) hu hr) _ ht
  intro s hs n
  have h := (hmode s hs n).const_mul ((((1 + ‖n‖ ^ 2)⁻¹ : ℝ) : ℂ))
  apply h.congr_deriv
  change (((1 + ‖n‖ ^ 2)⁻¹ : ℝ) : ℂ) *
      (expandingModeRate a b L s n * u s n + r s n) =
    (-(a : ℂ) + Complex.I * b) • (lowerSobolevInclusion (u s) n) +
      (L ^ (-2 : ℝ) * Real.exp (-s)) • (lowerSobolevGenerator (u s) n) +
      lowerSobolevInclusion (r s) n
  simp only [smul_eq_mul, Complex.real_smul, lowerSobolevInclusion_apply,
    lowerSobolevGenerator_apply, expandingModeRate]
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMildStrong
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The moving-scale mild solution is a strong Sobolev solution

Pulling back the exact weights identifies the changing spaces with the
radius-one Fourier space. The resulting curve satisfies the physical
Schrödinger equation with the expected two-derivative loss.
-/

open Set

namespace DefocusingNLS

theorem hasDerivAt_expandingMild_strong (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (r : ℝ → FourierL2) (hr : Continuous r)
    (u₀ : FourierL2)
    (hu : ∀ s : Icc (0 : ℝ) T, u s =
      expandingFreeStep a b k L s ha hk hL s.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL s r)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    let rC : C(Icc (0 : ℝ) T, FourierL2) := ⟨fun s => r s, hr.comp continuous_subtype_val⟩
    let w := fun s => expandingPhysicalPath a k L T ha hk hL u (projIcc 0 T hT s)
    let j := fun s => expandingPhysicalPath a k L T ha hk hL rC (projIcc 0 T hT s)
    HasDerivAt (fun s => lowerSobolevInclusion (w s)) (expandingReducedField a b L w j t) t := by
  intro rC w j
  apply hasDerivAt_expandingReducedField a b L 0 T w j
    (((expandingPhysicalPath a k L T ha hk hL u).continuous.comp continuous_projIcc).continuousOn)
    (((expandingPhysicalPath a k L T ha hk hL rC).continuous.comp continuous_projIcc).continuousOn)
    _ t ht
  intro s hs n
  let uExt := fun τ => u (projIcc 0 T hT τ)
  have hue (τ : ℝ) (hτ : τ ∈ Icc 0 T) : uExt τ =
      expandingFreeStep a b k L τ ha hk hL hτ.1 u₀ +
        expandingDuhamel a b k L ha hk hL τ r := by
    change u (projIcc 0 T hT τ) = _
    rw [projIcc_of_mem _ hτ]
    exact hu ⟨τ, hτ⟩
  have hm := hasDerivAt_expandingMild_coefficient a b k L T ha hk hL uExt r u₀
    hr.continuousOn hue s hs n
  have hp := hasDerivAt_expandingPhysicalPath_coordinate a k L T ha hk hL hT u s hs n
    _ hm
  apply hp.congr_deriv
  change (expandingSobolevWeight a k 1 n : ℂ) *
      (expandingModeRate a b L s n *
          expandingFourierCoefficient a k (expandingRadius L s) (uExt s) n +
        expandingFourierCoefficient a k (expandingRadius L s) (r s) n) =
    expandingModeRate a b L s n *
      expandingPhysicalPath a k L T ha hk hL u (projIcc 0 T hT s) n +
      expandingPhysicalPath a k L T ha hk hL rC (projIcc 0 T hT s) n
  dsimp [uExt]
  rw [projIcc_of_mem _ ⟨hs.1.le, hs.2.le⟩,
    expandingPhysicalPath_coefficient, expandingPhysicalPath_coefficient]
  change (expandingSobolevWeight a k 1 n : ℂ) * (_ * _ + _) =
    _ * ((expandingSobolevWeight a k 1 n : ℂ) * _) +
      (expandingSobolevWeight a k 1 n : ℂ) *
        expandingFourierCoefficient a k (expandingRadius L s) (r s) n
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonlinearStrong
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual nonlinear mild trajectory satisfies the strong equation

The coefficient-preserving inverse weight map intertwines the nonlinearities.
The resulting fixed-space curve has its strong derivative with two fewer
Sobolev derivatives, exactly as the linear and forced curves do.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingInverseTransfer_oddPower (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (f : FourierL2) :
    expandingInverseTransfer a k L ha hk hL (expandingOddPower a k L ha ha1 hk hL m f) =
      expandingOddPower a k 1 ha ha1 hk le_rfl m
        (expandingInverseTransfer a k L ha hk hL f) := by
  rw [expandingOddPower_transport a k L ha ha1 hk hL m f]
  exact congrArg (fun A : FourierL2 →L[ℂ] FourierL2 =>
    A (expandingOddPower a k 1 ha ha1 hk le_rfl m
      (expandingInverseTransfer a k L ha hk hL f)))
    (expandingWeightUnit a k L ha hk hL).inv_val

theorem hasDerivAt_expandingNonlinearMild (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (u : C(Icc (0 : ℝ) T, FourierL2)) (u₀ : FourierL2)
    (hu : u = expandingPicard a b k L T ha hk hL hT
      (expandingNonlinearReaction a k L T ha ha1 hk hL m) u₀ u)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    let w := fun s => expandingPhysicalPath a k L T ha hk hL u (projIcc 0 T hT s)
    HasDerivAt (fun s => lowerSobolevInclusion (w s))
      ((-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (w t) +
        (L ^ (-2 : ℝ) * Real.exp (-t)) • lowerSobolevGenerator (w t) +
        (-Complex.I) • lowerSobolevInclusion
          (expandingOddPower a k 1 ha ha1 hk le_rfl m (w t))) t := by
  intro w
  let F := expandingNonlinearReaction a k L T ha ha1 hk hL m
  let r := expandingReactionHistory T hT F u
  have hr : Continuous r := continuous_expandingReactionHistory T hT F u
  have hu' (s : Icc (0 : ℝ) T) : u s =
      expandingFreeStep a b k L s ha hk hL s.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL s r :=
    congrArg (fun v : C(Icc (0 : ℝ) T, FourierL2) => v s) hu
  have hs := hasDerivAt_expandingMild_strong a b k L T ha hk hL hT u r hr u₀ hu' t ht
  let rC : C(Icc (0 : ℝ) T, FourierL2) := ⟨fun s => r s, hr.comp continuous_subtype_val⟩
  let j := fun s => expandingPhysicalPath a k L T ha hk hL rC (projIcc 0 T hT s)
  change HasDerivAt (fun s => lowerSobolevInclusion (w s))
    (expandingReducedField a b L w j t) t at hs
  have hj : j t = (-Complex.I) • expandingOddPower a k 1 ha ha1 hk le_rfl m (w t) := by
    let s := projIcc 0 T hT t
    have hp : projIcc 0 T hT (s : ℝ) = s := projIcc_of_mem _ s.2
    have hR : 1 ≤ expandingRadius L s := hL.trans (expandingRadius_ge L s hL s.2.1)
    change expandingInverseTransfer a k (expandingRadius L s) ha hk
      hR (r s) = _
    change expandingInverseTransfer a k (expandingRadius L s) ha hk
      hR
      (F (projIcc 0 T hT s, u (projIcc 0 T hT s))) = _
    rw [hp]
    change expandingInverseTransfer a k (expandingRadius L s) ha hk
      hR
      ((-Complex.I) • expandingOddPower a k (expandingRadius L s) ha ha1 hk
        hR m (u s)) = _
    rw [map_smul, expandingInverseTransfer_oddPower a k (expandingRadius L s) ha ha1 hk hR m (u s)]
    rfl
  unfold expandingReducedField at hs
  rw [hj, map_smul] at hs
  exact hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSobolevEquiv
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Coefficient-preserving identification of fixed expanding and Sobolev norms -/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingToSobolev_coefficient (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (f : FourierL2) (n : frequencyLattice) :
    sobolevFourierCoefficient k (expandingToSobolev a k ha1 hk f) n =
      expandingFourierCoefficient a k 1 f n := by
  have hp := (standardSobolevWeight_pos k n).ne'
  have hw : (1 + ‖n‖ ^ 2) ^ (-k / 2) = (standardSobolevWeight k n)⁻¹ := by
    rw [standardSobolevWeight, show -k / 2 = -(k / 2) by ring, Real.rpow_neg (by positivity)]
  simp only [sobolevFourierCoefficient, expandingToSobolev_apply, hw, Complex.real_smul,
    expandingToSobolevRatio, expandingFourierCoefficient, Complex.ofReal_div, Complex.ofReal_inv]
  have hc : (standardSobolevWeight k n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSobolevNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The fixed-weight identification preserves the actual nonlinearity

Both models represent the same Fourier coefficients.  Consequently the change
of norm intertwines multiplication, conjugation and the Schrödinger generator.
-/

open scoped ComplexConjugate

namespace DefocusingNLS

private theorem coefficient_injective_p1 (k : ℝ) :
    Function.Injective (sobolevFourierCoefficient k) := by
  intro f g h
  ext n
  calc
    f n = (sobolevProductWeight k n : ℂ) * sobolevFourierCoefficient k f n :=
      (weight_mul_sobolevFourierCoefficient k f n).symm
    _ = (sobolevProductWeight k n : ℂ) * sobolevFourierCoefficient k g n := by rw [h]
    _ = g n := weight_mul_sobolevFourierCoefficient k g n

theorem expandingToSobolev_product (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f g : FourierL2) :
    expandingToSobolev a k ha1 hk (expandingProduct a k 1 ha ha1 hk le_rfl f g) =
      sobolevProduct k (by linarith) (expandingToSobolev a k ha1 hk f)
        (expandingToSobolev a k ha1 hk g) := by
  apply coefficient_injective_p1 k
  funext n
  rw [expandingToSobolev_coefficient, expandingProduct_coefficient,
    sobolevProduct_coefficient]
  unfold expandingProductCoefficient sobolevProductCoefficient
  apply tsum_congr
  intro j
  rw [expandingToSobolev_coefficient, expandingToSobolev_coefficient]

theorem expandingToSobolev_conjugate (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (f : FourierL2) :
    expandingToSobolev a k ha1 hk (fourierConjugate f) =
      fourierConjugate (expandingToSobolev a k ha1 hk f) := by
  apply coefficient_injective_p1 k
  funext n
  rw [expandingToSobolev_coefficient, expandingFourierCoefficient_conjugate,
    sobolevFourierCoefficient_conjugate, expandingToSobolev_coefficient]

theorem expandingToSobolev_oddPower (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (f : FourierL2) :
    expandingToSobolev a k ha1 hk (expandingOddPower a k 1 ha ha1 hk le_rfl m f) =
      sobolevOddPower k (by change (6 : ℝ) < k; linarith) m (expandingToSobolev a k ha1 hk f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [expandingOddPower, sobolevOddPower, expandingToSobolev_product,
      expandingToSobolev_conjugate, ih]

theorem expandingToSobolev_lowerInclusion (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (f : FourierL2) :
    expandingToSobolev a k ha1 hk (lowerSobolevInclusion f) =
      lowerSobolevInclusion (expandingToSobolev a k ha1 hk f) := by
  ext n
  simp only [expandingToSobolev_apply, lowerSobolevInclusion_apply]
  ring

theorem expandingToSobolev_lowerGenerator (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (f : FourierL2) :
    expandingToSobolev a k ha1 hk (lowerSobolevGenerator f) =
      lowerSobolevGenerator (expandingToSobolev a k ha1 hk f) := by
  ext n
  simp only [expandingToSobolev_apply, lowerSobolevGenerator_apply]
  ring

theorem sobolevTorusFunction_expandingToSobolev (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : FourierL2)
    (x : SchrodingerTorus) :
    sobolevTorusFunction k (expandingToSobolev a k ha1 hk f) x =
      expandingTorusFunction a k 1 f x := by
  rw [sobolevTorusFunction_eq_tsum k (by linarith),
    expandingTorusFunction_apply a k 1 ha ha1 hk le_rfl]
  apply tsum_congr
  intro n
  rw [expandingToSobolev_coefficient]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSobolevStrong
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The nonlinear moving-scale trajectory in the standard Sobolev space -/

open Set

namespace DefocusingNLS

/-- Changing the fixed Fourier weight preserves the reduced strong equation. -/
theorem hasDerivAt_expandingSobolev_reduced (a b k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (m : ℕ) (w : ℝ → FourierL2) (t : ℝ)
    (hw : HasDerivAt (fun s => lowerSobolevInclusion (w s))
      ((-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (w t) +
        (L ^ (-2 : ℝ) * Real.exp (-t)) • lowerSobolevGenerator (w t) +
        (-Complex.I) • lowerSobolevInclusion
          (expandingOddPower a k 1 ha ha1 hk le_rfl m (w t))) t) :
    let v := fun s => expandingToSobolev a k ha1 hk (w s)
    HasDerivAt (fun s => lowerSobolevInclusion (v s))
      ((-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (v t) +
        (L ^ (-2 : ℝ) * Real.exp (-t)) • lowerSobolevGenerator (v t) +
        (-Complex.I) • lowerSobolevInclusion
          (sobolevOddPower k (by change (6 : ℝ) < k; linarith) m (v t))) t := by
  intro v
  have h := ((expandingToSobolev a k ha1 hk).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hw
  change HasDerivAt (fun s => expandingToSobolev a k ha1 hk (lowerSobolevInclusion (w s)))
    (expandingToSobolev a k ha1 hk
      ((-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (w t) +
        (L ^ (-2 : ℝ) * Real.exp (-t)) • lowerSobolevGenerator (w t) +
        (-Complex.I) • lowerSobolevInclusion
          (expandingOddPower a k 1 ha ha1 hk le_rfl m (w t)))) t at h
  have hreal (c : ℝ) (f : FourierL2) :
      expandingToSobolev a k ha1 hk (c • f) = c • expandingToSobolev a k ha1 hk f :=
    (expandingToSobolev a k ha1 hk).toLinearMap.map_smul_of_tower c f
  simpa only [map_add, map_smul, hreal, expandingToSobolev_lowerInclusion,
    expandingToSobolev_lowerGenerator, expandingToSobolev_oddPower, v] using h

/-- Every constructed nonlinear Picard fixed point has the standard Sobolev strong equation. -/
theorem hasDerivAt_expandingNonlinearMild_sobolev (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (u : C(Icc (0 : ℝ) T, FourierL2)) (u₀ : FourierL2)
    (hu : u = expandingPicard a b k L T ha hk hL hT
      (expandingNonlinearReaction a k L T ha ha1 hk hL m) u₀ u)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    let v := fun s => expandingToSobolev a k ha1 hk
      (expandingPhysicalPath a k L T ha hk hL u (projIcc 0 T hT s))
    HasDerivAt (fun s => lowerSobolevInclusion (v s))
      ((-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (v t) +
        (L ^ (-2 : ℝ) * Real.exp (-t)) • lowerSobolevGenerator (v t) +
        (-Complex.I) • lowerSobolevInclusion
          (sobolevOddPower k (by change (6 : ℝ) < k; linarith) m (v t))) t := by
  exact hasDerivAt_expandingSobolev_reduced a b k L ha ha1 hk m _ t
    (hasDerivAt_expandingNonlinearMild a b k L T ha ha1 hk hL hT m u u₀ hu t ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Restoring the physical nonlinear Schrödinger equation

The normalization uses the exact relation `2 a m = 1`.  Both the amplitude
and the nonlinear coefficient are restored before changing time.
-/

namespace DefocusingNLS

theorem expandingPhysicalAmplitude_nonlinearity (a b k L s : ℝ)
    (hk : 6 < k) (hL : 0 < L) (m : ℕ) (ham : 2 * a * m = 1)
    (v : FourierL2) :
    (L ^ (-2 : ℝ) * Real.exp (-s)) • lowerSobolevInclusion
        (sobolevOddPower k hk m (expandingPhysicalAmplitude a b L s • v)) =
      expandingPhysicalAmplitude a b L s • lowerSobolevInclusion
        (sobolevOddPower k hk m v) := by
  rw [sobolevOddPower_smul_norm, map_smul, map_smul]
  have hq : (((L ^ (-2 : ℝ) * Real.exp (-s)) : ℝ) : ℂ) *
      ((‖expandingPhysicalAmplitude a b L s‖ ^ (2 * m) : ℝ) : ℂ) = 1 := by
    exact_mod_cast expandingPhysicalAmplitude_clock a b L s hL m ham
  ext n
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  calc
    _ = ((((L ^ (-2 : ℝ) * Real.exp (-s)) : ℝ) : ℂ) *
        ((‖expandingPhysicalAmplitude a b L s‖ ^ (2 * m) : ℝ) : ℂ)) *
          (expandingPhysicalAmplitude a b L s *
            lowerSobolevInclusion (sobolevOddPower k hk m v) n) := by ring
    _ = _ := by rw [hq, one_mul]

theorem hasDerivAt_expandingPhysicalAmplitude_curve (a b k L : ℝ)
    (hk : 6 < k) (hL : 0 < L) (m : ℕ) (ham : 2 * a * m = 1)
    (v : ℝ → FourierL2) (s : ℝ)
    (hv : HasDerivAt (fun t => lowerSobolevInclusion (v t))
      ((-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (v s) +
        (L ^ (-2 : ℝ) * Real.exp (-s)) • lowerSobolevGenerator (v s) +
        (-Complex.I) • lowerSobolevInclusion (sobolevOddPower k hk m (v s))) s) :
    let U := fun t => expandingPhysicalAmplitude a b L t • v t
    HasDerivAt (fun t => lowerSobolevInclusion (U t))
      ((L ^ (-2 : ℝ) * Real.exp (-s)) •
        (lowerSobolevGenerator (U s) -
          Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (U s)))) s := by
  intro U
  have h := (hasDerivAt_expandingPhysicalAmplitude a b L s).smul hv
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    exact map_smul lowerSobolevInclusion _ _
  · have hN := expandingPhysicalAmplitude_nonlinearity a b k L s hk hL m ham (v s)
    dsimp [U]
    rw [smul_sub, smul_comm (L ^ (-2 : ℝ) * Real.exp (-s)) Complex.I, hN, map_smul]
    ext n
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring

theorem hasDerivAt_expandingPhysicalEquation (a b k L : ℝ)
    (hk : 6 < k) (hL : 0 < L) (m : ℕ) (ham : 2 * a * m = 1)
    (v : ℝ → FourierL2) (t : ℝ) (ht : 0 < 1 - L ^ 2 * t)
    (hv : HasDerivAt (fun s => lowerSobolevInclusion (v s))
      ((-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (v (expandingInverseClock L t)) +
        (L ^ (-2 : ℝ) * Real.exp (-expandingInverseClock L t)) •
          lowerSobolevGenerator (v (expandingInverseClock L t)) +
        (-Complex.I) • lowerSobolevInclusion
          (sobolevOddPower k hk m (v (expandingInverseClock L t))))
      (expandingInverseClock L t)) :
    let U := fun τ => expandingPhysicalAmplitude a b L (expandingInverseClock L τ) •
      v (expandingInverseClock L τ)
    HasDerivAt (fun τ => lowerSobolevInclusion (U τ))
      (lowerSobolevGenerator (U t) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (U t))) t := by
  intro U
  have h := (hasDerivAt_expandingPhysicalAmplitude_curve a b k L hk hL m ham
    v (expandingInverseClock L t) hv).scomp t (hasDerivAt_expandingInverseClock L t ht)
  apply h.congr_deriv
  rw [smul_smul, mul_comm, expandingInverseClock_derivative_cancel L t hL ht, one_smul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong Sobolev solutions and the interaction equation -/

open Filter Topology Set MeasureTheory

namespace DefocusingNLS

/-- Differentiability in the lower Sobolev space determines each physical Fourier derivative. -/
theorem hasDerivAt_coordinate_of_lowerSobolev
    (u : ℝ → FourierL2) (g : FourierL2) (t : ℝ) (n : frequencyLattice)
    (hu : HasDerivAt (fun s => lowerSobolevInclusion (u s)) g t) :
    HasDerivAt (fun s => u s n) (((1 + ‖n‖ ^ 2 : ℝ) : ℂ) * g n) t := by
  let E := (lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n).restrictScalars ℝ
  have h := (E.hasFDerivAt.comp_hasDerivAt t hu).const_mul (((1 + ‖n‖ ^ 2 : ℝ) : ℂ))
  have hb : (((1 + ‖n‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < 1 + ‖n‖ ^ 2 by positivity))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    change u s n = (((1 + ‖n‖ ^ 2 : ℝ) : ℂ)) *
      ((((1 + ‖n‖ ^ 2)⁻¹ : ℝ) : ℂ) * u s n)
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  · rfl

/-- Every strong solution has the expected scalar Fourier differential equations. -/
theorem hasDerivAt_coordinate_schrodinger
    (k : ℝ) (hk : 6 < k) (m : ℕ) (u : ℝ → FourierL2)
    (t : ℝ) (n : frequencyLattice)
    (hu : HasDerivAt (fun s => lowerSobolevInclusion (u s))
      (lowerSobolevGenerator (u t) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (u t))) t) :
    HasDerivAt (fun s => u s n)
      (-Complex.I * ((‖n‖ ^ 2 : ℝ) : ℂ) * u t n -
        Complex.I * sobolevOddPower k hk m (u t) n) t := by
  have h := hasDerivAt_coordinate_of_lowerSobolev u _ t n hu
  apply h.congr_deriv
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lowerSobolevGenerator_apply, lowerSobolevInclusion_apply,
    Complex.ofReal_div, Complex.ofReal_inv]
  have hb : (((1 + ‖n‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < 1 + ‖n‖ ^ 2 by positivity))
  field_simp [hb]

/-- Multiplying by the inverse free phase cancels the unbounded linear term coordinatewise. -/
theorem hasDerivAt_interaction_coordinate
    (k : ℝ) (hk : 6 < k) (m : ℕ) (u : ℝ → FourierL2)
    (t : ℝ) (n : frequencyLattice)
    (hu : HasDerivAt (fun s => lowerSobolevInclusion (u s))
      (lowerSobolevGenerator (u t) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (u t))) t) :
    HasDerivAt (fun s => schrodingerFlow (-s) (u s) n)
      (((-Complex.I) • schrodingerFlow (-t) (sobolevOddPower k hk m (u t))) n) t := by
  have hp : HasDerivAt (fun s => schrodingerMultiplier (-s) n)
      (Complex.I * ((‖n‖ ^ 2 : ℝ) : ℂ) * schrodingerMultiplier (-t) n) t := by
    have h := (hasDerivAt_schrodingerMultiplier_mul n 1 (-t)).scomp t (hasDerivAt_neg t)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (Eq.symm ?_)
    · beta_reduce
      simp
    · simp only [mul_one, neg_smul, one_smul]
      ring
  have h := hp.mul (hasDerivAt_coordinate_schrodinger k hk m u t n hu)
  apply h.congr_deriv
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, schrodingerFlow_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevIntervalUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniqueness throughout a common open time interval -/

open Filter Topology Set Metric

namespace DefocusingNLS

/-- On an interval where both curves are bounded, one initial value determines the solution. -/
theorem sobolevInteractionSolution_unique_of_bounded
    (k : ℝ) (hk : 6 < k) (m : ℕ) (v w : ℝ → FourierL2)
    (a b t₀ R : ℝ) (hR : 0 ≤ R) (ht₀ : t₀ ∈ Ioo a b)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (schrodingerInteractionField k hk m t (v t)) t)
    (hw : ∀ t ∈ Ioo a b, HasDerivAt w (schrodingerInteractionField k hk m t (w t)) t)
    (hvb : ∀ t ∈ Ioo a b, ‖v t‖ ≤ R) (hwb : ∀ t ∈ Ioo a b, ‖w t‖ ≤ R)
    (heq : v t₀ = w t₀) : EqOn v w (Ioo a b) := by
  obtain ⟨A, K, hA, hK, hbound, hlip⟩ :=
    exists_schrodingerInteractionField_ball_bounds k hk m R hR
  apply ODE_solution_unique_of_mem_Ioo
    (v := schrodingerInteractionField k hk m) (s := fun _ => closedBall 0 R)
    (K := ⟨K, hK⟩) ?_ ht₀ ?_ ?_ heq
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro f hf g hg
    rw [dist_eq_norm, dist_eq_norm]
    change ‖schrodingerInteractionField k hk m t f - schrodingerInteractionField k hk m t g‖ ≤
      K * ‖f - g‖
    exact hlip t f g (by simpa using hf) (by simpa using hg)
  · intro t ht
    exact ⟨hv t ht, by simpa using hvb t ht⟩
  · intro t ht
    exact ⟨hw t ht, by simpa using hwb t ht⟩

/-- Two classical Sobolev interaction solutions agree on their entire common interval. -/
theorem sobolevInteractionSolution_unique_on_interval
    (k : ℝ) (hk : 6 < k) (m : ℕ) (v w : ℝ → FourierL2)
    (a b t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (schrodingerInteractionField k hk m t (v t)) t)
    (hw : ∀ t ∈ Ioo a b, HasDerivAt w (schrodingerInteractionField k hk m t (w t)) t)
    (heq : v t₀ = w t₀) : EqOn v w (Ioo a b) := by
  intro t ht
  let a' := (a + min t₀ t) / 2
  let b' := (b + max t₀ t) / 2
  have hamin : a < min t₀ t := lt_min ht₀.1 ht.1
  have hmaxb : max t₀ t < b := max_lt ht₀.2 ht.2
  have ha' : a < a' := by dsimp [a'] <;> linarith
  have hb' : b' < b := by dsimp [b'] <;> linarith
  have h₀ : t₀ ∈ Ioo a' b' := by
    have hm := min_le_left t₀ t
    have hM := le_max_left t₀ t
    dsimp [a', b']
    constructor <;> linarith
  have ht' : t ∈ Ioo a' b' := by
    have hm := min_le_right t₀ t
    have hM := le_max_right t₀ t
    dsimp [a', b']
    constructor <;> linarith
  have hsub : Icc a' b' ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_lt_of_le ha' hs.1, lt_of_le_of_lt hs.2 hb'⟩
  have hvc : ContinuousOn v (Icc a' b') := fun s hs =>
    (hv s (hsub hs)).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Icc a' b') := fun s hs =>
    (hw s (hsub hs)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
  let R := max (max C D) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsmall : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub
  have he := sobolevInteractionSolution_unique_of_bounded k hk m v w a' b' t₀ R hR h₀
    (fun s hs => hv s (hsmall hs)) (fun s hs => hw s (hsmall hs))
    (fun s hs => (hC s (Ioo_subset_Icc_self hs)).trans
      ((le_max_left C D).trans (le_max_left _ _)))
    (fun s hs => (hD s (Ioo_subset_Icc_self hs)).trans
      ((le_max_right C D).trans (le_max_left _ _))) heq
  exact he ht'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevDuhamelIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Bochner Duhamel identity and uniqueness of strong Sobolev solutions -/

open Filter Topology Set MeasureTheory

namespace DefocusingNLS

theorem continuousOn_physicalSchrodingerForcing (k : ℝ) (hk : 6 < k) (m : ℕ)
    (u : ℝ → FourierL2) (J : Set ℝ) (hu : ContinuousOn u J) :
    ContinuousOn (physicalSchrodingerForcing k hk m u) J := by
  have hN : ContinuousOn (fun t => sobolevOddPower k hk m (u t)) J :=
    (contDiff_sobolevOddPower k hk m).continuous.comp_continuousOn hu
  have hp : ContinuousOn (fun t : ℝ => (-t, sobolevOddPower k hk m (u t))) J :=
    (continuousOn_id.neg).prodMk hN
  exact (continuous_schrodingerFlow_uncurry.comp_continuousOn hp).const_smul (-Complex.I)

/-- Strong solutions satisfy the `H^k`-valued Duhamel identity, proved by their Fourier coordinates. -/
theorem sobolevDuhamel_identity
    (k : ℝ) (hk : 6 < k) (m : ℕ) (u : ℝ → FourierL2) (a b t₀ t : ℝ)
    (huc : ContinuousOn u (Ioo a b))
    (hu : ∀ s ∈ Ioo a b, HasDerivAt (fun r => lowerSobolevInclusion (u r))
      (lowerSobolevGenerator (u s) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (u s))) s)
    (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    inverseSchrodingerCurve u t = inverseSchrodingerCurve u t₀ +
      ∫ s in t₀..t, physicalSchrodingerForcing k hk m u s := by
  have hseg : uIcc t₀ t ⊆ Ioo a b := by
    intro s hs
    exact ⟨(lt_min ht₀.1 ht.1).trans_le hs.1, hs.2.trans_lt (max_lt ht₀.2 ht.2)⟩
  have hF := continuousOn_physicalSchrodingerForcing k hk m u (Ioo a b) huc
  have hint : IntervalIntegrable (physicalSchrodingerForcing k hk m u) volume t₀ t :=
    (hF.mono hseg).intervalIntegrable
  ext n
  let E := lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n
  have hintn : IntervalIntegrable (fun s => physicalSchrodingerForcing k hk m u s n)
      volume t₀ t := (E.continuous.comp_continuousOn (hF.mono hseg)).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := t₀) (b := t)
    (f := fun s => inverseSchrodingerCurve u s n)
    (f' := fun s => physicalSchrodingerForcing k hk m u s n)
    (fun s hs => hasDerivAt_interaction_coordinate k hk m u s n (hu s (hseg hs))) hintn
  have hE : (∫ s in t₀..t, physicalSchrodingerForcing k hk m u s) n =
      ∫ s in t₀..t, physicalSchrodingerForcing k hk m u s n :=
    (E.intervalIntegral_comp_comm hint).symm
  change inverseSchrodingerCurve u t n = inverseSchrodingerCurve u t₀ n +
    (∫ s in t₀..t, physicalSchrodingerForcing k hk m u s) n
  rw [hE, he]
  abel

/-- A strong Sobolev solution becomes a classical `H^k` interaction solution. -/
theorem hasDerivAt_inverseSchrodingerCurve
    (k : ℝ) (hk : 6 < k) (m : ℕ) (u : ℝ → FourierL2) (a b t : ℝ)
    (huc : ContinuousOn u (Ioo a b))
    (hu : ∀ s ∈ Ioo a b, HasDerivAt (fun r => lowerSobolevInclusion (u r))
      (lowerSobolevGenerator (u s) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (u s))) s)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (inverseSchrodingerCurve u)
      (schrodingerInteractionField k hk m t (inverseSchrodingerCurve u t)) t := by
  have hF := continuousOn_physicalSchrodingerForcing k hk m u (Ioo a b) huc
  have hFt : ContinuousAt (physicalSchrodingerForcing k hk m u) t :=
    (hF t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hint : IntervalIntegrable (physicalSchrodingerForcing k hk m u) volume t t := by simp
  have hd := (intervalIntegral.integral_hasDerivAt_right hint
    (hF.stronglyMeasurableAtFilter isOpen_Ioo t ht) hFt).const_add (inverseSchrodingerCurve u t)
  have he : inverseSchrodingerCurve u =ᶠ[𝓝 t]
      (fun s => inverseSchrodingerCurve u t + ∫ r in t..s, physicalSchrodingerForcing k hk m u r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact sobolevDuhamel_identity k hk m u a b t s huc hu ht hs
  have hf : schrodingerInteractionField k hk m t (inverseSchrodingerCurve u t) =
      physicalSchrodingerForcing k hk m u t := by
    unfold schrodingerInteractionField inverseSchrodingerCurve physicalSchrodingerForcing
    rw [← schrodingerFlow_add]
    simp
  rw [hf]
  exact hd.congr_of_eventuallyEq he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevForwardDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Duhamel at the initial endpoint of a forward strong solution

Continuity at time zero and the strong equation on positive times suffice;
no two-sided derivative at the initial endpoint is assumed.
-/

open Filter Topology Set MeasureTheory

namespace DefocusingNLS

theorem continuousOn_inverseSchrodingerCurve (u : ℝ → FourierL2) (J : Set ℝ)
    (hu : ContinuousOn u J) : ContinuousOn (inverseSchrodingerCurve u) J := by
  intro t ht
  have hp : ContinuousWithinAt (fun s : ℝ => (-s, u s)) J t :=
    (continuousWithinAt_id : ContinuousWithinAt (id : ℝ → ℝ) J t).neg.prodMk (hu t ht)
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun s : ℝ => (-s, u s))
    (g := fun p : ℝ × FourierL2 => schrodingerFlow p.1 p.2)
    (continuous_schrodingerFlow_uncurry.continuousAt (x := (-t, u t))) hp

theorem sobolevForwardDuhamel_identity
    (k : ℝ) (hk : 6 < k) (m : ℕ) (u : ℝ → FourierL2) (T t : ℝ)
    (huc : ContinuousOn u (Icc 0 T))
    (hu : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => lowerSobolevInclusion (u r))
      (lowerSobolevGenerator (u s) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (u s))) s)
    (ht : t ∈ Icc 0 T) :
    inverseSchrodingerCurve u t = inverseSchrodingerCurve u 0 +
      ∫ s in (0 : ℝ)..t, physicalSchrodingerForcing k hk m u s := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hF := continuousOn_physicalSchrodingerForcing k hk m u (Icc 0 T) huc
  have hint : IntervalIntegrable (physicalSchrodingerForcing k hk m u) volume 0 t :=
    (hF.mono hsub).intervalIntegrable_of_Icc ht.1
  ext n
  let E := lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n
  have hintn : IntervalIntegrable (fun s => physicalSchrodingerForcing k hk m u s n)
      volume 0 t := (E.continuous.comp_continuousOn (hF.mono hsub)).intervalIntegrable_of_Icc ht.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => inverseSchrodingerCurve u s n)
    (f' := fun s => physicalSchrodingerForcing k hk m u s n) ht.1
    (E.continuous.comp_continuousOn ((continuousOn_inverseSchrodingerCurve u _ huc).mono hsub))
    (fun s hs => hasDerivAt_interaction_coordinate k hk m u s n
      (hu s ⟨hs.1, hs.2.trans_le ht.2⟩)) hintn
  have hE : (∫ s in (0 : ℝ)..t, physicalSchrodingerForcing k hk m u s) n =
      ∫ s in (0 : ℝ)..t, physicalSchrodingerForcing k hk m u s n :=
    (E.intervalIntegral_comp_comm hint).symm
  change inverseSchrodingerCurve u t n = inverseSchrodingerCurve u 0 n +
    (∫ s in (0 : ℝ)..t, physicalSchrodingerForcing k hk m u s) n
  rw [hE, he]
  abel

theorem hasDerivWithinAt_inverseSchrodingerCurve_zero
    (k : ℝ) (hk : 6 < k) (m : ℕ) (u : ℝ → FourierL2) (T : ℝ) (hT : 0 < T)
    (huc : ContinuousOn u (Icc 0 T))
    (hu : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => lowerSobolevInclusion (u r))
      (lowerSobolevGenerator (u s) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (u s))) s) :
    HasDerivWithinAt (inverseSchrodingerCurve u)
      (schrodingerInteractionField k hk m 0 (inverseSchrodingerCurve u 0)) (Ici 0) 0 := by
  let F := physicalSchrodingerForcing k hk m u
  have hF : ContinuousOn F (Icc 0 T) :=
    continuousOn_physicalSchrodingerForcing k hk m u (Icc 0 T) huc
  let G := fun s : ℝ => F (projIcc 0 T hT.le s)
  have hG : Continuous G := hF.domRestrict.comp continuous_projIcc
  let V := fun s => inverseSchrodingerCurve u 0 + ∫ r in (0 : ℝ)..s, G r
  have hV : HasDerivAt V (G 0) 0 :=
    (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 0)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt).const_add _
  have hEq (s : ℝ) (hs : s ∈ Icc 0 T) : inverseSchrodingerCurve u s = V s := by
    rw [sobolevForwardDuhamel_identity k hk m u T s huc hu hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Icc 0 T := by
      have hr0 : r ∈ Icc 0 s := by simpa only [uIcc_of_le hs.1] using hr
      exact ⟨hr0.1, hr0.2.trans hs.2⟩
    simp only [G, F, projIcc_of_mem _ hr']
  have he : inverseSchrodingerCurve u =ᶠ[𝓝[Ici 0] 0] V := by
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (Iio_mem_nhds hT) : Iio T ∈ 𝓝[Ici 0] (0 : ℝ))] with s hs hst
    exact hEq s ⟨hs, hst.le⟩
  have hd := hV.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he (show (0 : ℝ) ∈ Ici 0 by simp)
  convert hd using 1
  all_goals try with_reducible_and_instances rfl
  simp [G, F, inverseSchrodingerCurve, physicalSchrodingerForcing, schrodingerInteractionField]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_MaximalSobolevFlow
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The maximal Sobolev interaction solution

Local solutions through the same initial datum agree on overlapping time
intervals. Their union therefore defines one classical solution on an open,
connected domain, containing every other solution interval through that datum.
-/

open Filter Topology Set

namespace DefocusingNLS

theorem sobolevInteractionPatch_nonempty (k : ℝ) (hk : 6 < k) (m : ℕ) (f₀ : FourierL2) :
    Nonempty (SobolevInteractionPatch k hk m f₀) := by
  obtain ⟨T, hT, v, hv₀, hv⟩ := exists_sobolevInteractionSolution k hk m f₀
  exact ⟨⟨-T, T, by linarith, hT, v, hv₀, hv⟩⟩

/-- Any two local patches agree wherever their intervals overlap. -/
theorem SobolevInteractionPatch.eqOn_overlap
    {k : ℝ} {hk : 6 < k} {m : ℕ} {f₀ : FourierL2}
    (P Q : SobolevInteractionPatch k hk m f₀) :
    EqOn P.curve Q.curve (Ioo (max P.left Q.left) (min P.right Q.right)) := by
  apply sobolevInteractionSolution_unique_on_interval k hk m P.curve Q.curve
    (max P.left Q.left) (min P.right Q.right) 0
    ⟨max_lt P.left_neg Q.left_neg, lt_min P.right_pos Q.right_pos⟩
  · intro t ht
    exact P.solves t ⟨lt_of_le_of_lt (le_max_left _ _) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  · intro t ht
    exact Q.solves t ⟨lt_of_le_of_lt (le_max_right _ _) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  · exact P.initial.trans Q.initial.symm

/-- The maximal solution agrees with each of its classical patches. -/
theorem maximalSobolevInteractionFlow_eq_patch
    {k : ℝ} {hk : 6 < k} {m : ℕ} {f₀ : FourierL2}
    (P : SobolevInteractionPatch k hk m f₀) {t : ℝ} (ht : t ∈ Ioo P.left P.right) :
    maximalSobolevInteractionFlow k hk m f₀ t = P.curve t := by
  have hdom : t ∈ maximalSobolevInteractionDomain k hk m f₀ := mem_iUnion.mpr ⟨P, ht⟩
  rw [maximalSobolevInteractionFlow, dite_eq_left hdom]
  let Q := Classical.choose (mem_iUnion.mp hdom)
  have hQ : t ∈ Ioo Q.left Q.right := Classical.choose_spec (mem_iUnion.mp hdom)
  exact Q.eqOn_overlap P ⟨max_lt hQ.1 ht.1, lt_min hQ.2 ht.2⟩

theorem isOpen_maximalSobolevInteractionDomain (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) : IsOpen (maximalSobolevInteractionDomain k hk m f₀) :=
  isOpen_iUnion (fun _ => isOpen_Ioo)

theorem zero_mem_maximalSobolevInteractionDomain (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) : 0 ∈ maximalSobolevInteractionDomain k hk m f₀ := by
  obtain ⟨P⟩ := sobolevInteractionPatch_nonempty k hk m f₀
  exact mem_iUnion.mpr ⟨P, P.left_neg, P.right_pos⟩

theorem isPreconnected_maximalSobolevInteractionDomain (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) : IsPreconnected (maximalSobolevInteractionDomain k hk m f₀) := by
  apply isPreconnected_iUnion
  · refine ⟨0, mem_iInter.mpr (fun P => ?_)⟩
    exact ⟨P.left_neg, P.right_pos⟩
  · intro P
    exact isPreconnected_Ioo

@[simp] theorem maximalSobolevInteractionFlow_initial (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) : maximalSobolevInteractionFlow k hk m f₀ 0 = f₀ := by
  obtain ⟨P⟩ := sobolevInteractionPatch_nonempty k hk m f₀
  rw [maximalSobolevInteractionFlow_eq_patch P ⟨P.left_neg, P.right_pos⟩, P.initial]

/-- The union is a classical solution at every point of its maximal open domain. -/
theorem hasDerivAt_maximalSobolevInteractionFlow (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) {t : ℝ} (ht : t ∈ maximalSobolevInteractionDomain k hk m f₀) :
    HasDerivAt (maximalSobolevInteractionFlow k hk m f₀)
      (schrodingerInteractionField k hk m t (maximalSobolevInteractionFlow k hk m f₀ t)) t := by
  obtain ⟨P, hP⟩ := mem_iUnion.mp ht
  have he : maximalSobolevInteractionFlow k hk m f₀ =ᶠ[𝓝 t] P.curve := by
    filter_upwards [isOpen_Ioo.mem_nhds hP] with s hs
    exact maximalSobolevInteractionFlow_eq_patch P hs
  rw [maximalSobolevInteractionFlow_eq_patch P hP]
  exact (P.solves t hP).congr_of_eventuallyEq he

/-- Every solution interval through the datum is contained in this domain. -/
theorem SobolevInteractionPatch.subset_maximalDomain
    {k : ℝ} {hk : 6 < k} {m : ℕ} {f₀ : FourierL2}
    (P : SobolevInteractionPatch k hk m f₀) :
    Ioo P.left P.right ⊆ maximalSobolevInteractionDomain k hk m f₀ := by
  intro t ht
  exact mem_iUnion.mpr ⟨P, ht⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_MaximalSobolevEndpoint
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite endpoints of the maximal Sobolev solution -/

open Filter Topology Set

namespace DefocusingNLS

@[simp] theorem maximalSobolevSchrodingerFlow_initial (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) : maximalSobolevSchrodingerFlow k hk m f₀ 0 = f₀ := by
  simp [maximalSobolevSchrodingerFlow]

theorem hasDerivAt_maximalSobolevSchrodingerFlow (k : ℝ) (hk : 6 < k) (m : ℕ)
    (f₀ : FourierL2) {t : ℝ} (ht : t ∈ maximalSobolevInteractionDomain k hk m f₀) :
    HasDerivAt (fun s => lowerSobolevInclusion (maximalSobolevSchrodingerFlow k hk m f₀ s))
      (lowerSobolevGenerator (maximalSobolevSchrodingerFlow k hk m f₀ t) -
        Complex.I • lowerSobolevInclusion
          (sobolevOddPower k hk m (maximalSobolevSchrodingerFlow k hk m f₀ t))) t := by
  exact hasDerivAt_of_schrodingerInteraction k hk m _ t
    (hasDerivAt_maximalSobolevInteractionFlow k hk m f₀ ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_MaximalStrongSolution
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Maximality among strong Sobolev Schrödinger solutions -/

open Filter Topology Set

namespace DefocusingNLS

theorem continuousOn_maximalSobolevSchrodingerFlow
    (k : ℝ) (hk : 6 < k) (m : ℕ) (f₀ : FourierL2) :
    ContinuousOn (maximalSobolevSchrodingerFlow k hk m f₀)
      (maximalSobolevInteractionDomain k hk m f₀) := by
  apply continuousOn_schrodingerFlow_curve
  intro t ht
  exact (hasDerivAt_maximalSobolevInteractionFlow k hk m f₀ ht).continuousAt.continuousWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevForwardMaximal
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Forward strong solutions are restrictions of the maximal flow

The local backward branch is glued using the right derivative provided by
the endpoint Duhamel identity.  The forward input needs no derivative at zero.
-/

open Filter Topology Set

namespace DefocusingNLS

theorem forwardStrongSobolevSolution_restricts_maximal
    (k : ℝ) (hk : 6 < k) (m : ℕ) (u : ℝ → FourierL2) (T : ℝ) (hT : 0 < T)
    (huc : ContinuousOn u (Icc 0 T))
    (hu : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => lowerSobolevInclusion (u s))
      (lowerSobolevGenerator (u t) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k hk m (u t))) t) :
    Ico 0 T ⊆ maximalSobolevInteractionDomain k hk m (u 0) ∧
      EqOn u (maximalSobolevSchrodingerFlow k hk m (u 0)) (Ico 0 T) := by
  obtain ⟨P⟩ := sobolevInteractionPatch_nonempty k hk m (u 0)
  let v := inverseSchrodingerCurve u
  let w := fun t => if t ≤ 0 then P.curve t else v t
  have hv0 : v 0 = u 0 := by simp [v, inverseSchrodingerCurve]
  have hw0 : w 0 = u 0 := by simp [w, P.initial]
  have hright := hasDerivWithinAt_inverseSchrodingerCurve_zero k hk m u T hT huc hu
  change HasDerivWithinAt v (schrodingerInteractionField k hk m 0 (v 0)) (Ici 0) 0 at hright
  have hwleft : HasDerivWithinAt w
      (schrodingerInteractionField k hk m 0 (u 0)) (Iic 0) 0 := by
    have h := (P.solves 0 ⟨P.left_neg, P.right_pos⟩).hasDerivWithinAt (s := Iic 0)
    rw [P.initial] at h
    apply h.congr_of_mem
    · intro t ht
      change t ≤ 0 at ht
      simp only [w, ite_eq_left ht]
    · simp
  have hwright : HasDerivWithinAt w
      (schrodingerInteractionField k hk m 0 (u 0)) (Ici 0) 0 := by
    rw [hv0] at hright
    apply hright.congr_of_mem
    · intro t ht
      by_cases ht0 : t ≤ 0
      · have he : t = 0 := le_antisymm ht0 ht
        subst t
        simp [w, P.initial, hv0]
      · simp only [w, ite_eq_right ht0]
    · simp
  have hwd0 : HasDerivAt w (schrodingerInteractionField k hk m 0 (u 0)) 0 := by
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hwleft.union hwright
  have hwd : ∀ t ∈ Ioo P.left T, HasDerivAt w
      (schrodingerInteractionField k hk m t (w t)) t := by
    intro t ht
    rcases lt_trichotomy t 0 with hneg | heq | hpos
    · have he : w =ᶠ[𝓝 t] P.curve := by
        filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
        change s < 0 at hs
        simp only [w, ite_eq_left hs.le]
      rw [show w t = P.curve t by simp only [w, ite_eq_left hneg.le]]
      exact (P.solves t ⟨ht.1, hneg.trans P.right_pos⟩).congr_of_eventuallyEq he
    · subst t
      simpa only [hw0] using hwd0
    · have he : w =ᶠ[𝓝 t] v := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
        change 0 < s at hs
        simp only [w, ite_eq_right (not_le_of_gt hs)]
      rw [show w t = v t by simp only [w, ite_eq_right (not_le_of_gt hpos)]]
      exact (hasDerivAt_inverseSchrodingerCurve k hk m u 0 T t
        (huc.mono Ioo_subset_Icc_self) hu ⟨hpos, ht.2⟩).congr_of_eventuallyEq he
  let Q : SobolevInteractionPatch k hk m (u 0) :=
    { left := P.left
      right := T
      left_neg := P.left_neg
      right_pos := hT
      curve := w
      initial := hw0
      solves := hwd }
  refine ⟨fun t ht => Q.subset_maximalDomain ⟨P.left_neg.trans_le ht.1, ht.2⟩, ?_⟩
  intro t ht
  change u t = schrodingerFlow t (maximalSobolevInteractionFlow k hk m (u 0) t)
  rw [maximalSobolevInteractionFlow_eq_patch Q ⟨P.left_neg.trans_le ht.1, ht.2⟩]
  have hwv : w t = v t := by
    by_cases ht0 : t ≤ 0
    · have he : t = 0 := le_antisymm ht0 ht.1
      subst t
      simp [w, P.initial, hv0]
    · simp only [w, ite_eq_right ht0]
  change u t = schrodingerFlow t (w t)
  rw [hwv]
  simp [v, inverseSchrodingerCurve, ← schrodingerFlow_add]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalTrajectory
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The constructed moving-scale solution belongs to the maximal physical flow -/

open Set Filter Topology

namespace DefocusingNLS

theorem expandingInverseClock_mem_Ioo (L S t : ℝ) (hL : 0 < L)
    (ht : t ∈ Ioo 0 (expandingFreeTime L S)) : expandingInverseClock L t ∈ Ioo 0 S := by
  have hd := expanding_clock_denominator_pos L S t hL ht.2.le
  have he := expandingFreeTime_inverseClock L t hL hd
  have hm := strictMono_expandingFreeTime L hL
  constructor
  · apply hm.lt_iff_lt.mp
    rw [he]
    simpa only [expandingFreeTime, neg_zero, Real.exp_zero, sub_self, mul_zero] using ht.1
  · apply hm.lt_iff_lt.mp
    simpa only [he] using ht.2

theorem expandingSchrodingerTrajectory_zero (a b k L S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hS : 0 ≤ S)
    (u : C(Icc (0 : ℝ) S, FourierL2)) :
    expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS u 0 =
      ((L ^ (2 * a) : ℝ) : ℂ) • expandingToSobolev a k ha1 hk
        (expandingInverseTransfer a k L ha hk hL (u ⟨0, le_rfl, hS⟩)) := by
  simp [expandingSchrodingerTrajectory, expandingInverseClock, expandingPhysicalAmplitude,
    expandingFreeAmplitude, expandingPhysicalPath, expandingRadius]

theorem continuousOn_expandingSchrodingerTrajectory (a b k L S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hS : 0 ≤ S)
    (u : C(Icc (0 : ℝ) S, FourierL2)) :
    ContinuousOn (expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS u)
      (Icc 0 (expandingFreeTime L S)) := by
  have hLp : 0 < L := by linarith
  have hc : ContinuousOn (expandingInverseClock L) (Icc 0 (expandingFreeTime L S)) := by
    have hb : Continuous (fun t : ℝ => 1 - L ^ 2 * t) := by fun_prop
    exact (hb.continuousOn.log (fun t ht =>
      (expanding_clock_denominator_pos L S t hLp ht.2).ne')).neg
  have hA : Continuous (expandingPhysicalAmplitude a b L) :=
    continuous_iff_continuousAt.mpr (fun s =>
      (hasDerivAt_expandingPhysicalAmplitude a b L s).continuousAt)
  have hV : Continuous (fun s => expandingToSobolev a k ha1 hk
      (expandingPhysicalPath a k L S ha hk hL u (projIcc 0 S hS s))) :=
    (expandingToSobolev a k ha1 hk).continuous.comp
      ((expandingPhysicalPath a k L S ha hk hL u).continuous.comp continuous_projIcc)
  exact (hA.comp_continuousOn hc).smul (hV.comp_continuousOn hc)

theorem hasDerivAt_expandingSchrodingerTrajectory (a b k L S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hS : 0 ≤ S)
    (m : ℕ) (ham : 2 * a * m = 1)
    (u : C(Icc (0 : ℝ) S, FourierL2)) (u₀ : FourierL2)
    (hu : u = expandingPicard a b k L S ha hk hL hS
      (expandingNonlinearReaction a k L S ha ha1 hk hL m) u₀ u)
    (t : ℝ) (ht : t ∈ Ioo 0 (expandingFreeTime L S)) :
    HasDerivAt (fun s => lowerSobolevInclusion
      (expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS u s))
      (lowerSobolevGenerator (expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS u t) -
        Complex.I • lowerSobolevInclusion (sobolevOddPower k (by change (6 : ℝ) < k; linarith) m
          (expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS u t))) t := by
  have hLp : 0 < L := by linarith
  have hs := expandingInverseClock_mem_Ioo L S t hLp ht
  let v : ℝ → FourierL2 := fun s => expandingToSobolev a k ha1 hk
    (expandingPhysicalPath a k L S ha hk hL u (projIcc 0 S hS s))
  have hv := hasDerivAt_expandingNonlinearMild_sobolev a b k L S ha ha1 hk hL hS m u u₀ hu
    (expandingInverseClock L t) hs
  change HasDerivAt (fun s => lowerSobolevInclusion (v s))
    ((-(a : ℂ) + Complex.I * b) • lowerSobolevInclusion (v (expandingInverseClock L t)) +
      (L ^ (-2 : ℝ) * Real.exp (-expandingInverseClock L t)) •
        lowerSobolevGenerator (v (expandingInverseClock L t)) +
      (-Complex.I) • lowerSobolevInclusion
        (sobolevOddPower k (by change (6 : ℝ) < k; linarith) m (v (expandingInverseClock L t))))
    (expandingInverseClock L t) at hv
  have h := hasDerivAt_expandingPhysicalEquation a b k L (by linarith) hLp m ham v t
    (expanding_clock_denominator_pos L S t hLp ht.2.le)
    hv
  exact h

/-- The actual Picard trajectory, after exact time/amplitude/weight conversion,
is the unique maximal Sobolev Schrödinger solution on its forward slab. -/
theorem expandingSchrodingerTrajectory_eq_maximal (a b k L S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hS : 0 < S)
    (m : ℕ) (ham : 2 * a * m = 1)
    (u : C(Icc (0 : ℝ) S, FourierL2)) (u₀ : FourierL2)
    (hu : u = expandingPicard a b k L S ha hk hL hS.le
      (expandingNonlinearReaction a k L S ha ha1 hk hL m) u₀ u) :
    let U := expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS.le u
    Ico 0 (expandingFreeTime L S) ⊆ maximalSobolevInteractionDomain k (by linarith) m (U 0) ∧
      EqOn U (maximalSobolevSchrodingerFlow k (by linarith) m (U 0))
        (Ico 0 (expandingFreeTime L S)) := by
  intro U
  have htime : 0 < expandingFreeTime L S := by
    have h := strictMono_expandingFreeTime L (by linarith) hS
    simpa only [expandingFreeTime, neg_zero, Real.exp_zero, sub_self, mul_zero] using h
  exact forwardStrongSobolevSolution_restricts_maximal k (by linarith) m U _ htime
    (continuousOn_expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS.le u)
    (fun t ht => hasDerivAt_expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS.le
      m ham u u₀ hu t ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationFunction
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual continuous periodization in twelve dimensions

Schwartz decay gives local normal convergence of lattice translates.  The
resulting function descends to the genuine product torus.
-/

open Set Filter Topology TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem frequencyCoordinatesEquiv_apply (n : frequencyLattice) :
    frequencyCoordinatesEquiv n = frequencyCoordinates n := rfl

theorem summable_norm_schwartz_lattice (K : 𝓢(E, ℂ)) (x : E) :
    Summable (fun n : frequencyLattice => ‖K (x + n)‖) := by
  let S : Compacts E := ⟨{x}, isCompact_singleton⟩
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_schwartzLatticeTranslate_restrict K S)
  intro n
  exact ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, rfl⟩

theorem schwartzPeriodizedTorus_projection (K : 𝓢(E, ℂ)) (x : E) :
    schwartzPeriodizedTorus K (unitTorusProjection x) = schwartzPeriodization K x := by
  apply schwartzPeriodization_eq_of_projection_eq
  exact Function.rightInverse_surjInv unitTorusProjection_isOpenQuotientMap.surjective _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integration of the genuine lattice periodization

The fundamental-cell integral of a periodized Schwartz function, twisted by
a periodic unit-modulus character, is its whole-space integral.
-/

open Set MeasureTheory TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem frequencyCell_isAddFundamentalDomain :
    IsAddFundamentalDomain frequencyLattice frequencyCell (volume : Measure E) := by
  exact ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis volume

theorem frequencyCell_isBounded : Bornology.IsBounded frequencyCell :=
  ZSpan.fundamentalDomain_isBounded _

theorem frequencyCell_volume_lt_top : volume frequencyCell < ⊤ :=
  (measure_mono subset_closure).trans_lt frequencyCell_isBounded.isCompact_closure.measure_lt_top

theorem schwartzPeriodization_twisted_integral (K : 𝓢(E, ℂ)) (e : C(E, ℂ))
    (he : ∀ x, ‖e x‖ = 1)
    (hperiod : ∀ (x : E) (n : frequencyLattice), e (x + n) = e x) :
    (∫ x in frequencyCell, e x * schwartzPeriodization K x) = ∫ x, e x * K x := by
  let S : Compacts E := ⟨closure frequencyCell, frequencyCell_isBounded.isCompact_closure⟩
  have hI (n : frequencyLattice) :
      IntegrableOn (fun x : E => e x * K (x + n)) frequencyCell := by
    have hc : Continuous (fun x : E => e x * K (x + n)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact S.isCompact).mono_set subset_closure
  have hnorm (n : frequencyLattice) (x : E) : ‖e x * K (x + n)‖ = ‖K (x + n)‖ := by
    rw [norm_mul, he, one_mul]
  have hsum : Summable (fun n : frequencyLattice =>
      ∫ x in frequencyCell, ‖e x * K (x + n)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((summable_schwartzLatticeTranslate_restrict K S).mul_right (volume.real frequencyCell))
    intro n
    rw [← Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply norm_setIntegral_le_of_norm_le_const frequencyCell_volume_lt_top
    intro x hx
    rw [norm_norm, hnorm]
    exact ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, subset_closure hx⟩
  have hwhole : Integrable (fun x : E => e x * K x) := by
    apply K.integrable.bdd_mul e.continuous.aestronglyMeasurable
    filter_upwards [] with x
    exact (he x).le
  calc
    _ = ∫ x in frequencyCell, ∑' n : frequencyLattice, e x * K (x + n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [schwartzPeriodization_apply, tsum_mul_left]
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e x * K (x + n) :=
      (integral_tsum_of_summable_integral_norm hI hsum).symm
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e ((n : E) + x) * K ((n : E) + x) := by
      apply tsum_congr
      intro n
      apply integral_congr_ae
      filter_upwards [] with x
      rw [add_comm (n : E) x, hperiod]
    _ = _ := (frequencyCell_isAddFundamentalDomain.integral_eq_tsum'' _ hwhole).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPoissonSummation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.maximalSobolevInteractionFlow_initial _root_.OAI.DefocusingNLS.maximalSobolevSchrodingerFlow_initial _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Poisson summation for the actual twelve-dimensional Fourier lattice

The periodic function is the locally normally convergent sum of Schwartz
translates.  Computing its Fourier coefficients on a fundamental cell and
using the existing multivariate Fourier basis identifies its Fourier series.
-/

open Set MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local instance] OAI.DefocusingNLS.instMeasureSpaceUnitAddCircle_solutions
theorem unitTorus_integral_eq_frequencyCell (f : UnitAddTorus (Fin 12) → ℂ) :
    (∫ x : UnitAddTorus (Fin 12), f x) =
      ∫ x in frequencyCell, f (unitTorusProjection x) := by
  let A : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)
  let B : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1)
  have hB : B = {x : Fin 12 → ℝ | ∀ i, x i ∈ Ioc 0 1} := by
    ext x
    simp [B]
  have hAB : A =ᵐ[volume] B := by
    exact Measure.ae_eq_set_pi (fun _ _ => Ico_ae_eq_Ioc)
  have hcell : (WithLp.ofLp : E → Fin 12 → ℝ) ⁻¹' A = frequencyCell := by
    ext x
    simp only [A, frequencyCell, ZSpan.mem_fundamentalDomain, Set.mem_preimage,
      Set.mem_pi, Set.mem_univ, forall_const,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  calc
    _ = ∫ x in B, f (fun j => (x j : UnitAddCircle)) := by
      rw [hB]
      simpa only [zero_add] using!
        UnitAddTorus.integral_preimage f (fun _ => 0)
    _ = ∫ x in A, f (fun j => (x j : UnitAddCircle)) := setIntegral_congr_set hAB.symm
    _ = _ := by
      have h := (PiLp.volume_preserving_ofLp (Fin 12)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 12 → ℝ)).symm.measurableEmbedding
        (fun x : Fin 12 → ℝ => f (fun j => (x j : UnitAddCircle))) A
      simpa only [hcell, unitTorusProjection] using! h.symm

theorem integerFourierCharacter_norm (n : frequencyLattice) (x : E) :
    ‖integerFourierCharacter n x‖ = 1 := by
  simp [integerFourierCharacter, UnitAddTorus.mFourier, norm_prod, fourier_apply,
    Circle.norm_coe]

theorem unitTorusProjection_add_lattice (x : E) (n : frequencyLattice) :
    unitTorusProjection (x + n) = unitTorusProjection x := by
  funext j
  change ((x j + (n : E) j : ℝ) : UnitAddCircle) = (x j : UnitAddCircle)
  rw [AddCircle.coe_add, add_eq_left]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨frequencyCoordinates n j, ?_⟩
  simpa only [zsmul_eq_mul, mul_one] using frequencyCoordinates_coe n j

theorem integerFourierCharacter_periodic (m n : frequencyLattice) (x : E) :
    integerFourierCharacter m (x + n) = integerFourierCharacter m x := by
  change UnitAddTorus.mFourier _ (unitTorusProjection (x + n)) = _
  rw [unitTorusProjection_add_lattice]
  rfl

theorem integerFourierCharacter_exp (n : frequencyLattice) (x : E) :
    integerFourierCharacter n x =
      Complex.exp (((2 * Real.pi * ⟪x, (n : E)⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [integerFourierCharacter, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    UnitAddTorus.mFourier, unitTorusProjection, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, Real.inner_apply, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← frequencyCoordinates_coe n j]
  push_cast
  ring

theorem schwartzPeriodizedTorus_fourierCoeff (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n) =
      𝓕 (K : E → ℂ) (n : E) := by
  have hneg : -frequencyCoordinates n = frequencyCoordinates (-n) := by
    funext j
    exact (frequencyCoordinates_neg n j).symm
  unfold UnitAddTorus.mFourierCoeff
  rw [unitTorus_integral_eq_frequencyCell]
  simp only [schwartzPeriodizedTorus_projection, smul_eq_mul, hneg]
  change (∫ x in frequencyCell, integerFourierCharacter (-n) x * schwartzPeriodization K x) = _
  rw [schwartzPeriodization_twisted_integral K (integerFourierCharacter (-n))
    (integerFourierCharacter_norm (-n)) (fun x m => integerFourierCharacter_periodic (-n) m x)]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integerFourierCharacter_exp]
  simp only [Submodule.coe_neg, inner_neg_right, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem schwartz_poisson_summation (K : 𝓢(E, ℂ)) (x : E) :
    (∑' n : frequencyLattice, K (x + n)) =
      ∑' n : frequencyLattice, 𝓕 (K : E → ℂ) (n : E) * integerFourierCharacter n x := by
  have hS : Summable (fun n : frequencyLattice => 𝓕 (K : E → ℂ) (n : E)) := by
    apply Summable.of_norm
    simpa only [zero_add, SchwartzMap.fourier_coe] using!
      summable_norm_schwartz_lattice (𝓕 K) (0 : E)
  have hc : Summable (UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K)) := by
    apply frequencyCoordinatesEquiv.toEquiv.summable_iff.mp
    change Summable (fun n : frequencyLattice =>
      UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n))
    simpa only [frequencyCoordinatesEquiv_apply, schwartzPeriodizedTorus_fourierCoeff] using hS
  have ht := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hc (unitTorusProjection x)
  have heq := (frequencyCoordinatesEquiv.toEquiv.hasSum_iff).mpr ht
  change HasSum (fun n : frequencyLattice =>
    UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n) *
      UnitAddTorus.mFourier (frequencyCoordinates n) (unitTorusProjection x)) _ at heq
  simp only [schwartzPeriodizedTorus_fourierCoeff] at heq
  rw [schwartzPeriodizedTorus_projection, schwartzPeriodization_apply] at heq
  exact heq.tsum_eq.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzTorusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.maximalSobolevInteractionFlow_initial _root_.OAI.DefocusingNLS.maximalSobolevSchrodingerFlow_initial _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz Fourier sampling in the exact expanding-torus space

The sampled coefficients carry the physical volume factor `(2πL)⁻¹²`.
Their exact `Y_L` vectors have norms bounded independently of `L ≥ 1`.
-/

open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzTorusSample_coefficient (a k L : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (hL : 1 ≤ L) (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (schwartzTorusSample a k L ha1 hk hL K) n =
      schwartzLatticeCoefficient L K n := by
  change (((expandingSobolevWeight a k L n)⁻¹ : ℝ) : ℂ) *
      ((expandingSobolevWeight a k L n : ℂ) * schwartzLatticeCoefficient L K n) = _
  rw [← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (expandingSobolevWeight_pos a k L hL n).ne']
  simp

theorem schwartzTorusSample_function (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (K : 𝓢(E, ℂ)) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (schwartzTorusSample a k L ha1 hk hL K) x =
      ∑' n, schwartzLatticeCoefficient L K n * torusCharacter n x := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  simp only [schwartzTorusSample_coefficient]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPhysicalSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousSchwartzEmbedding_apply _root_.OAI.DefocusingNLS.maximalSobolevInteractionFlow_initial _root_.OAI.DefocusingNLS.maximalSobolevSchrodingerFlow_initial _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.radianFourierCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical function of the uniformly bounded sampled vector

With the exact radian Fourier normalization, the sampled `Y_L` vector is
the periodization of the original physical Schwartz function at period `2πL`.
-/

open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem periodizationRescale_apply (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ)) (x : E) :
    periodizationRescale L hL ψ x = ψ ((2 * Real.pi * L) • x) := by
  simp [periodizationRescale]

theorem fourier_periodizationRescale (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ))
    (n : frequencyLattice) :
    𝓕 (periodizationRescale L hL ψ : E → ℂ) (n : E) =
      schwartzLatticeCoefficient L (radianFourierKernel ψ) n := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd : 0 < 2 * Real.pi * L := by positivity
  have hstd (f : E → ℂ) : radianFourierIntegral f ((2 * Real.pi) • (n : E)) =
      𝓕 f (n : E) := by
    rw [radianFourierIntegral_eq_fourier, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [← hstd]
  have hfun : (periodizationRescale L hL ψ : E → ℂ) =
      fun x => ψ (((2 * Real.pi * L)⁻¹)⁻¹ • x) := by
    funext x
    rw [periodizationRescale_apply, inv_inv]
  rw [hfun, radianFourier_dilation (2 * Real.pi * L)⁻¹ (inv_pos.mpr hd)]
  have harg : (2 * Real.pi * L)⁻¹ • ((2 * Real.pi) • (n : E)) = L⁻¹ • (n : E) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [harg, inv_pow]
  simp only [schwartzLatticeCoefficient, radianFourierKernel_apply, Complex.real_smul]

theorem integerFourierCharacter_rescale (L : ℝ) (_hL : 0 < L)
    (n : frequencyLattice) (y : E) :
    integerFourierCharacter n ((2 * Real.pi * L)⁻¹ • y) =
      spatialFourierCharacter n (L⁻¹ • y) := by
  rw [integerFourierCharacter_exp]
  unfold spatialFourierCharacter
  simp only [real_inner_smul_left]
  congr 1
  push_cast
  field_simp

theorem schwartz_physical_sampling_series (L : ℝ) (hL : 0 < L)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    (∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E))) =
      ∑' n : frequencyLattice, schwartzLatticeCoefficient L (radianFourierKernel ψ) n *
        spatialFourierCharacter n (L⁻¹ • y) := by
  have h := schwartz_poisson_summation (periodizationRescale L hL ψ)
    ((2 * Real.pi * L)⁻¹ • y)
  have hl (n : frequencyLattice) :
      periodizationRescale L hL ψ ((2 * Real.pi * L)⁻¹ • y + (n : E)) =
        ψ (y + (2 * Real.pi * L) • (n : E)) := by
    rw [periodizationRescale_apply, smul_add, smul_smul,
      mul_inv_cancel₀ (show (2 * Real.pi * L : ℝ) ≠ 0 by positivity), one_smul]
  simpa only [hl, fourier_periodizationRescale, integerFourierCharacter_rescale L hL] using h

theorem schwartzTorusSample_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    expandingTorusFunction a k L
        (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ))
        (euclideanToTorus (L⁻¹ • y)) =
      ∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E)) := by
  rw [schwartzTorusSample_function a k L ha ha1 hk hL]
  simp only [torusCharacter_euclidean]
  exact (schwartz_physical_sampling_series L (by linarith) ψ y).symm

theorem one_le_norm_frequencyLattice {n : frequencyLattice} (hn : n ≠ 0) : 1 ≤ ‖n‖ := by
  classical
  have hex : ∃ j : Fin 12, frequencyCoordinates n j ≠ 0 := by
    by_contra! h
    apply hn
    apply frequencyCoordinatesEquiv.injective
    rw [map_zero]
    funext j
    exact h j
  obtain ⟨j, hj⟩ := hex
  have hz : (1 : ℝ) ≤ |(frequencyCoordinates n j : ℝ)| := by
    exact_mod_cast Int.one_le_abs hj
  nlinarith [frequencyCoordinates_sq_le n j, sq_abs (frequencyCoordinates n j : ℝ),
    norm_nonneg n]

theorem periodization_eq_of_support_ball (L : ℝ) (hL : 0 < L) (ψ : E → ℂ)
    (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0) (y : E) (hy : ‖y‖ ≤ L) :
    (∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E))) = ψ y := by
  rw [tsum_eq_single (0 : frequencyLattice)]
  · simp
  · intro n hn
    apply hψ
    have hD : 0 < 2 * Real.pi * L := by positivity
    have hscaled : 2 * Real.pi * L ≤ ‖(2 * Real.pi * L) • (n : E)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hD, Submodule.norm_coe]
      nlinarith [one_le_norm_frequencyLattice hn]
    have ht : ‖(2 * Real.pi * L) • (n : E)‖ ≤
        ‖y + (2 * Real.pi * L) • (n : E)‖ + ‖y‖ := by
      have h := norm_sub_le (y + (2 * Real.pi * L) • (n : E)) y
      simpa only [add_sub_cancel_left] using h
    nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) hL]

theorem schwartzTorusSample_eq_on_ball (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (ψ : 𝓢(E, ℂ)) (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0)
    (y : E) (hy : ‖y‖ ≤ L) :
    expandingTorusFunction a k L
        (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ))
        (euclideanToTorus (L⁻¹ • y)) = ψ y := by
  rw [schwartzTorusSample_physical a k L ha ha1 hk hL]
  exact periodization_eq_of_support_ball L (by linarith) ψ hψ y hy

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffApproximateMode
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual sampled cutoff profile satisfies the forced mode equation

The smooth stationary-profile premise is explicit. The forcing is the already
constructed three-term cutoff residual, with the same physical normalization.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfileSchwartz_zero_outside (R : ℝ) (hR : 0 < R)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (x : E) (hx : 2 * R < ‖x‖) :
    cutoffProfileSchwartz R hR (χ.postcompCLM Complex.ofRealCLM)
      (hasCompactSupport_complexCutoff χ hχ) Q hQ x = 0 := by
  have hr : 2 < ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    exact (lt_inv_mul_iff₀' hR).mpr hx
  simp only [cutoffProfileSchwartz_apply, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, hχzero _ hr, Complex.ofReal_zero, zero_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingBlowupObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Point observations of the actual similarity perturbation

The center of the sampled cutoff profile equals `Q 0` exactly.  The uniform
expanding-space evaluation bound therefore transfers norm decay to the
pointwise convergence required by the manuscript's final blowup statement.
-/

open Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingSobolev_observation (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R)
    (f : FourierL2) (x : SchrodingerTorus) :
    sobolevTorusFunction k
        (expandingToSobolev a k ha1 hk (expandingInverseTransfer a k R ha hk hR f)) x =
      expandingTorusFunction a k R f x := by
  rw [sobolevTorusFunction_expandingToSobolev a k ha ha1 hk,
    expandingInverseTransfer_function a k R ha ha1 hk hR]

theorem sampledCutoffProfile_center (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    expandingTorusFunction a k R (schwartzTorusSample a k R ha1 hk hR
      (radianFourierKernel (cutoffProfileSchwartz R (by linarith)
        (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ))) 0 = Q 0 := by
  have h := schwartzTorusSample_eq_on_ball a k R ha ha1 hk hR
    (cutoffProfileSchwartz R (by linarith) (χ.postcompCLM Complex.ofRealCLM)
      (hasCompactSupport_complexCutoff χ hχ) Q hQ)
    (cutoffProfileSchwartz_zero_outside R (by linarith) χ hχ hχzero Q hQ)
    (0 : E) (by simpa using (zero_le_one.trans hR))
  have hχ0 : χ 0 = 1 := hχone 0 (by norm_num)
  have hz : euclideanToTorus (0 : E) = 0 := by
    ext j
    simp [euclideanToTorus]
  simpa [hz, cutoffProfileSchwartz_apply, hχ0] using h

theorem expanding_observation_difference_le (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R)
    (f g : FourierL2) (x : SchrodingerTorus) :
    ‖expandingTorusFunction a k R f x - expandingTorusFunction a k R g x‖ ≤
      expandingEmbeddingBound a k * ‖f - g‖ := by
  rw [expandingTorusFunction_eq_evaluation a k R ha ha1 hk hR,
    expandingTorusFunction_eq_evaluation a k R ha ha1 hk hR, ← map_sub]
  exact (expandingPointEvaluation a k R ha ha1 hk hR x).le_opNorm (f - g) |>.trans
    (mul_le_mul_of_nonneg_right (expandingPointEvaluation_norm_le a k R ha ha1 hk hR x)
      (norm_nonneg _))

/-- Decay of the similarity perturbation determines the limiting point observation. -/
theorem expanding_observation_tendsto_of_norm_decay (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (u q : ℝ → FourierL2) (x : SchrodingerTorus) (c : ℂ)
    (hq : ∀ s, 0 ≤ s → expandingTorusFunction a k (expandingRadius L s) (q s) x = c)
    (hdecay : Tendsto (fun s => ‖u s - q s‖) atTop (𝓝 0)) :
    Tendsto (fun s => expandingTorusFunction a k (expandingRadius L s) (u s) x)
      atTop (𝓝 c) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun s => expandingEmbeddingBound a k * ‖u s - q s‖) atTop (𝓝 0) := by
    simpa using hdecay.const_mul (expandingEmbeddingBound a k)
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [← hq s hs]
  exact expanding_observation_difference_le a k (expandingRadius L s) ha ha1 hk
    (hL.trans (expandingRadius_ge L s hL hs)) (u s) (q s) x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingBlowupClock
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact rescaled pointwise limit in physical time -/

open Filter Topology

namespace DefocusingNLS

theorem expanding_clock_denominator_pos_of_lt (L t : ℝ) (hL : 0 < L)
    (ht : t < L ^ (-2 : ℝ)) : 0 < 1 - L ^ 2 * t := by
  have hT : 0 < L ^ (-2 : ℝ) := Real.rpow_pos_of_pos hL _
  have hc : L ^ (-2 : ℝ) * L ^ 2 = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hL]
    norm_num
  have he : L ^ (-2 : ℝ) - t = L ^ (-2 : ℝ) * (1 - L ^ 2 * t) := by
    calc
      _ = L ^ (-2 : ℝ) - (L ^ (-2 : ℝ) * L ^ 2) * t := by rw [hc, one_mul]
      _ = _ := by ring
  have hp : 0 < L ^ (-2 : ℝ) - t := sub_pos.mpr ht
  rw [he] at hp
  exact (mul_pos_iff_of_pos_left hT).mp hp

theorem expandingInverseClock_nonneg (L t : ℝ) (hL : 0 < L)
    (ht : t ∈ Set.Ico 0 (L ^ (-2 : ℝ))) : 0 ≤ expandingInverseClock L t := by
  unfold expandingInverseClock
  apply neg_nonneg.mpr
  exact Real.log_nonpos (expanding_clock_denominator_pos_of_lt L t hL ht.2).le
    (by nlinarith [mul_nonneg (sq_nonneg L) ht.1])

theorem expandingInverseClock_eq_similarityTime (L t : ℝ) (hL : 0 < L)
    (ht : t < L ^ (-2 : ℝ)) :
    expandingInverseClock L t = similarityTime (L ^ (-2 : ℝ)) t := by
  have hT : 0 < L ^ (-2 : ℝ) := Real.rpow_pos_of_pos hL _
  have hc : L ^ (-2 : ℝ) * L ^ 2 = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hL]
    norm_num
  have he : L ^ (-2 : ℝ) - t = L ^ (-2 : ℝ) * (1 - L ^ 2 * t) := by
    calc
      _ = L ^ (-2 : ℝ) - (L ^ (-2 : ℝ) * L ^ 2) * t := by rw [hc, one_mul]
      _ = _ := by ring
  have hb : 0 < 1 - L ^ 2 * t :=
    (mul_pos_iff_of_pos_left hT).mp (he ▸ sub_pos.mpr ht)
  have hratio : L ^ (-2 : ℝ) / (L ^ (-2 : ℝ) - t) = (1 - L ^ 2 * t)⁻¹ := by
    rw [he]
    field_simp [hT.ne', hb.ne']
  rw [expandingInverseClock, similarityTime, hratio, Real.log_inv]

theorem expandingInverseClock_tendsto (L : ℝ) (hL : 0 < L) :
    Tendsto (expandingInverseClock L) (𝓝[<] (L ^ (-2 : ℝ))) atTop := by
  apply (similarityTime_tendsto (L ^ (-2 : ℝ)) (Real.rpow_pos_of_pos hL _)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (expandingInverseClock_eq_similarityTime L t hL ht).symm

theorem expanding_rescaled_amplitude (a b L s : ℝ) (hL : 0 < L) :
    (L ^ (-2 : ℝ) - expandingFreeTime L s) ^ a *
      ‖expandingPhysicalAmplitude a b L s‖ = 1 := by
  have he : L ^ (-2 : ℝ) - expandingFreeTime L s = L ^ (-2 : ℝ) * Real.exp (-s) := by
    unfold expandingFreeTime
    ring
  have hp : (L ^ (-2 : ℝ)) ^ a * L ^ (2 * a) = 1 := by
    rw [← Real.rpow_mul hL.le, ← Real.rpow_add hL]
    rw [show (-2 : ℝ) * a + 2 * a = 0 by ring, Real.rpow_zero]
  rw [he, expandingPhysicalAmplitude_norm a b L s hL,
    Real.mul_rpow (Real.rpow_nonneg hL.le _) (Real.exp_pos _).le, ← Real.exp_mul]
  calc
    _ = ((L ^ (-2 : ℝ)) ^ a * L ^ (2 * a)) *
        (Real.exp (-s * a) * Real.exp (a * s)) := by ring
    _ = 1 := by
      rw [hp, ← Real.exp_add, show -s * a + a * s = 0 by ring, Real.exp_zero, one_mul]

theorem expanding_rescaled_observation (a b L t : ℝ) (hL : 0 < L)
    (ht : t < L ^ (-2 : ℝ)) (z : ℂ) :
    (L ^ (-2 : ℝ) - t) ^ a *
      ‖expandingPhysicalAmplitude a b L (expandingInverseClock L t) * z‖ = ‖z‖ := by
  have hd := expanding_clock_denominator_pos_of_lt L t hL ht
  have h := expanding_rescaled_amplitude a b L (expandingInverseClock L t) hL
  rw [expandingFreeTime_inverseClock L t hL hd] at h
  rw [norm_mul, ← mul_assoc, h, one_mul]

/-- The rescaled modulus limit required in the main theorem follows from
the similarity observation limit. -/
theorem expanding_rescaled_observation_limit (a b L : ℝ) (hL : 0 < L)
    (g : ℝ → ℂ) (c : ℂ) (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto (fun t => (L ^ (-2 : ℝ) - t) ^ a *
      ‖expandingPhysicalAmplitude a b L (expandingInverseClock L t) *
        g (expandingInverseClock L t)‖)
      (𝓝[<] (L ^ (-2 : ℝ))) (𝓝 ‖c‖) := by
  have h := (hg.comp (expandingInverseClock_tendsto L hL)).norm
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (expanding_rescaled_observation a b L t hL ht _).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingBlowupTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # From a decaying similarity perturbation to a finite maximal endpoint

A decaying similarity perturbation gives an unbounded physical point
observation as the physical time approaches its finite endpoint.
-/

open Filter Topology Set

namespace DefocusingNLS

theorem expandingSchrodingerTrajectory_observation (a b k L S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hS : 0 ≤ S)
    (u : C(Icc (0 : ℝ) S, FourierL2)) (t : ℝ)
    (ht : t ∈ Icc 0 (expandingFreeTime L S)) (x : SchrodingerTorus) :
    sobolevTorusFunction k (expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS u t) x =
      expandingPhysicalAmplitude a b L (expandingInverseClock L t) *
        expandingTorusFunction a k (expandingRadius L (expandingInverseClock L t))
          (u ⟨expandingInverseClock L t,
            expandingInverseClock_mem_Icc L S t (by linarith) ht⟩) x := by
  let s := expandingInverseClock L t
  have hs : s ∈ Icc 0 S := expandingInverseClock_mem_Icc L S t (by linarith) ht
  have hR : 1 ≤ expandingRadius L s := hL.trans (expandingRadius_ge L s hL hs.1)
  change sobolevTorusFunction k
    (expandingPhysicalAmplitude a b L s • expandingToSobolev a k ha1 hk
      (expandingPhysicalPath a k L S ha hk hL u (projIcc 0 S hS s))) x = _
  rw [projIcc_of_mem _ hs]
  calc
    _ = expandingPhysicalAmplitude a b L s * sobolevTorusFunction k
        (expandingToSobolev a k ha1 hk
          (expandingPhysicalPath a k L S ha hk hL u ⟨s, hs⟩)) x := by
      simp only [sobolevTorusFunction_apply k (by linarith), map_smul, smul_eq_mul]
    _ = _ := by
      congr 1
      change sobolevTorusFunction k (expandingToSobolev a k ha1 hk
        (expandingInverseTransfer a k (expandingRadius L s) ha hk hR (u ⟨s, hs⟩))) x = _
      exact expandingSobolev_observation a k (expandingRadius L s) ha ha1 hk hR _ x

theorem expanding_profile_rescaled_limit (a b k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (u q : ℝ → FourierL2) (x : SchrodingerTorus) (c : ℂ)
    (hq : ∀ s, 0 ≤ s → expandingTorusFunction a k (expandingRadius L s) (q s) x = c)
    (hdecay : Tendsto (fun s => ‖u s - q s‖) atTop (𝓝 0)) :
    Tendsto (fun t => (L ^ (-2 : ℝ) - t) ^ a *
      ‖expandingPhysicalAmplitude a b L (expandingInverseClock L t) *
        expandingTorusFunction a k (expandingRadius L (expandingInverseClock L t))
          (u (expandingInverseClock L t)) x‖)
      (𝓝[<] (L ^ (-2 : ℝ))) (𝓝 ‖c‖) := by
  let g : ℝ → ℂ := fun s =>
    expandingTorusFunction a k (expandingRadius L s) (u s) x
  have hg : Tendsto g atTop (𝓝 c) :=
    expanding_observation_tendsto_of_norm_decay a k L ha ha1 hk hL u q x c hq hdecay
  exact expanding_rescaled_observation_limit a b L (by linarith) g c hg

/-- The forward maximal-flow formulation only needs existence on `[0,T)`.
Continuity of the observation excludes the endpoint itself. -/
theorem maximalSobolev_lifespan_of_forward_rescaled_observation
    {F : Type*} [NormedAddCommGroup F]
    (k : ℝ) (hk : 6 < k) (m : ℕ) (f₀ : FourierL2)
    (T β c : ℝ) (hT : 0 < T) (hβ : 0 < β) (hc : 0 < c)
    (hsub : Ico 0 T ⊆ maximalSobolevInteractionDomain k hk m f₀)
    (observe : FourierL2 → F) (hobs : Continuous observe)
    (hblowup : Tendsto (fun t => (T - t) ^ β *
      ‖observe (maximalSobolevSchrodingerFlow k hk m f₀ t)‖) (𝓝[<] T) (𝓝 c)) :
    BddAbove (maximalSobolevInteractionDomain k hk m f₀) ∧
      sSup (maximalSobolevInteractionDomain k hk m f₀) = T := by
  have hnot : T ∉ maximalSobolevInteractionDomain k hk m f₀ := by
    intro hmem
    have hcont := (continuousOn_maximalSobolevSchrodingerFlow k hk m f₀ T hmem).continuousAt
      ((isOpen_maximalSobolevInteractionDomain k hk m f₀).mem_nhds hmem)
    have hlim := hobs.continuousAt.tendsto.comp
      (hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] T ≤ 𝓝 T))
    exact no_left_limit_of_positive_rescaled_norm
      (fun t => observe (maximalSobolevSchrodingerFlow k hk m f₀ t)) T β c hβ hc hblowup ⟨_, hlim⟩
  have hbound : ∀ t ∈ maximalSobolevInteractionDomain k hk m f₀, t ≤ T := by
    intro t ht
    by_contra hn
    apply hnot
    exact (isPreconnected_maximalSobolevInteractionDomain k hk m f₀).Icc_subset
      (zero_mem_maximalSobolevInteractionDomain k hk m f₀) ht ⟨hT.le, (lt_of_not_ge hn).le⟩
  refine ⟨⟨T, hbound⟩, ?_⟩
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨0, zero_mem_maximalSobolevInteractionDomain k hk m f₀⟩ hbound
  intro r hr
  let s := (max 0 r + T) / 2
  have hs : s ∈ Ico 0 T := by
    have hm := le_max_left (0 : ℝ) r
    have hM := max_lt hT hr
    dsimp [s]
    constructor <;> linarith
  refine ⟨s, hsub hs, ?_⟩
  have hm := le_max_right (0 : ℝ) r
  dsimp [s]
  linarith [max_lt hT hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingInitialData
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical initial data as a continuous linear equivalence

For a fixed starting scale this map restores the physical amplitude and
changes the exact expanding Fourier norm to the standard Sobolev norm.
-/

open Set

namespace DefocusingNLS

theorem expandingPhysicalInitialEquiv_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    expandingPhysicalInitialEquiv a k L ha ha1 hk hL f =
      ((L ^ (2 * a) : ℝ) : ℂ) •
        expandingToSobolev a k ha1 hk (expandingInverseTransfer a k L ha hk hL f) := rfl

theorem expandingSchrodingerTrajectory_initial_equiv (a b k L S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hS : 0 ≤ S)
    (u : C(Icc (0 : ℝ) S, FourierL2)) :
    expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS u 0 =
      expandingPhysicalInitialEquiv a k L ha ha1 hk hL (u ⟨0, le_rfl, hS⟩) := by
  rw [expandingSchrodingerTrajectory_zero, expandingPhysicalInitialEquiv_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingGlobalTrajectory
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A global similarity solution identifies the actual maximal physical flow

A path satisfying the nonlinear mild equation on every finite similarity
slab determines the maximal Sobolev flow, including its point observation
and endpoint.
-/

open Set Filter Topology

namespace DefocusingNLS

theorem exists_expanding_physical_slab (L t : ℝ) (hL : 0 < L)
    (ht : t ∈ Ico 0 (L ^ (-2 : ℝ))) :
    ∃ S : ℝ, 0 < S ∧ t ∈ Ico 0 (expandingFreeTime L S) := by
  let s := expandingInverseClock L t
  have hs : 0 ≤ s := expandingInverseClock_nonneg L t hL ht
  refine ⟨s + 1, by linarith, ht.1, ?_⟩
  have he : expandingFreeTime L s = t :=
    expandingFreeTime_inverseClock L t hL
      (expanding_clock_denominator_pos_of_lt L t hL ht.2)
  rw [← he]
  exact strictMono_expandingFreeTime L hL (by linarith)

section Global

variable (a b k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
  (m : ℕ) (ham : 2 * a * m = 1)
  (u : ℝ → FourierL2) (hu : ContinuousOn u (Ici 0))
  (hsol : ∀ (S : ℝ) (hS : 0 < S),
    expandingSlabRestriction u hu S =
      expandingPicard a b k L S ha hk hL hS.le
        (expandingNonlinearReaction a k L S ha ha1 hk hL m) (u 0)
        (expandingSlabRestriction u hu S))

local notation "f₀" => expandingPhysicalInitialEquiv a k L ha ha1 hk hL (u 0)

include b ham hu hsol

theorem expandingGlobal_mem_maximal (t : ℝ) (ht : t ∈ Ico 0 (L ^ (-2 : ℝ))) :
    t ∈ maximalSobolevInteractionDomain k (by linarith) m f₀ := by
  obtain ⟨S, hS, htS⟩ := exists_expanding_physical_slab L t (by linarith) ht
  let v := expandingSlabRestriction u hu S
  have h := expandingSchrodingerTrajectory_eq_maximal a b k L S ha ha1 hk hL hS
    m ham v (u 0) (hsol S hS)
  dsimp only at h
  have hinit : expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS.le v 0 = f₀ := by
    rw [expandingSchrodingerTrajectory_initial_equiv]
    rfl
  rw [hinit] at h
  exact h.1 htS

theorem expandingGlobal_maximal_observation (t : ℝ)
    (ht : t ∈ Ico 0 (L ^ (-2 : ℝ))) (x : SchrodingerTorus) :
    sobolevTorusFunction k (maximalSobolevSchrodingerFlow k (by linarith) m f₀ t) x =
      expandingPhysicalAmplitude a b L (expandingInverseClock L t) *
        expandingTorusFunction a k (expandingRadius L (expandingInverseClock L t))
          (u (expandingInverseClock L t)) x := by
  obtain ⟨S, hS, htS⟩ := exists_expanding_physical_slab L t (by linarith) ht
  let v := expandingSlabRestriction u hu S
  have h := expandingSchrodingerTrajectory_eq_maximal a b k L S ha ha1 hk hL hS
    m ham v (u 0) (hsol S hS)
  dsimp only at h
  have hinit : expandingSchrodingerTrajectory a b k L S ha ha1 hk hL hS.le v 0 = f₀ := by
    rw [expandingSchrodingerTrajectory_initial_equiv]
    rfl
  rw [hinit] at h
  rw [← h.2 htS]
  exact expandingSchrodingerTrajectory_observation a b k L S ha ha1 hk hL hS.le v t
    ⟨htS.1, htS.2.le⟩ x

/-- A stable similarity orbit transfers to a physical solution with finite-time
blowup and its prescribed limiting point observation. -/
theorem expandingGlobal_rescaled_limit
    (q : ℝ → FourierL2) (x : SchrodingerTorus) (c : ℂ)
    (hq : ∀ s, 0 ≤ s → expandingTorusFunction a k (expandingRadius L s) (q s) x = c)
    (hdecay : Tendsto (fun s => ‖u s - q s‖) atTop (𝓝 0)) :
    Tendsto (fun t => (L ^ (-2 : ℝ) - t) ^ a *
      ‖sobolevTorusFunction k (maximalSobolevSchrodingerFlow k (by linarith) m f₀ t) x‖)
      (𝓝[<] (L ^ (-2 : ℝ))) (𝓝 ‖c‖) := by
  have h := expanding_profile_rescaled_limit a b k L ha ha1 hk hL u q x c hq hdecay
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT (Real.rpow_pos_of_pos (by linarith : 0 < L)
    (-2 : ℝ))] with t ht
  rw [expandingGlobal_maximal_observation a b k L ha ha1 hk hL m ham u hu hsol t
    ⟨ht.1.le, ht.2⟩ x]

theorem expandingGlobal_lifespan
    (q : ℝ → FourierL2) (x : SchrodingerTorus) (c : ℂ) (hc : c ≠ 0)
    (hq : ∀ s, 0 ≤ s → expandingTorusFunction a k (expandingRadius L s) (q s) x = c)
    (hdecay : Tendsto (fun s => ‖u s - q s‖) atTop (𝓝 0)) :
    BddAbove (maximalSobolevInteractionDomain k (by linarith) m f₀) ∧
      sSup (maximalSobolevInteractionDomain k (by linarith) m f₀) = L ^ (-2 : ℝ) := by
  apply maximalSobolev_lifespan_of_forward_rescaled_observation k (by linarith) m f₀
    (L ^ (-2 : ℝ)) a ‖c‖ (Real.rpow_pos_of_pos (by linarith) _) ha (norm_pos_iff.mpr hc)
    (fun t ht => expandingGlobal_mem_maximal a b k L ha ha1 hk hL m ham u hu hsol t ht)
    (sobolevPointEvaluation k (by linarith) x) (sobolevPointEvaluation k (by linarith) x).continuous
  simpa only [sobolevTorusFunction_apply k (by linarith)] using
    expandingGlobal_rescaled_limit a b k L ha ha1 hk hL m ham u hu hsol q x c hq hdecay

end Global

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeDomain
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Classical Laplacian and dilation data give a strong free generator -/

open Filter Set Topology
open scoped Laplacian

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator homogeneousSimilarityDilation
  homogeneousSchrodingerOperator

@[simp] theorem homogeneousSchrodingerOperator_zero (a k : ℝ) (q : HomogeneousY a k) :
    homogeneousSchrodingerOperator a k 0 q = q := by
  unfold homogeneousSchrodingerOperator
  apply MeasureTheory.Lp.ext
  filter_upwards [homogeneousSchrodingerVector_ae a k 0 q] with ξ hξ
  change homogeneousSchrodingerVector a k 0 q ξ = q ξ
  simpa only [homogeneousSchrodingerPhase, neg_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_mul] using hξ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevSymmetryFlow
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Spatial and phase covariance of the maximal physical flow -/

open Set

namespace DefocusingNLS

private theorem maximalInteractionFlow_map (k : ℝ) (hk : 6 < k) (m : ℕ)
    (L : FourierL2 →L[ℝ] FourierL2)
    (hL : ∀ t f, schrodingerInteractionField k hk m t (L f) =
      L (schrodingerInteractionField k hk m t f))
    (f : FourierL2) (t : ℝ) (ht : t ∈ maximalSobolevInteractionDomain k hk m f) :
    t ∈ maximalSobolevInteractionDomain k hk m (L f) ∧
      maximalSobolevInteractionFlow k hk m (L f) t =
        L (maximalSobolevInteractionFlow k hk m f t) := by
  obtain ⟨P, hP⟩ := mem_iUnion.mp ht
  let Q := mapInteractionPatch k hk m L hL P
  have hQ : t ∈ Ioo Q.left Q.right := hP
  refine ⟨mem_iUnion.mpr ⟨Q, hQ⟩, ?_⟩
  rw [maximalSobolevInteractionFlow_eq_patch Q hQ,
    maximalSobolevInteractionFlow_eq_patch P hP]
  rfl

theorem schrodingerInteractionField_translation (k : ℝ) (hk : 6 < k) (m : ℕ)
    (x : SchrodingerTorus) (t : ℝ) (f : FourierL2) :
    schrodingerInteractionField k hk m t (sobolevTranslation x f) =
      sobolevTranslation x (schrodingerInteractionField k hk m t f) := by
  simp only [schrodingerInteractionField, schrodingerFlow_translation,
    sobolevOddPower_translation, map_smul]

theorem maximalSobolevInteractionDomain_translation (k : ℝ) (hk : 6 < k) (m : ℕ)
    (x : SchrodingerTorus) (f : FourierL2) :
    maximalSobolevInteractionDomain k hk m (sobolevTranslation x f) =
      maximalSobolevInteractionDomain k hk m f := by
  ext t
  constructor
  · intro ht
    have h := (maximalInteractionFlow_map k hk m
      ((sobolevTranslation (-x)).toContinuousLinearMap.restrictScalars ℝ)
      (schrodingerInteractionField_translation k hk m (-x)) (sobolevTranslation x f) t ht).1
    change t ∈ maximalSobolevInteractionDomain k hk m
      (sobolevTranslation (-x) (sobolevTranslation x f)) at h
    simpa only [← sobolevTranslation_add, neg_add_cancel, sobolevTranslation_zero] using h
  · intro ht
    exact (maximalInteractionFlow_map k hk m
      ((sobolevTranslation x).toContinuousLinearMap.restrictScalars ℝ)
      (schrodingerInteractionField_translation k hk m x) f t ht).1

/-- Translating the initial datum translates the maximal physical solution at every time. -/
theorem maximalSobolevSchrodingerFlow_translation (k : ℝ) (hk : 6 < k) (m : ℕ)
    (x : SchrodingerTorus) (f : FourierL2) (t : ℝ)
    (ht : t ∈ maximalSobolevInteractionDomain k hk m f) :
    maximalSobolevSchrodingerFlow k hk m (sobolevTranslation x f) t =
      sobolevTranslation x (maximalSobolevSchrodingerFlow k hk m f t) := by
  have h := (maximalInteractionFlow_map k hk m
    ((sobolevTranslation x).toContinuousLinearMap.restrictScalars ℝ)
    (schrodingerInteractionField_translation k hk m x) f t ht).2
  change maximalSobolevInteractionFlow k hk m (sobolevTranslation x f) t =
    sobolevTranslation x (maximalSobolevInteractionFlow k hk m f t) at h
  change schrodingerFlow t (maximalSobolevInteractionFlow k hk m (sobolevTranslation x f) t) = _
  rw [h, schrodingerFlow_translation]
  rfl

theorem schrodingerInteractionField_phase (k : ℝ) (hk : 6 < k) (m : ℕ)
    (c : Circle) (t : ℝ) (f : FourierL2) :
    schrodingerInteractionField k hk m t (sobolevPhase c f) =
      sobolevPhase c (schrodingerInteractionField k hk m t f) := by
  simp only [schrodingerInteractionField, sobolevPhase_apply, map_smul]
  rw [← sobolevPhase_apply, sobolevOddPower_phase, sobolevPhase_apply, map_smul]

theorem maximalSobolevInteractionDomain_phase (k : ℝ) (hk : 6 < k) (m : ℕ)
    (c : Circle) (f : FourierL2) :
    maximalSobolevInteractionDomain k hk m (sobolevPhase c f) =
      maximalSobolevInteractionDomain k hk m f := by
  ext t
  constructor
  · intro ht
    have h := (maximalInteractionFlow_map k hk m
      ((sobolevPhase c⁻¹).toContinuousLinearMap.restrictScalars ℝ)
      (schrodingerInteractionField_phase k hk m c⁻¹) (sobolevPhase c f) t ht).1
    change t ∈ maximalSobolevInteractionDomain k hk m (sobolevPhase c⁻¹ (sobolevPhase c f)) at h
    simpa only [sobolevPhase_inv_apply] using h
  · intro ht
    exact (maximalInteractionFlow_map k hk m
      ((sobolevPhase c).toContinuousLinearMap.restrictScalars ℝ)
      (schrodingerInteractionField_phase k hk m c) f t ht).1

/-- Unit phase commutes with the maximal physical flow and preserves its lifespan. -/
theorem maximalSobolevSchrodingerFlow_phase (k : ℝ) (hk : 6 < k) (m : ℕ)
    (c : Circle) (f : FourierL2) (t : ℝ)
    (ht : t ∈ maximalSobolevInteractionDomain k hk m f) :
    maximalSobolevSchrodingerFlow k hk m (sobolevPhase c f) t =
      sobolevPhase c (maximalSobolevSchrodingerFlow k hk m f t) := by
  have h := (maximalInteractionFlow_map k hk m
    ((sobolevPhase c).toContinuousLinearMap.restrictScalars ℝ)
    (schrodingerInteractionField_phase k hk m c) f t ht).2
  change maximalSobolevInteractionFlow k hk m (sobolevPhase c f) t =
    sobolevPhase c (maximalSobolevInteractionFlow k hk m f t) at h
  change schrodingerFlow t (maximalSobolevInteractionFlow k hk m (sobolevPhase c f) t) = _
  rw [h]
  exact (schrodingerFlow t).map_smul _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ClassicalMaximalFlow
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The maximal Sobolev flow is a classical solution of the defocusing equation -/

open Set
open scoped ContDiff
namespace DefocusingNLS

theorem maximalSobolev_classical (k : ℝ) (hk : 6 < k) (m : ℕ) (f : FourierL2) :
    IsClassicalDefocusingFlow k hk m f := by
  let u := maximalSobolevSchrodingerFlow k hk m f
  let D := maximalSobolevInteractionDomain k hk m f
  let v := fun t => lowerSobolevGenerator (u t) - Complex.I • lowerSobolevInclusion
    (sobolevOddPower k hk m (u t))
  have hu : ContinuousOn u D := continuousOn_maximalSobolevSchrodingerFlow k hk m f
  have hv : ContinuousOn v D :=
    (lowerSobolevGenerator.continuous.comp_continuousOn hu).sub
      ((lowerSobolevInclusion.continuous.comp_continuousOn
        ((contDiff_sobolevOddPower k hk m).continuous.comp_continuousOn hu)).const_smul Complex.I)
  have hd (t : ℝ) (ht : t ∈ D) :
      HasDerivAt (fun s => lowerSobolevInclusion (u s)) (v t) t :=
    hasDerivAt_maximalSobolevSchrodingerFlow k hk m f ht
  have hopen : IsOpen D := isOpen_maximalSobolevInteractionDomain k hk m f
  have hdiff : ContDiffOn ℝ 1 (fun t => lowerSobolevInclusion (u t)) D := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · norm_num
    · apply contDiffOn_zero.mpr
      apply hv.congr
      intro t ht
      exact (hd t ht).deriv
  exact ⟨maximalSobolevSchrodingerFlow_initial k hk m f, hu, hdiff, hd⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCompactSubsequence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The compactness extraction used for uniform shooting-parameter estimates. -/

open Filter
namespace DefocusingNLS

theorem radial_compact_bad_subsequence {K : Type*} [MetricSpace K] [CompactSpace K]
    (P : ℕ → K → Prop) (h : ¬ ∀ᶠ n in atTop, ∀ x, P n x) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ x : ℕ → K, ∃ x₀ : K,
      Tendsto x atTop (nhds x₀) ∧ ∀ i, ¬ P (s i) (x i) := by
  classical
  have hbad : ∃ᶠ n in atTop, ¬ ∀ x, P n x := by
    simpa only [Filter.Frequently,not_not] using h
  have hf : ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ x, ¬ P n x := by
    intro N
    obtain ⟨n,hn,hbadn⟩ := hbad.forall_exists_of_atTop N
    exact ⟨n,hn,not_forall.mp hbadn⟩
  choose f hfle x hfail using hf
  let s : ℕ → ℕ := Nat.rec (f 0) (fun _ a => f (a+1))
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun i => by
    change s i < f (s i+1)
    exact (Nat.lt_succ_self _).trans_le (hfle _))
  have hbad' : ∀ i, ∃ y, ¬ P (s i) y := by
    intro i
    cases i with
    | zero => exact ⟨x 0,hfail 0⟩
    | succ i => exact ⟨x (s i+1),hfail (s i+1)⟩
  choose y hy using hbad'
  obtain ⟨y₀,σ,hσ,hylim⟩ := CompactSpace.tendsto_subseq y
  exact ⟨s ∘ σ,hs.comp hσ,y ∘ σ,y₀,hylim,fun i => hy (σ i)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCompactTransform
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compactness preserves uniform limits under maps continuous at the limiting data. -/

open Filter
namespace DefocusingNLS

theorem radial_compact_transform_limit {K E F : Type*}
    [MetricSpace K] [CompactSpace K] [MetricSpace E] [MetricSpace F]
    (f : ℕ → K → E) (g : K → E) (hg : Continuous g)
    (hf : TendstoUniformly f g atTop) (T : K × E → F)
    (hT : ∀ x, ContinuousAt T (x,g x)) :
    TendstoUniformly (fun n x => T (x,f n x)) (fun x => T (x,g x)) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra h
  obtain ⟨s,hs,x,x₀,hx,hbad⟩ := radial_compact_bad_subsequence
    (fun n x => dist (T (x,g x)) (T (x,f n x)) < ε) h
  have hsub : TendstoUniformly (fun i => f (s i)) g atTop :=
    fun u hu => hs.tendsto_atTop.eventually (hf u hu)
  have hdata := hsub.tendsto_comp hg.continuousAt hx
  have hactual := (hT x₀).tendsto.comp (hx.prodMk_nhds hdata)
  have href := (hT x₀).tendsto.comp (hx.prodMk_nhds (hg.continuousAt.tendsto.comp hx))
  have hd : Tendsto (fun i => dist (T (x i,g (x i))) (T (x i,f (s i) (x i)))) atTop
      (nhds 0) := by
    simpa only [dist_self] using! href.dist hactual
  obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact hbad i hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorLocalFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonvanishing outgoing family on an open parameter neighborhood, at fixed power. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_radialExterior_local_family (ν₀ m₀ : ℂ) (n : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hδm : δ < ‖m₀‖) :
    ∃ S : Set (ℂ × ℂ), IsOpen S ∧ (ν₀,m₀) ∈ S ∧
      ∃ T : ℝ, 0 ≤ T ∧ ∃ j : ℕ, ∃ v : S → ℝ →ᵇ ℂ × ℂ,
        Continuous v ∧
        (∀ z : S, radialExteriorMatrixBound z.val.1+
          radialExteriorCutoffRate n m₀ δ < 2*(j : ℝ)) ∧
        (∀ z : S, ‖z.val.2-m₀‖ ≤ δ/4) ∧
        let Z := fun (z : S) t => radialPolynomialJet
          (radialExteriorExpansion z.val.1 n z.val.2 j) t+
            radialExteriorUnweight (2*(j : ℝ)) (v z) t
        (∀ t, T ≤ t → Continuous (fun z => Z z t)) ∧
        (∀ z, Tendsto (Z z) atTop (nhds (z.val.2,0))) ∧
        ∀ z t, T ≤ t → (Z z t).1 ≠ 0 ∧
          HasDerivAt (fun s => (Z z s).1) (Z z t).2 t ∧
          HasDerivAt (fun s => (Z z s).2)
            (-(2*z.val.1+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*(Z z t).2-
              z.val.1*(z.val.1+10)*(Z z t).1+oddPowerNonlinearity n (Z z t).1) t := by
  obtain ⟨S,hS,hm,T,hT,j,_hJ,v,hv,hbound,hparam,hrest⟩ :=
    exists_radialExterior_local_family_order ν₀ m₀ n δ 0 hδ hδm
  exact ⟨S,hS,hm,T,hT,j,v,hv,hbound,hparam,hrest⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorFixedContinuation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-power finite continuation near a nonvanishing reference solution. -/

open Set Filter
namespace DefocusingNLS

theorem exists_radialExterior_fixed_continuation (n : ℕ) (ν : ℕ → ℂ) (μ : ℂ)
    (hν : Tendsto ν atTop (nhds μ)) (g : ℝ → ℂ × ℂ) (hg : Continuous g)
    (l u : ℝ) (hlu : l ≤ u)
    (hgn : ∀ t ∈ Icc l u, (g t).1 ≠ 0)
    (hgd : ∀ t ∈ Icc l u, HasDerivAt g (radialExteriorODEField μ n t (g t)) t)
    (x : ℕ → ℂ × ℂ) (hx : Tendsto x atTop (nhds (g u))) :
    ∃ X : ℕ → ℝ → ℂ × ℂ,
      (∀ i, Continuous (X i) ∧ X i u=x i) ∧
      TendstoUniformlyOn X g atTop (Icc l u) ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc l u, (X i t).1 ≠ 0 ∧
        HasDerivAt (X i) (radialExteriorODEField (ν i) n t (X i t)) t := by
  have hgc : Continuous (fun t => ‖(g t).1‖) := hg.fst.norm
  obtain ⟨t₀,ht₀,hmin⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_isMinOn
    (nonempty_Icc.mpr hlu) hgc.continuousOn
  let δ := ‖(g t₀).1‖/2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (hgn t₀ ht₀))
  have hlow : ∀ t ∈ Icc l u, δ < ‖(g t).1‖ := by
    intro t ht
    have hh : ‖(g t₀).1‖ ≤ ‖(g t).1‖ := hmin ht
    dsimp [δ]
    linarith [norm_pos_iff.mpr (hgn t₀ ht₀)]
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn
    hg.fst.continuousOn
  let ρ := C+2*δ
  have hb : ∀ t ∈ Icc (u-(u-l)) u, ‖(g t).1‖+2*δ ≤ ρ := by
    intro t ht
    have ht' : t ∈ Icc l u := by simpa only [sub_sub_cancel] using ht
    exact add_le_add (hC t ht') le_rfl
  have hex (i : ℕ) := exists_radialExterior_clipped_finite (ν i) n (fun t => (g t).1)
    hg.fst δ ρ u (u-l) hδ.le (sub_nonneg.mpr hlu) hb (x i)
  choose X hXc hXu hXd using hex
  have hgd' : ∀ t ∈ Icc (u-(u-l)) u, HasDerivAt g
      (radialExteriorFiniteField μ n (fun r => (g r).1) δ t (g t)) t := by
    intro t ht
    rw [radialExteriorFiniteField_eq μ n (fun r => (g r).1) δ t (g t)
      (by simpa only [sub_self,norm_zero] using hδ.le)]
    exact hgd t (by simpa only [sub_sub_cancel] using ht)
  have hc := radialExterior_finite_parameter_limit n ν μ hν (fun t => (g t).1) hg.fst
    δ ρ u (u-l) hδ.le (sub_nonneg.mpr hlu) hb X g hXc hg hXd hgd'
    (by simpa only [hXu] using hx)
  have hc' : TendstoUniformlyOn X g atTop (Icc l u) := by
    simpa only [sub_sub_cancel] using hc
  refine ⟨X,fun i => ⟨hXc i,hXu i⟩,hc',?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hc') δ hδ] with i hi t ht
  have hd := hi t ht
  rw [dist_comm,dist_eq_norm] at hd
  have hfirst : ‖(X i t).1-(g t).1‖ < δ := (norm_fst_le (X i t-g t)).trans_lt hd
  refine ⟨?_,?_⟩
  · intro he
    rw [he,zero_sub,norm_neg] at hfirst
    exact ((hlow t ht).trans hfirst).false
  · have hh := hXd i t (by simpa only [sub_sub_cancel] using ht)
    rwa [radialExteriorFiniteField_eq (ν i) n (fun r => (g r).1) δ t (X i t) hfirst.le] at hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorLocalOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The local fixed-power construction takes values in the unique outgoing class. -/

open Set Filter
namespace DefocusingNLS

theorem exists_radialExterior_local_outgoing (ν m : ℂ) (n : ℕ) (hm : m ≠ 0) :
    ∃ S : Set (ℂ × ℂ), IsOpen S ∧ (ν,m) ∈ S ∧
      ∃ T : ℝ, ∃ Y : S → ℝ → ℂ × ℂ,
        (∀ z, Continuous (Y z) ∧ HasRadialOutgoingExpansion z.val.1 n z.val.2 (Y z)) ∧
        (∀ t, T ≤ t → Continuous (fun z => Y z t)) ∧
        ∀ z t, T ≤ t → (Y z t).1 ≠ 0 ∧
          HasDerivAt (Y z) (radialExteriorODEField z.val.1 n t (Y z t)) t := by
  let δ := ‖m‖/2
  have hm0 : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  obtain ⟨S,hS,hp,T,_,j,v,_,hmargin,hnear,hcont,_,hODE⟩ :=
    exists_radialExterior_local_family ν m n δ hδ (by dsimp [δ] <;> linarith)
  let Y := fun (z : S) t => radialPolynomialJet
    (radialExteriorExpansion z.val.1 n z.val.2 j) t+
      radialExteriorUnweight (2*(j : ℝ)) (v z) t
  refine ⟨S,hS,hp,T,Y,?_,hcont,?_⟩
  · intro z
    refine ⟨continuous_radialExterior_polynomialCorrection _ _ _,j,v z,T,?_,fun _ _ => rfl⟩
    have hz : ‖z.val.2‖ ≤ ‖m‖+2*δ := by
      have hh := norm_add_le (z.val.2-m) m
      rw [sub_add_cancel] at hh
      linarith [hnear z]
    calc
      _ ≤ radialExteriorMatrixBound z.val.1+(2*(n : ℝ)+1)*(‖m‖+2*δ)^(2*n) := by
        gcongr
      _ ≤ radialExteriorMatrixBound z.val.1+radialExteriorCutoffRate n m δ := by
        unfold radialExteriorCutoffRate
        have hp : 0 ≤ (2*(n : ℝ)+1)*(‖m‖+2*δ)^(2*n) := by positivity
        nlinarith
      _ < _ := hmargin z
  · intro z t ht
    exact ⟨(hODE z t ht).1,(hODE z t ht).2.1.prodMk (hODE z t ht).2.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCanonicalContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter continuity of the unique outgoing solution at the matching radius. -/

open Set Filter
namespace DefocusingNLS

theorem radialExteriorCanonical_parameter_limit (n : ℕ) (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (nhds ν₀)) (hm : Tendsto m atTop (nhds m₀))
    (hm₀ : m₀ ≠ 0) (l : ℝ) (hex : HasRadialExterior ν₀ n m₀ l) :
    (∀ᶠ i in atTop, HasRadialExterior (ν i) n (m i) l) ∧
      Tendsto (fun i => radialExteriorCanonical (ν i) n (m i) l l) atTop
        (nhds (radialExteriorCanonical ν₀ n m₀ l l)) := by
  classical
  let g := radialExteriorCanonical ν₀ n m₀ l
  obtain ⟨hgc,hgout,hgd⟩ := radialExteriorCanonical_spec hex
  obtain ⟨S,hS,hp,T,Y,hY,hYcont,hYd⟩ := exists_radialExterior_local_outgoing ν₀ m₀ n hm₀
  let y₀ : S := ⟨(ν₀,m₀),hp⟩
  let y : ℕ → S := fun i => if h : (ν i,m i) ∈ S then ⟨(ν i,m i),h⟩ else y₀
  have hmem : ∀ᶠ i in atTop, (ν i,m i) ∈ S :=
    (hν.prodMk_nhds hm).eventually (hS.mem_nhds hp)
  have hyval : ∀ᶠ i in atTop, (y i).val=(ν i,m i) := by
    filter_upwards [hmem] with i hi
    simp only [y,dite_eq_left hi]
  have hy : Tendsto y atTop (nhds y₀) := by
    apply tendsto_subtype_rng.mpr
    exact (hν.prodMk_nhds hm).congr' (hyval.mono (fun _ h => h.symm))
  let u := max l T
  have hlu : l ≤ u := le_max_left _ _
  have hTu : T ≤ u := le_max_right _ _
  have hcenter : Y y₀ u=g u := by
    apply radialExterior_outgoing_unique ν₀ n m₀ u (Y y₀) g (hY y₀).1 hgc
    · intro t ht
      exact (hYd y₀ t (hTu.trans ht)).2
    · intro t ht
      exact (hgd t (hlu.trans ht)).2
    · exact (hY y₀).2
    · exact hgout
    · exact le_rfl
  have hinit : Tendsto (fun i => Y (y i) u) atTop (nhds (g u)) := by
    rw [← hcenter]
    exact (hYcont u hTu).continuousAt.tendsto.comp hy
  obtain ⟨X,hX,hXconv,hXactual⟩ := exists_radialExterior_fixed_continuation n ν ν₀ hν
    g hgc l u hlu (fun t ht => (hgd t ht.1).1) (fun t ht => (hgd t ht.1).2)
    (fun i => Y (y i) u) hinit
  let Z := fun i => radialExteriorSplice u (X i) (Y (y i))
  have hZc (i : ℕ) : Continuous (Z i) :=
    radialExteriorSplice_continuous u (X i) (Y (y i)) (hX i).1 (hY (y i)).1 (hX i).2
  have hZout : ∀ᶠ i in atTop, HasRadialOutgoingExpansion (ν i) n (m i) (Z i) := by
    filter_upwards [hyval] with i hi
    have hout : HasRadialOutgoingExpansion (ν i) n (m i) (Y (y i)) := by
      simpa only [hi] using (hY (y i)).2
    apply hout.congr
    filter_upwards [eventually_gt_atTop u] with t ht
    simp only [Z,radialExteriorSplice,not_le.mpr ht,ite_false, if_false]
  have hZactual : ∀ᶠ i in atTop, ∀ t, l ≤ t → (Z i t).1 ≠ 0 ∧
      HasDerivAt (Z i) (radialExteriorODEField (ν i) n t (Z i t)) t := by
    filter_upwards [hyval,hXactual] with i hi hXi t ht
    have hYi : ∀ s, T ≤ s → (Y (y i) s).1 ≠ 0 ∧
        HasDerivAt (Y (y i)) (radialExteriorODEField (ν i) n s (Y (y i) s)) s := by
      intro s hs
      simpa only [hi] using hYd (y i) s hs
    refine ⟨?_,?_⟩
    · by_cases htu : t ≤ u
      · simpa only [Z,radialExteriorSplice,ite_eq_left htu] using (hXi t ⟨ht,htu⟩).1
      · simpa only [Z,radialExteriorSplice,ite_eq_right htu] using
          (hYi t (hTu.trans (not_le.mp htu).le)).1
    · exact radialExteriorSplice_hasDerivAt u t (X i) (Y (y i))
        (radialExteriorODEField (ν i) n)
        (fun htu => (hXi t ⟨ht,htu⟩).2)
        (fun hut => (hYi t (hTu.trans hut)).2) (hX i).2
  have hcan : ∀ᶠ i in atTop, HasRadialExterior (ν i) n (m i) l ∧
      radialExteriorCanonical (ν i) n (m i) l l=X i l := by
    filter_upwards [hZout,hZactual] with i hi hd
    refine ⟨⟨Z i,hZc i,hi,hd⟩,?_⟩
    rw [radialExteriorCanonical_eq (Z i) (hZc i) hi hd l le_rfl]
    simp only [Z,radialExteriorSplice,ite_eq_left hlu]
  refine ⟨hcan.mono (fun _ h => h.1),?_⟩
  exact (hXconv.tendsto_at (show l ∈ Icc l u from ⟨le_rfl,hlu⟩)).congr'
    (hcan.mono (fun _ h => h.2.symm))

theorem continuous_radialExteriorCanonical_boundary {K : Type*} [MetricSpace K]
    (n : ℕ) (ν m : K → ℂ) (hν : Continuous ν) (hm : Continuous m)
    (hm0 : ∀ x, m x ≠ 0) (l : ℝ) (hex : ∀ x, HasRadialExterior (ν x) n (m x) l) :
    Continuous (fun x => radialExteriorCanonical (ν x) n (m x) l l) := by
  apply SeqContinuous.continuous
  intro x x₀ hx
  exact (radialExteriorCanonical_parameter_limit n (fun i => ν (x i)) (fun i => m (x i))
    (ν x₀) (m x₀) (hν.continuousAt.tendsto.comp hx) (hm.continuousAt.tendsto.comp hx)
    (hm0 x₀) l (hex x₀)).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCompactExistence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Existence of the outgoing exterior is uniform on compact sets of shooting parameters. -/

open Set Filter
namespace DefocusingNLS

theorem radialExterior_compact_exists {K : Type*} [MetricSpace K] [CompactSpace K]
    (q m : K → ℂ) (hqcont : Continuous q) (hmcont : Continuous m) (l : ℝ)
    (hq : ∀ x, -1 < (q x).re)
    (hannulus : ∀ x, ∃ δ ρ : ℝ, 0 < δ ∧ δ < ‖m x‖ ∧ ‖m x‖+2*δ < 1 ∧ ρ < 1 ∧
      (∀ t, l ≤ t → ‖(radialFreeSlowJet (q x) (m x) t).1‖+2*δ ≤ ρ) ∧
      ∀ t, l ≤ t → δ < ‖(radialFreeSlowJet (q x) (m x) t).1‖) :
    ∀ᶠ (n : ℕ) in atTop, ∀ x, HasRadialExterior (-2*q x-1/(n : ℂ)) n (m x) l := by
  classical
  by_contra h
  obtain ⟨r,hr,y,y₀,hylim,hy⟩ := radial_compact_bad_subsequence
    (fun n x => HasRadialExterior (-2*q x-1/(n : ℂ)) n (m x) l) h
  have hqlim := hqcont.continuousAt.tendsto.comp hylim
  have hmlim := hmcont.continuousAt.tendsto.comp hylim
  have hν : Tendsto (fun i => -2*q (y i)-1/(r i : ℂ)) atTop (nhds (-2*q y₀)) := by
    simpa only [Function.comp_def,sub_zero] using!
      (hqlim.const_mul (-2)).sub
        ((tendsto_one_div_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1/(n : ℂ)) atTop (nhds 0)).comp hr.tendsto_atTop)
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := hannulus y₀
  have hex := (radialExteriorCanonical_H_limit_subsequence r hr
    (fun i => -2*q (y i)-1/(r i : ℂ)) (fun i => m (y i))
    (q y₀) (m y₀) (hq y₀) hν hmlim δ ρ l hδ hδm hsmall hρ hupper hlower).1
  obtain ⟨i,hi⟩ := hex.exists
  exact hy i hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeParameterContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter continuity of the actual free outgoing jet at a fixed matching point. -/

open Filter
namespace DefocusingNLS

theorem continuousAt_normalizedSlowFirst_parameter (q : ℂ) (n : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    ContinuousAt (fun z => normalizedSlowFirst z n x) q := by
  have hshift : -1 < (q+1).re := by simp only [Complex.add_re,Complex.one_re] <;> linarith
  have hc : ContinuousAt (fun z : ℂ => normalizedSlowSolution (z+1) n x) q :=
    (continuousAt_normalizedSlowSolution_parameter (q+1) n x hshift hx hx0).comp
      (f := fun z : ℂ => z+1) (x := q)
      (continuousAt_id.add_const (1 : ℂ))
  have hf : ContinuousAt (fun z : ℂ => -z*((n : ℂ)-1-z)/x^2*
      normalizedSlowSolution (z+1) n x) q :=
    (((continuousAt_id.neg.mul (continuousAt_const.sub continuousAt_id)).div_const _).mul hc)
  apply hf.congr_of_eventuallyEq
  have hopen : ∀ᶠ z in nhds q, -1 < z.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hq)
  filter_upwards [hopen] with z hz
  exact normalizedSlowFirst_eq_shift z n x hz hx hx0

theorem continuousAt_radialFreeSlowJet_parameter (q m : ℂ) (hq : -1 < q.re) (t : ℝ) :
    ContinuousAt (fun z : ℂ × ℂ => radialFreeSlowJet z.1 z.2 t) (q,m) := by
  have hx : 0 ≤ (radialFreeSlowArgument t).re := by rw [radialFreeSlowArgument_re]
  have hn := radialFreeSlowArgument_ne_zero t
  have hv : ContinuousAt (fun z : ℂ × ℂ =>
      normalizedSlowSolution z.1 6 (radialFreeSlowArgument t)) (q,m) :=
    (continuousAt_normalizedSlowSolution_parameter q 6 _ hq hx hn).comp
      (f := fun z : ℂ × ℂ => z.1) (x := (q,m)) continuousAt_fst
  have hd : ContinuousAt (fun z : ℂ × ℂ =>
      normalizedSlowFirst z.1 6 (radialFreeSlowArgument t)) (q,m) :=
    (continuousAt_normalizedSlowFirst_parameter q 6 _ hq hx hn).comp
      (f := fun z : ℂ × ℂ => z.1) (x := (q,m)) continuousAt_fst
  exact (continuousAt_snd.mul hv).prodMk
    (continuousAt_snd.mul (continuousAt_const.mul hd))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCompactLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical exterior boundary jet converges uniformly on compact shooting sets. -/

open Set Filter
namespace DefocusingNLS

theorem radialExterior_compact_boundary_limit {K : Type*} [MetricSpace K] [CompactSpace K]
    (q m : K → ℂ) (hqcont : Continuous q) (hmcont : Continuous m) (l : ℝ)
    (hq : ∀ x, -1 < (q x).re)
    (hannulus : ∀ x, ∃ δ ρ : ℝ, 0 < δ ∧ δ < ‖m x‖ ∧ ‖m x‖+2*δ < 1 ∧ ρ < 1 ∧
      (∀ t, l ≤ t → ‖(radialFreeSlowJet (q x) (m x) t).1‖+2*δ ≤ ρ) ∧
      ∀ t, l ≤ t → δ < ‖(radialFreeSlowJet (q x) (m x) t).1‖) :
    TendstoUniformly
      (fun (n : ℕ) x => radialExteriorCanonical (-2*q x-1/(n : ℂ)) n (m x) l l)
      (fun x => radialFreeSlowJet (q x) (m x) l) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra h
  obtain ⟨s,hs,x,x₀,hx,hbad⟩ := radial_compact_bad_subsequence
    (fun n x => dist (radialFreeSlowJet (q x) (m x) l)
      (radialExteriorCanonical (-2*q x-1/(n : ℂ)) n (m x) l l) < ε) h
  have hqlim := hqcont.continuousAt.tendsto.comp hx
  have hmlim := hmcont.continuousAt.tendsto.comp hx
  have hν : Tendsto (fun i => -2*q (x i)-1/(s i : ℂ)) atTop (nhds (-2*q x₀)) := by
    simpa only [Function.comp_def,sub_zero] using!
      (hqlim.const_mul (-2)).sub
        ((tendsto_one_div_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1/(n : ℂ)) atTop (nhds 0)).comp hs.tendsto_atTop)
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := hannulus x₀
  have hconv := (radialExteriorCanonical_H_limit_subsequence s hs
    (fun i => -2*q (x i)-1/(s i : ℂ)) (fun i => m (x i))
    (q x₀) (m x₀) (hq x₀) hν hmlim δ ρ l hδ hδm hsmall hρ hupper hlower).2
  have hc := hconv.tendsto_at (Set.mem_Ici.mpr le_rfl)
  have hf := (continuousAt_radialFreeSlowJet_parameter (q x₀) (m x₀) (hq x₀) l).tendsto.comp
    (hqlim.prodMk_nhds hmlim)
  have hdist : Tendsto (fun i => dist
      (radialExteriorCanonical (-2*q (x i)-1/(s i : ℂ)) (s i) (m (x i)) l l)
      (radialFreeSlowJet (q (x i)) (m (x i)) l)) atTop (nhds 0) := by
    simpa only [dist_self] using! hc.dist hf
  obtain ⟨i,hi⟩ := (hdist.eventually (gt_mem_nhds hε)).exists
  exact hbad i (by simpa only [dist_comm] using hi)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowUniformGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform spatial growth on compact parameter sets -/

open MeasureTheory

namespace DefocusingNLS

theorem integrable_slowParameterMajorant (a b M : ℝ)
    (ha : -1 < a) (hab : a ≤ b) (hM : 0 ≤ M) :
    IntegrableOn (slowParameterMajorant a b M) (Set.Ioi 0) := by
  exact (((integrable_exp_neg_mul_rpow a ha).add
    (integrable_exp_neg_mul_rpow b (ha.trans_le hab))).add
      (integrable_exp_neg_mul_rpow (a + (M + 1)) (by linarith))).add
        (integrable_exp_neg_mul_rpow (b + (M + 1)) (by linarith))

theorem regularizedSlowKernel_uniform_spatial_bound (q : ℂ) (m : ℕ) (x : ℂ)
    (a b M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) (hqa : a ≤ q.re) (hqb : q.re ≤ b)
    (hqm : ‖(m : ℂ) - 1 - q‖ ≤ M) (hx : 0 ≤ x.re) (hxδ : δ ≤ ‖x‖)
    {u : ℝ} (hu : 0 < u) :
    ‖regularizedSlowKernel q m x u‖ ≤
      (M * Real.exp (Real.pi * M) / δ * (1 + δ⁻¹) ^ (M + 1)) *
        slowParameterMajorant a b M u := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le hxδ).ne'
  apply (regularizedSlowKernel_bounded_parameters q m x a b M hM hqa hqb hqm hx hx0 hu).trans
  change _ ≤ _ * (Real.exp (-u) * u ^ a + Real.exp (-u) * u ^ b +
    Real.exp (-u) * u ^ (a + (M + 1)) + Real.exp (-u) * u ^ (b + (M + 1)))
  gcongr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_FreeSlowContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.slowLaguerreB_zero _root_.OAI.DefocusingNLS.slowLaguerreC_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joint continuity on the small real parameter rectangle used for the free profile. -/

open MeasureTheory Filter Topology
namespace DefocusingNLS

private theorem continuous_freeShiftedQ (a : ℝ) : Continuous (freeShiftedQ a) := by
  unfold freeShiftedQ
  fun_prop

private theorem continuous_freeSpatialArgument : Continuous freeSpatialArgument := by
  unfold freeSpatialArgument
  fun_prop

private theorem freeSpatialArgument_slit {p : ℝ × ℝ} (hp : p ∈ freeParameterRectangle) :
    freeSpatialArgument p ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, freeSpatialArgument, Complex.mul_im,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  right
  dsimp [freeParameterRectangle] at hp
  linarith

private theorem free_parameter_mass_bound (m : ℕ) (a : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ freeParameterRectangle) :
    ‖(m : ℂ)-1-freeShiftedQ a p‖ ≤ |(m : ℝ)-1-a|+1 := by
  have he : (m : ℂ)-1-freeShiftedQ a p =
      (((m : ℝ)-1-a : ℝ) : ℂ)+Complex.I*p.1 := by
    simp only [freeShiftedQ, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
    ring
  rw [he]
  have hn := norm_add_le ((((m : ℝ)-1-a : ℝ) : ℂ)) (Complex.I*p.1)
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul] at hn
  exact hn.trans (add_le_add le_rfl hp.1)

private theorem continuousOn_free_regularizedSlowKernel (a : ℝ) (m : ℕ)
    {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun p => regularizedSlowKernel (freeShiftedQ a p) m
      (freeSpatialArgument p) u) freeParameterRectangle := by
  have hq : ContinuousOn (freeShiftedQ a) freeParameterRectangle :=
    (continuous_freeShiftedQ a).continuousOn
  have hx : ContinuousOn freeSpatialArgument freeParameterRectangle :=
    continuous_freeSpatialArgument.continuousOn
  have hx0 (p : ℝ × ℝ) (hp : p ∈ freeParameterRectangle) : freeSpatialArgument p ≠ 0 :=
    Complex.slitPlane_ne_zero (freeSpatialArgument_slit hp)
  have hbase : ContinuousOn (fun p => 1+(u : ℂ)/freeSpatialArgument p)
      freeParameterRectangle := continuousOn_const.add (continuousOn_const.div hx hx0)
  have hexp : ContinuousOn (fun p => (m : ℂ)-1-freeShiftedQ a p) freeParameterRectangle :=
    continuousOn_const.sub hq
  have hp := hbase.cpow hexp (fun p hp =>
    one_add_real_div_mem_slitPlane (freeSpatialArgument p) (by simp [freeSpatialArgument]) hu.le)
  have huq : ContinuousOn (fun p => (u : ℂ)^(freeShiftedQ a p-1)) freeParameterRectangle :=
    (hq.sub continuousOn_const).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  unfold regularizedSlowKernel regularizingBracket
  convert! (continuousOn_const.mul huq).mul (hp.sub continuousOn_const) using 1
  all_goals try with_reducible_and_instances rfl

/-- Joint continuity of the actual integral H, including the q=0 normalization. -/
theorem continuousOn_free_regularizedSlowSolution (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    ContinuousOn (fun p => regularizedSlowSolution (freeShiftedQ a p) m
      (freeSpatialArgument p)) freeParameterRectangle := by
  let M : ℝ := |(m : ℝ)-1-a|+1
  let K : ℝ := M*Real.exp (Real.pi*M)/1*(1+(1:ℝ)⁻¹)^(M+1)
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  have hint : ContinuousOn (fun p => ∫ u : ℝ in Set.Ioi 0,
      regularizedSlowKernel (freeShiftedQ a p) m (freeSpatialArgument p) u)
      freeParameterRectangle := by
    apply continuousOn_of_dominated
      (bound := fun u => K*slowParameterMajorant a a M u)
    · intro p _
      exact (measurable_regularizedSlowKernel _ _ _).aestronglyMeasurable.restrict
    · intro p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      apply regularizedSlowKernel_uniform_spatial_bound (freeShiftedQ a p) m
        (freeSpatialArgument p) a a M 1 hM (by norm_num)
      · simp [freeShiftedQ]
      · simp [freeShiftedQ]
      · exact free_parameter_mass_bound m a hp
      · simp [freeSpatialArgument]
      · simpa [freeSpatialArgument, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.2.1] : 0 ≤ p.2)] using hp.2.1
      · exact hu
    · exact (integrable_slowParameterMajorant a a M (by linarith) le_rfl hM).const_mul K
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact continuousOn_free_regularizedSlowKernel a m hu
  have hq : ContinuousOn (freeShiftedQ a) freeParameterRectangle :=
    (continuous_freeShiftedQ a).continuousOn
  have hx : ContinuousOn freeSpatialArgument freeParameterRectangle :=
    continuous_freeSpatialArgument.continuousOn
  have hpow := hx.cpow hq.neg (fun _ hp => freeSpatialArgument_slit hp)
  have hgamma : ContinuousOn (fun p => (Complex.Gamma (freeShiftedQ a p))⁻¹)
      freeParameterRectangle := Complex.differentiable_one_div_Gamma.continuous.continuousOn.comp
        hq (Set.mapsTo_univ _ _)
  unfold regularizedSlowSolution
  convert! hpow.mul (continuousOn_const.add (hgamma.mul hint)) using 1
  all_goals try with_reducible_and_instances rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner_prep
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option backward.isDefEq.respectTransparency false
open OAI

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.mk.inj_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_setOf_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_setOf_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_setOf_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_setOf_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_setOf_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_setOf_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.setOf_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

set_option backward.isDefEq.respectTransparency false in
theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          rw [← h6, ← h6, ←h6, ← h6]
          exact h4 (Fin.ofNat _ j.1)
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_setOf_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact (hcomp I).mp (h4 ▸ h3)
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end

section
-- module Solutions.OAIQ533NLS.apply_cubical_sperner
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end

section
-- module Solutions.OAIQ533NLS.convex_homeos
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  haveI := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end

section
-- module Solutions.OAIQ533NLS.brouwer
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI



/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ParameterOpenness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Filling an open neighborhood with physical parameters

The finite-dimensional step used in the proof of Theorem `thm:blowup`.
Brouwer's theorem gives a zero for a continuous perturbation of an invertible
linear parameter map when the boundary error is sufficiently small.
-/

open Metric Set

namespace DefocusingNLS

/-- A continuous perturbation of the identity on a ball covers the smaller ball. -/
theorem continuous_perturbation_covers_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r δ : ℝ) (hr : 0 ≤ r)
    (f : closedBall (0 : E) r → E) (hf : Continuous f)
    (herror : ∀ x, ‖f x - x.val‖ ≤ δ) :
    closedBall (0 : E) (r - δ) ⊆ Set.range f := by
  intro z hz
  have hz' : ‖z‖ ≤ r - δ := by simpa using hz
  have hmaps (x : closedBall (0 : E) r) :
      z - (f x - x.val) ∈ closedBall (0 : E) r := by
    have hbound := (norm_sub_le z (f x - x.val)).trans (add_le_add hz' (herror x))
    simpa only [mem_closedBall, dist_zero_right, sub_add_cancel] using hbound
  let T : C(closedBall (0 : E) r, closedBall (0 : E) r) :=
    ⟨fun x => ⟨z - (f x - x.val), hmaps x⟩,
      (continuous_const.sub (hf.sub continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨u, hu⟩ := brouwer_fixed_point (closedBall (0 : E) r)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0, mem_closedBall_self hr⟩ T
  have heq := congrArg (fun x : closedBall (0 : E) r => x.val) hu
  change z - (f u - u.val) = u.val at heq
  refine ⟨u, ?_⟩
  calc
    f u = (f u - u.val) + u.val := (sub_add_cancel _ _).symm
    _ = (f u - u.val) + (z - (f u - u.val)) := by rw [heq]
    _ = z := by abel

/-- The zero-existence specialization used after preconditioning by the
invertible physical-parameter matrix. -/
theorem zero_of_small_continuous_error {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r δ : ℝ) (hr : 0 ≤ r) (hδ : δ ≤ r)
    (f : closedBall (0 : E) r → E) (hf : Continuous f)
    (herror : ∀ x, ‖f x - x.val‖ ≤ δ) :
    ∃ x, f x = 0 := by
  apply continuous_perturbation_covers_ball r δ hr f hf herror
  simpa using (sub_nonneg.mpr hδ : 0 ≤ r - δ)

/-- The version applied to a map close to an invertible physical-parameter
matrix, after multiplication by its inverse. -/
theorem zero_of_near_invertible_linear_map {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : E ≃L[ℝ] E) (r δ : ℝ) (hr : 0 ≤ r) (hδ : δ ≤ r)
    (f : closedBall (0 : E) r → E) (hf : Continuous f)
    (herror : ∀ x, ‖C.symm (f x) - x.val‖ ≤ δ) :
    ∃ x, f x = 0 := by
  obtain ⟨x, hx⟩ := zero_of_small_continuous_error r δ hr hδ
    (fun x => C.symm (f x)) (C.symm.continuous.comp hf) herror
  refine ⟨x, ?_⟩
  simpa using congrArg C hx

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileZeroCriterion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Brouwer's theorem applied to the specific certified central linear map. -/

namespace DefocusingNLS.ProfileCertificate

theorem centralLinearEquiv_inverse_bound (z : ℂ) :
    ‖centralLinearEquiv.symm z‖ ≤ ‖z‖/(48/1000 : ℝ) := by
  have h := central_minimum_stretch (centralLinearEquiv.symm z)
  change (48/1000 : ℝ)*‖centralLinearEquiv.symm z‖ ≤ ‖centralLinearEquiv (centralLinearEquiv.symm z)‖ at h
  rw [centralLinearEquiv.apply_symm_apply] at h
  exact (le_div_iff₀ (by norm_num)).mpr (by nlinarith)

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileProductMatching
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The four-real-dimensional degree step for simultaneous value and slope matching. -/

open Filter
namespace DefocusingNLS.ProfileCertificate

theorem profileProductLinearEquiv_inverse_bound (z : ℂ × ℂ) :
    ‖profileProductLinearEquiv.symm z‖ ≤ ‖z‖/(48/1000 : ℝ) := by
  change max ‖z.1‖ ‖centralLinearEquiv.symm z.2‖ ≤ _
  apply max_le
  · apply (norm_fst_le z).trans
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [norm_nonneg z]
  · exact (centralLinearEquiv_inverse_bound z.2).trans
      ((div_le_div_iff_of_pos_right (by norm_num)).mpr (norm_snd_le z))

theorem zero_of_profile_product_error (f : ProfileMatchingBall → ℂ × ℂ)
    (hf : Continuous f)
    (he : ∀ z, ‖f z-profileProductLinearEquiv z.val‖ ≤ (50/1000000000000 : ℝ)) :
    ∃ z, f z=0 := by
  apply zero_of_near_invertible_linear_map profileProductLinearEquiv (radius : ℝ)
    ((50/1000000000000)/(48/1000)) (by norm_num [radius]) (by norm_num [radius]) f hf
  intro z
  have hid : profileProductLinearEquiv.symm (f z)-z.val=
      profileProductLinearEquiv.symm (f z-profileProductLinearEquiv z.val) := by
    rw [map_sub,profileProductLinearEquiv.symm_apply_apply]
  rw [hid]
  exact (profileProductLinearEquiv_inverse_bound _).trans
    ((div_le_div_iff_of_pos_right (by norm_num)).mpr (he z))

theorem zero_of_profile_product_limit (f : ℕ → ProfileMatchingBall → ℂ × ℂ)
    (hf : ∀ᶠ n in atTop, Continuous (f n))
    (hlim : TendstoUniformly f (fun z => (z.val.1,diskProfile (profileMatchingParameter z))) atTop) :
    ∀ᶠ n in atTop, ∃ z, f n z=0 := by
  have hclose := (Metric.tendstoUniformly_iff.mp hlim)
    (25/1000000000000) (by norm_num)
  filter_upwards [hf,hclose] with n hn he
  apply zero_of_profile_product_error (f n) hn
  intro z
  have herr : ‖(z.val.1,diskProfile (profileMatchingParameter z))-
      profileProductLinearEquiv z.val‖ ≤ (25/1000000000000 : ℝ) := by
    change max ‖z.val.1-z.val.1‖
      ‖diskProfile (profileMatchingParameter z)-centralLinearEquiv z.val.2‖ ≤ _
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    exact (diskProfile_linear_error (profileMatchingParameter z)).le
  have hsmall : ‖f n z-(z.val.1,diskProfile (profileMatchingParameter z))‖ <
      (25/1000000000000 : ℝ) := by
    simpa only [dist_comm,dist_eq_norm] using he z
  have htri := norm_add_le
    (f n z-(z.val.1,diskProfile (profileMatchingParameter z)))
    ((z.val.1,diskProfile (profileMatchingParameter z))-profileProductLinearEquiv z.val)
  rw [sub_add_sub_cancel] at htri
  linarith

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorShootingFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing boundary family on the full compact matching ball. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingExterior_exists :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu n z) n (radialShootingM z)
        (Real.log innerBoundaryRadius) := by
  exact radialExterior_compact_exists radialShootingQ radialShootingM
    continuous_radialShootingQ continuous_radialShootingM (Real.log innerBoundaryRadius)
    (fun z => by simp [radialShootingQ]) radialShooting_free_annulus

theorem radialShootingExterior_continuous :
    ∀ᶠ n in atTop, Continuous (radialShootingExteriorJet n) := by
  filter_upwards [radialShootingExterior_exists] with n hn
  exact continuous_radialExteriorCanonical_boundary n (radialShootingNu n) radialShootingM
    ((continuous_const.mul continuous_radialShootingQ).sub continuous_const)
    continuous_radialShootingM radialShootingM_ne_zero (Real.log innerBoundaryRadius) hn

theorem radialShootingExterior_limit :
    TendstoUniformly radialShootingExteriorJet
      (fun z => radialFreeSlowJet (radialShootingQ z) (radialShootingM z)
        (Real.log innerBoundaryRadius)) atTop := by
  exact radialExterior_compact_boundary_limit radialShootingQ radialShootingM
    continuous_radialShootingQ continuous_radialShootingM (Real.log innerBoundaryRadius)
    (fun z => by simp [radialShootingQ]) radialShooting_free_annulus

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSlowLogarithm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The slow outgoing jet gives the actual physical logarithmic derivative. -/

namespace DefocusingNLS

theorem normalizedSlowFirst_cancel (q : ℂ) (x : ℂ) (hx : x ≠ 0) :
    -2*q*normalizedSlowSolution q 6 x+2*x*normalizedSlowFirst q 6 x=
      2*x*x^q*deriv (regularizedSlowSolution q 6) x := by
  have he : x^(q-1)*x=x^q := by
    calc
      _ = x^(q-1)*x^(1 : ℂ) := by rw [Complex.cpow_one]
      _ = x^((q-1)+1) := (Complex.cpow_add _ _ hx).symm
      _ = _ := by congr 1; ring
  unfold normalizedSlowSolution normalizedSlowFirst
  calc
    _ = 2*q*regularizedSlowSolution q 6 x*(x^(q-1)*x-x^q)+
        2*x*x^q*deriv (regularizedSlowSolution q 6) x := by ring
    _ = _ := by rw [he,sub_self,mul_zero,zero_add]

theorem radialFreeSlow_physical_log (b r : ℝ) (hr : 0 < r) (m : ℂ)
    (hv : (radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1 ≠ 0) :
    ((2*Complex.I*(b : ℂ))*(radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1+
      (radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).2)/
        ((r : ℂ)*(radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1)=
      radialFreeLog b r := by
  let q := -Complex.I*(b : ℂ)
  let x := freeRadialArgument r
  have hx : x ≠ 0 := Complex.slitPlane_ne_zero (freeRadialArgument_mem_slit hr)
  have he : Real.exp (2*Real.log r)=r^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log hr]
    ring
  have harg : radialFreeSlowArgument (Real.log r)=x := by
    simp only [radialFreeSlowArgument,x,freeRadialArgument,he]
  change m*normalizedSlowSolution q 6 (radialFreeSlowArgument (Real.log r)) ≠ 0 at hv
  rw [harg] at hv
  have hm : m ≠ 0 := (mul_ne_zero_iff.mp hv).1
  have hH : regularizedSlowSolution q 6 x ≠ 0 :=
    (mul_ne_zero_iff.mp (show x^q*regularizedSlowSolution q 6 x ≠ 0 from
      (mul_ne_zero_iff.mp hv).2)).2
  have hp : x^q ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2).1
  have hnum : (2*Complex.I*(b : ℂ))*(m*normalizedSlowSolution q 6 x)+
      m*(2*x*normalizedSlowFirst q 6 x)=
      m*(2*x*x^q*deriv (regularizedSlowSolution q 6) x) := by
    calc
      _ = m*(-2*q*normalizedSlowSolution q 6 x+2*x*normalizedSlowFirst q 6 x) := by
        dsimp [q] <;> ring
      _ = _ := by rw [normalizedSlowFirst_cancel q x hx]
  have htan : 2*x=(r : ℂ)*freeRadialTangent r := by
    dsimp [x,freeRadialArgument,freeRadialTangent]
    push_cast
    ring
  change ((2*Complex.I*(b : ℂ))*radialFreeSlowValue q m (Real.log r)+
    radialFreeSlowVelocity q m (Real.log r))/((r : ℂ)*radialFreeSlowValue q m (Real.log r))=_
  unfold radialFreeSlowValue radialFreeSlowVelocity
  rw [harg,hnum]
  rw [radialFreeLog,(radialFreeRaw_hasDerivAt b r hr).deriv]
  change (m*(2*x*x^q*deriv (regularizedSlowSolution q 6) x))/
      ((r : ℂ)*(m*(x^q*regularizedSlowSolution q 6 x)))=
    freeRadialTangent r*deriv (regularizedSlowSolution q 6) x/regularizedSlowSolution q 6 x
  rw [htan]
  field_simp [hm,hp,hH,Complex.ofReal_ne_zero.mpr hr.ne']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexBoundaryConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex boundary jet converges to the prescribed free matching data. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_coupled_complex_boundary_convergence (R l b : ℝ)
    (hRlow : (3+7/10000 : ℝ) ≤ R) (hRu : R ≤ (10/3 : ℝ))
    (hl : (3 : ℝ) ≤ l) (hlR : l < R) (hlwidth : R-l ≤ (1/1000 : ℝ))
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (F G : ℝ → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hFI : ∀ r ∈ Icc l R, F r=1+∫ t in l..r, G t)
    (hGI : ∀ r ∈ Icc l R, G r=∫ t in l..r,
      -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hB : ∀ r ∈ Icc l R, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2)
    (P : ℕ → RadialInnerData) (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (hp : Tendsto (fun n => (P n).p) atTop atTop)
    (hcT : Tendsto (fun n => (P n).c) atTop (𝓝 6))
    (hbT : Tendsto (fun n => (P n).b) atTop (𝓝 b))
    (hloT : Tendsto (fun n => (P n).lo) atTop (𝓝 ‖F R‖)) :
    Tendsto (fun n =>
      let Q := radialPolar (H n) (radialPhase (P n).c (radialClampedAmplitude R (H n)))
      (Q R,deriv Q R)) atTop (𝓝 (F R,G R)) := by
  have hsub := radial_free_modulus_lt_one b l R hb hl hRu hlR.le hlwidth F G hFc hGc hFI hGI hB
  obtain ⟨A,D,hA,hD,hTA,hTD,hcore,hDl,htail⟩ := radial_coupled_C1_core_convergence R l b hRlow hRu
    hl hlR.le hlwidth hb F G hFc hGc hFI hGI hB (hsub R ⟨hlR,le_rfl⟩) P hR H hH hp hcT hbT hloT
  have hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1 := by
    intro r hr
    exact ⟨ge_of_tendsto' (hTA.tendsto_at hr) (fun n =>
      (P n).lo_lower.trans ((hH n).2.2.2.2.1 r hr).1.1),
      le_of_tendsto' (hTA.tendsto_at hr) (fun n => ((hH n).2.2.2.2.1 r hr).1.2)⟩
  have hAD : ∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r := by
    intro r hr
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hTD.mono Ioo_subset_Icc_self)
      (Eventually.of_forall (fun n t _ => ((hH n).1 t).hasDerivAt))
      (fun t ht => hTA.tendsto_at ⟨ht.1.le,ht.2.le⟩) hr
  have hfree := radial_inner_limit_free_equation R P hR H hH hp 6 b (by norm_num) hcT hbT
    A D hA hD hAI hTA hTD
  have hDE : ∀ r ∈ Ioo l R, HasDerivAt D (-11/r*D r-radialAmplitudePotential 6 b A r*A r) r := by
    intro r hr
    apply (hfree r ⟨by linarith [hr.1],hr.2⟩ _).2
    rw [htail ⟨hr.1.le,hr.2.le⟩]
    exact hsub r ⟨hr.1,hr.2.le⟩
  have hid := radial_core_polar_identification R l b hl hlR hRu hlwidth hb A D hA hD
    (fun r hr => lt_of_lt_of_le (by norm_num) (hAI r hr).1) hcore hDl
    (fun r hr => hAD r ⟨by linarith [hr.1],hr.2⟩) hDE F G hFc hGc hFI hGI
  have hconv := radial_reconstruction_C1_convergence R (by linarith)
    (fun n => (P n).c) 6 (fun n => (P n).hc) hcT H A D (fun n => (hH n).1) hA hD
    (fun n r hr => ⟨(P n).lo_lower.trans ((hH n).2.2.2.2.1 r hr).1.1,
      ((hH n).2.2.2.2.1 r hr).1.2⟩) hTA hTD
  have hRmem : R ∈ Icc 0 R := ⟨by linarith,le_rfl⟩
  have hFlim := hconv.1.tendsto_at hRmem
  have hGlim := hconv.2.tendsto_at hRmem
  rw [hid.1 ⟨hlR.le,le_rfl⟩] at hFlim
  rw [hid.2 ⟨hlR.le,le_rfl⟩] at hGlim
  exact hFlim.prodMk_nhds hGlim

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAverageUniform
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform continuity of the regular radial derivative integral, including the origin. -/

open Set Filter MeasureTheory
namespace DefocusingNLS

theorem radialAverage_sub_on (R r : ℝ) (hr : r ∈ Icc 0 R) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R)) :
    radialAverage (fun t => f t-g t) r=radialAverage f r-radialAverage g r := by
  have hm : MapsTo (fun s => r*s) (Icc (0 : ℝ) 1) (Icc 0 R) := by
    intro s hs
    exact ⟨mul_nonneg hr.1 hs.1,(mul_le_of_le_one_right hr.1 hs.2).trans hr.2⟩
  have hfc : ContinuousOn (fun s => f (r*s)*s^11) (Icc (0 : ℝ) 1) :=
    (hf.comp (continuous_const.mul continuous_id).continuousOn hm).mul
      (continuous_id.pow 11).continuousOn
  have hgc : ContinuousOn (fun s => g (r*s)*s^11) (Icc (0 : ℝ) 1) :=
    (hg.comp (continuous_const.mul continuous_id).continuousOn hm).mul
      (continuous_id.pow 11).continuousOn
  unfold radialAverage
  rw [← intervalIntegral.integral_sub
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hfc)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hgc)]
  apply intervalIntegral.integral_congr
  intro s _
  ring

theorem radial_derivative_integral_uniform (R : ℝ) (hR : 0 ≤ R)
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (ht : TendstoUniformlyOn f g atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun i r => r*radialAverage (f i) r)
      (fun r => r*radialAverage g r) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(R+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδε : δ*(R+1)=ε := div_mul_cancel₀ _ (by linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp ht) δ hδ] with i hi r hr
  have ha := radialAverage_norm_le (fun t => f i t-g t) R δ r hr.1 hr.2 (by
    intro t ht
    have hh := (hi t ht).le
    simpa only [dist_comm,dist_eq_norm] using hh)
  rw [radialAverage_sub_on R r hr (f i) g (hf i) hg] at ha
  rw [dist_comm,dist_eq_norm,← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg hr.1]
  have hh := mul_le_mul_of_nonneg_left ha hr.1
  have hrδ := mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ δ/12 by positivity)
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSmallInverseBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The small radial inverse estimate with a nonzero Dirichlet boundary value. -/

open Set
namespace DefocusingNLS

theorem radial_small_inverse_boundary_bound (p : ℕ) (hp : 10 ≤ p) (R M E : ℝ)
    (hR : 1 ≤ R) (hR2 : R^2 ≤ 11) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (V q u : ℝ → ℝ) (hu : Differentiable ℝ u)
    (hdu : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv u) r)
    (hu0 : deriv u 0=0) (huR : |u R| ≤ E)
    (hV : ∀ r ∈ Ioo 0 R, V r ≤ (1/2 : ℝ))
    (hq : ∀ r ∈ Ioo 0 R, 0 ≤ q r)
    (hcore : ∀ r ∈ Ioo 0 R, r ≤ R-7/10000 → (p : ℝ)/5 ≤ q r)
    (hLu : ∀ r ∈ Ioo 0 R, |radialLinearOperator V q u r| ≤ M) :
    ∀ r ∈ Icc 0 R, |u r| ≤ E+(M+E/2)*(10/(p : ℝ)+(8/10000 : ℝ)^2) := by
  let S := radialSmallInverseBarrier p R
  let c := M+E/2
  let W := fun r => E+c*S r
  have hc : 0 ≤ c := by dsimp [c] <;> positivity
  have hS : Differentiable ℝ S :=
    differentiable_radialInverseBarrier _ _ _ _ (by norm_num)
  have hdS : ∀ r, DifferentiableAt ℝ (deriv S) r :=
    fun r => differentiable_deriv_radialInverseBarrier _ _ _ _ (by norm_num) r
  have hW : Differentiable ℝ W := (hS.const_mul c).const_add E
  have hdW : deriv W=fun r => c*deriv S r := by
    funext r
    change deriv (fun t => E+c*S t) r=_
    rw [deriv_const_add,deriv_const_mul_field]
  have hddW : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv W) r := by
    intro r _
    rw [hdW]
    exact (hdS r).const_mul c
  have hW0 : deriv W 0=0 := by
    rw [hdW]
    change c*deriv (radialSmallInverseBarrier p R) 0=0
    rw [radialSmallInverseBarrier_origin p R hR,mul_zero]
  have hOp (r : ℝ) (hr : r ∈ Ioo 0 R) : M ≤ radialLinearOperator V q W r := by
    have hid : radialLinearOperator V q W r=(q r-V r)*E+c*radialLinearOperator V q S r := by
      unfold radialLinearOperator
      rw [hdW,deriv_const_mul_field]
      change -(c*deriv (deriv S) r)-11/r*(c*deriv S r)+(q r-V r)*(E+c*S r)=_
      ring
    rw [hid]
    have hs := radialSmallInverseBarrier_supersolution p hp R V q hV hq hcore r hr
    have he : -(E/2) ≤ (q r-V r)*E := by nlinarith [hV r hr,hq r hr]
    have hh : c ≤ c*radialLinearOperator V q S r := by
      exact le_mul_of_one_le_right hc hs
    calc
      M = -(E/2)+c := by dsimp [c] <;> ring
      _ ≤ _ := add_le_add he hh
  have hWR : E ≤ W R := by
    have hS0 : 0 ≤ S R := (by positivity : 0 ≤ 10/(p : ℝ)).trans
      (radialSmallInverseBarrier_bounds p R R ⟨by linarith,le_rfl⟩).1
    dsimp [W]
    exact le_add_of_nonneg_right (mul_nonneg hc hS0)
  have hup : ∀ r ∈ Icc 0 R, u r ≤ W r :=
    radialLinearOperator_compare R (by linarith) hR2 V q u W hu hW hdu hddW hu0 hW0
      ((le_abs_self _).trans (huR.trans hWR)) hV hq
      (fun r hr => (le_abs_self _).trans ((hLu r hr).trans (hOp r hr)))
  have hneg0 : deriv (fun r => -u r) 0=0 := by
    have hh : deriv (fun r => -u r) 0= -deriv u 0 := deriv.neg
    simpa only [hu0,neg_zero] using hh
  have hdneg : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv (fun r => -u r)) r := by
    intro r hr
    have he : deriv (fun t => -u t)=fun t => -deriv u t := by funext t; exact deriv.neg
    rw [he]
    exact (hdu r hr).neg
  have hdown : ∀ r ∈ Icc 0 R, -u r ≤ W r :=
    radialLinearOperator_compare R (by linarith) hR2 V q (fun r => -u r) W hu.neg hW hdneg hddW
      hneg0 hW0 ((neg_le_abs _).trans (huR.trans hWR)) hV hq (by
        intro r hr
        have he : radialLinearOperator V q (fun r => -u r) r= -radialLinearOperator V q u r := by
          simpa only [neg_one_mul] using radialLinearOperator_const_mul V q u (-1) r
        rw [he]
        exact (neg_le_abs _).trans ((hLu r hr).trans (hOp r hr)))
  intro r hr
  have hbound : |u r| ≤ W r := abs_le.mpr ⟨by linarith [hdown r hr],hup r hr⟩
  apply hbound.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (radialSmallInverseBarrier_bounds p R r hr).2 hc)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoupledParameterBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative parameter continuity of the actual nonlinear inner amplitude. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radial_coupled_parameter_bound (P Q : RadialInnerData)
    (hp : Q.p=P.p) (hR : Q.R=P.R) (H K : ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H)
    (hK : RadialInnerOutputSpec Q.p Q.R Q.lo Q.c Q.b K K) :
    ∀ r ∈ Icc 0 P.R, |H r-K r| ≤ 3*|P.lo-Q.lo|+|P.c-Q.c|+|P.b-Q.b| := by
  have hK' : RadialInnerOutputSpec P.p P.R Q.lo Q.c Q.b K K := by
    simpa only [hp,hR] using hK
  have hHI : ∀ r ∈ Icc 0 P.R, H r ∈ Icc (999/1000 : ℝ) 1 :=
    fun r hr => ⟨P.lo_lower.trans (hH.2.2.2.2.1 r hr).1.1,(hH.2.2.2.2.1 r hr).1.2⟩
  have hKI : ∀ r ∈ Icc 0 P.R, K r ∈ Icc (999/1000 : ℝ) 1 :=
    fun r hr => ⟨Q.lo_lower.trans (hK'.2.2.2.2.1 r hr).1.1,(hK'.2.2.2.2.1 r hr).1.2⟩
  let d : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r => H (radialClamp P.R r)-K (radialClamp P.R r))
    ((hH.1.continuous.comp (continuous_radialClamp P.R)).sub
      (hK'.1.continuous.comp (continuous_radialClamp P.R))) 2 (by
        intro r
        have hr := radialClamp_mem P.R r (by linarith [P.hR])
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(hHI _ hr).1,(hKI _ hr).2],
          by linarith [(hHI _ hr).2,(hKI _ hr).1]⟩)
  have hD : ∀ r ∈ Icc 0 P.R, |H r-K r| ≤ ‖d‖ := by
    intro r hr
    have hh := d.norm_coe_le_norm r
    change ‖H (radialClamp P.R r)-K (radialClamp P.R r)‖ ≤ ‖d‖ at hh
    simpa only [radialClamp_eq P.R r hr,Real.norm_eq_abs] using hh
  let V := radialAmplitudePotential P.c P.b H
  let W := radialAmplitudePotential Q.c Q.b K
  let M := 10*‖d‖+|P.c-Q.c|+|P.b-Q.b|
  let E := |P.lo-Q.lo|
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  have hE : 0 ≤ E := abs_nonneg _
  have hV : ∀ r ∈ Ioo 0 P.R, V r ≤ (1/2 : ℝ) := by
    intro r hr
    exact (radialAmplitudePotential_bounds P.c P.b P.R P.hc P.hb P.hR2 H hH.1.continuous
      hHI r ⟨hr.1.le,hr.2.le⟩).2
  have hW : ∀ r ∈ Ioo 0 P.R, W r ∈ Icc (3/10 : ℝ) (1/2) := by
    intro r hr
    exact radialAmplitudePotential_bounds Q.c Q.b P.R Q.hc Q.hb P.hR2 K hK'.1.continuous
      hKI r ⟨hr.1.le,hr.2.le⟩
  have hVW : ∀ r ∈ Ioo 0 P.R, |V r-W r| ≤ M := by
    intro r hr
    have hi : r ∈ Icc 0 P.R := ⟨hr.1.le,hr.2.le⟩
    have ha := radialAmplitudePotential_difference P.c P.b P.R ‖d‖ P.hc P.hR2
      (norm_nonneg _) H K hH.1.continuous hK'.1.continuous hHI hKI hD r hi
    have hb := radialAmplitudePotential_parameter_difference P.c Q.c P.b Q.b P.R
      P.hc Q.hc P.hR2 K hK'.1.continuous hKI r hi
    exact (abs_sub_le (V r) (radialAmplitudePotential P.c P.b K r) (W r)).trans (by
      dsimp [V,W,M] at *
      linarith)
  have hcoreH := radial_scalar_core_lower P.p (by have := P.hp; omega) P.R P.m P.lo
    P.hR P.hR2 P.hm P.hm1 P.hmp P.hlo H V hH.1 hH.2.1 hH.2.2.2.1.deriv hH.2.2.1
    (fun r hr => by linarith [(hHI r hr).1])
    (fun r hr => ⟨(radialAmplitudePotential_bounds P.c P.b P.R P.hc P.hb P.hR2 H
      hH.1.continuous hHI r ⟨hr.1.le,hr.2.le⟩).1,hV r hr⟩) hH.2.2.2.2.2
  have hcoreK := radial_scalar_core_lower P.p (by have := P.hp; omega) P.R P.m Q.lo
    P.hR P.hR2 P.hm P.hm1 P.hmp Q.hlo K W hK'.1 hK'.2.1 hK'.2.2.2.1.deriv hK'.2.2.1
    (fun r hr => by linarith [(hKI r hr).1]) hW hK'.2.2.2.2.2
  have hd : deriv (H-K)=fun r => deriv H r-deriv K r := by
    funext r
    exact ((hH.1 r).hasDerivAt.sub (hK'.1 r).hasDerivAt).deriv
  have hbound := radial_small_inverse_boundary_bound P.p (by have := P.hp; omega) P.R M E
    P.hR P.hR2 hM hE V (fun r => radialPowerSlope P.p (H r) (K r)) (H-K)
    (hH.1.sub hK'.1) (fun r hr => by rw [hd]; exact (hH.2.1 r hr).sub (hK'.2.1 r hr))
    (by rw [hd]; simp only [hH.2.2.2.1.deriv,hK'.2.2.2.1.deriv,sub_self])
    (by change |H P.R-K P.R| ≤ E; rw [hH.2.2.1,hK'.2.2.1]) hV
    (fun r hr => radialPowerSlope_nonneg P.p _ _
      (by linarith [(hHI r ⟨hr.1.le,hr.2.le⟩).1])
      (by linarith [(hKI r ⟨hr.1.le,hr.2.le⟩).1]))
    (fun r hr hc => by
      have hh := radialPowerSlope_lower P.p P.m (H r) (K r) (by linarith [P.hm])
        (hcoreH r ⟨hr.1.le,hr.2.le⟩ hc) (hcoreK r ⟨hr.1.le,hr.2.le⟩ hc)
      simpa only [P.hmp,mul_one_div] using hh)
    (by
      intro r hr
      rw [radial_scalar_difference_equation P.p V W H K hH.1 hK'.1 r (hH.2.1 r hr)
        (hK'.2.1 r hr) (hH.2.2.2.2.2 r hr) (hK'.2.2.2.2.2 r hr),abs_mul,
        abs_of_nonneg (by linarith [(hKI r ⟨hr.1.le,hr.2.le⟩).1] : 0 ≤ K r)]
      exact (mul_le_mul (hVW r hr) (hKI r ⟨hr.1.le,hr.2.le⟩).2
        (by linarith [(hKI r ⟨hr.1.le,hr.2.le⟩).1]) hM).trans_eq (mul_one M))
  have hsup : ‖d‖ ≤ E+(M+E/2)*(10/(P.p : ℝ)+(8/10000 : ℝ)^2) := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro r
    change ‖H (radialClamp P.R r)-K (radialClamp P.R r)‖ ≤ _
    rw [Real.norm_eq_abs]
    exact hbound _ (radialClamp_mem P.R r (by linarith [P.hR]))
  have hp400 : (400 : ℝ) ≤ P.p := by exact_mod_cast P.hp
  have hθ : 10/(P.p : ℝ)+(8/10000 : ℝ)^2 ≤ (1/20 : ℝ) := by
    have hh : 10/(P.p : ℝ) ≤ (1/40 : ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hsup' : ‖d‖ ≤ E+(M+E/2)/20 := hsup.trans
    (add_le_add le_rfl (by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ M+E/2)))
  intro r hr
  apply (hD r hr).trans
  dsimp [M,E] at hsup' ⊢
  nlinarith [abs_nonneg (P.lo-Q.lo),abs_nonneg (P.c-Q.c),abs_nonneg (P.b-Q.b)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoupledParameterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform fixed-power continuity of the nonlinear inner amplitudes. -/

open Set Filter
namespace DefocusingNLS

theorem radial_coupled_parameter_limit (P : RadialInnerData) (Pn : ℕ → RadialInnerData)
    (hp : ∀ i, (Pn i).p=P.p) (hR : ∀ i, (Pn i).R=P.R)
    (hlo : Tendsto (fun i => (Pn i).lo) atTop (nhds P.lo))
    (hc : Tendsto (fun i => (Pn i).c) atTop (nhds P.c))
    (hb : Tendsto (fun i => (Pn i).b) atTop (nhds P.b))
    (H : ℝ → ℝ) (Hn : ℕ → ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H)
    (hHn : ∀ i, RadialInnerOutputSpec (Pn i).p (Pn i).R (Pn i).lo (Pn i).c (Pn i).b (Hn i) (Hn i)) :
    TendstoUniformlyOn Hn H atTop (Icc 0 P.R) := by
  have hlim : Tendsto (fun i => 3*|P.lo-(Pn i).lo|+|P.c-(Pn i).c|+|P.b-(Pn i).b|)
      atTop (nhds 0) := by
    have hh := (((hlo.const_sub P.lo).abs.const_mul 3).add
      (hc.const_sub P.c).abs).add (hb.const_sub P.b).abs
    simpa only [sub_self,abs_zero,mul_zero,add_zero] using hh
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with i hi r hr
  have he := radial_coupled_parameter_bound P (Pn i) (hp i) (hR i) H (Hn i) hH (hHn i) r hr
  simpa only [Real.dist_eq] using he.trans_lt hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoupledDerivativeParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-power parameter continuity of the actual inner radial derivative. -/

open Set Filter
namespace DefocusingNLS

theorem radial_uniform_fixed_power (R : ℝ) (Hn : ℕ → ℝ → ℝ) (H : ℝ → ℝ)
    (hH : ContinuousOn H (Icc 0 R)) (ht : TendstoUniformlyOn Hn H atTop (Icc 0 R))
    (p : ℕ) : TendstoUniformlyOn (fun i r => (Hn i r)^p) (fun r => (H r)^p) atTop (Icc 0 R) := by
  induction p with
  | zero =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun _ _ _ => by simpa only [pow_zero,dist_self] using hε)
  | succ p ih =>
    simpa only [pow_succ] using radial_uniform_product R _ _ _ _ ih ht (hH.pow p) hH

theorem radial_coupled_derivative_parameter_limit (P : RadialInnerData) (Pn : ℕ → RadialInnerData)
    (hp : ∀ i, (Pn i).p=P.p) (hR : ∀ i, (Pn i).R=P.R)
    (hlo : Tendsto (fun i => (Pn i).lo) atTop (nhds P.lo))
    (hc : Tendsto (fun i => (Pn i).c) atTop (nhds P.c))
    (hb : Tendsto (fun i => (Pn i).b) atTop (nhds P.b))
    (H : ℝ → ℝ) (Hn : ℕ → ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H)
    (hHn : ∀ i, RadialInnerOutputSpec (Pn i).p (Pn i).R (Pn i).lo (Pn i).c (Pn i).b (Hn i) (Hn i)) :
    TendstoUniformlyOn (fun i => deriv (Hn i)) (deriv H) atTop (Icc 0 P.R) := by
  have hA := radial_coupled_parameter_limit P Pn hp hR hlo hc hb H Hn hH hHn
  have hHI : ∀ r ∈ Icc 0 P.R, H r ∈ Icc (999/1000 : ℝ) 1 :=
    fun r hr => ⟨P.lo_lower.trans (hH.2.2.2.2.1 r hr).1.1,(hH.2.2.2.2.1 r hr).1.2⟩
  have hHnI : ∀ i r, r ∈ Icc 0 P.R → Hn i r ∈ Icc (999/1000 : ℝ) 1 := by
    intro i r hr
    have hr' : r ∈ Icc 0 (Pn i).R := by simpa only [hR i] using hr
    exact ⟨(Pn i).lo_lower.trans ((hHn i).2.2.2.2.1 r hr').1.1,
      ((hHn i).2.2.2.2.1 r hr').1.2⟩
  have hV := radialAmplitudePotential_uniform_convergence P.R P.hR2
    (fun i => (Pn i).c) (fun i => (Pn i).b) P.c P.b (fun i => (Pn i).hc) P.hc hc hb
    Hn H (fun i => (hHn i).1.continuous) hH.1.continuous hHnI hHI hA
  have hVC := continuousOn_radialAmplitudePotential P.c P.b P.R H hH.1.continuous
    (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hHI r hr).1))
  have hVnC (i : ℕ) := continuousOn_radialAmplitudePotential (Pn i).c (Pn i).b P.R
    (Hn i) (hHn i).1.continuous
    (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hHnI i r hr).1))
  have hF := (radial_uniform_fixed_power P.R Hn H hH.1.continuous.continuousOn hA P.p).sub
    (radial_uniform_product P.R _ Hn _ H hV hA hVC hH.1.continuous.continuousOn)
  have hAvg := radial_derivative_integral_uniform P.R (by linarith [P.hR])
    (fun i r => (Hn i r)^P.p-radialAmplitudePotential (Pn i).c (Pn i).b (Hn i) r*Hn i r)
    (fun r => (H r)^P.p-radialAmplitudePotential P.c P.b H r*H r)
    (fun i => ((hHn i).1.continuous.pow P.p).continuousOn.sub
      ((hVnC i).mul (hHn i).1.continuous.continuousOn))
    ((hH.1.continuous.pow P.p).continuousOn.sub (hVC.mul hH.1.continuous.continuousOn)) hF
  apply (hAvg.congr ?_).congr_right
  · intro r hr
    exact (radial_inner_integral_formula P H hH r hr).symm
  · exact Eventually.of_forall (fun i r hr => by
      have hr' : r ∈ Icc 0 (Pn i).R := by simpa only [hR i] using hr
      simpa only [hp i] using (radial_inner_integral_formula (Pn i) (Hn i) (hHn i) r hr').symm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoupledComplexParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual complex inner boundary jet at a fixed power. -/

open Set Filter
namespace DefocusingNLS

theorem radial_coupled_complex_parameter_limit (P : RadialInnerData) (Pn : ℕ → RadialInnerData)
    (hp : ∀ i, (Pn i).p=P.p) (hR : ∀ i, (Pn i).R=P.R)
    (hlo : Tendsto (fun i => (Pn i).lo) atTop (nhds P.lo))
    (hc : Tendsto (fun i => (Pn i).c) atTop (nhds P.c))
    (hb : Tendsto (fun i => (Pn i).b) atTop (nhds P.b))
    (H : ℝ → ℝ) (Hn : ℕ → ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H)
    (hHn : ∀ i, RadialInnerOutputSpec (Pn i).p (Pn i).R (Pn i).lo (Pn i).c (Pn i).b (Hn i) (Hn i)) :
    Tendsto (fun i =>
      let Q := radialPolar (Hn i) (radialPhase (Pn i).c (radialClampedAmplitude P.R (Hn i)))
      (Q P.R,deriv Q P.R)) atTop
      (nhds (radialPolar H (radialPhase P.c (radialClampedAmplitude P.R H)) P.R,
        deriv (radialPolar H (radialPhase P.c (radialClampedAmplitude P.R H))) P.R)) := by
  have hA := radial_coupled_parameter_limit P Pn hp hR hlo hc hb H Hn hH hHn
  have hD := radial_coupled_derivative_parameter_limit P Pn hp hR hlo hc hb H Hn hH hHn
  have hHI : ∀ r ∈ Icc 0 P.R, H r ∈ Icc (999/1000 : ℝ) 1 :=
    fun r hr => ⟨P.lo_lower.trans (hH.2.2.2.2.1 r hr).1.1,(hH.2.2.2.2.1 r hr).1.2⟩
  have hHnI : ∀ i r, r ∈ Icc 0 P.R → Hn i r ∈ Icc (999/1000 : ℝ) 1 := by
    intro i r hr
    have hr' : r ∈ Icc 0 (Pn i).R := by simpa only [hR i] using hr
    exact ⟨(Pn i).lo_lower.trans ((hHn i).2.2.2.2.1 r hr').1.1,
      ((hHn i).2.2.2.2.1 r hr').1.2⟩
  have hv := radial_phase_speed_uniform P.R (fun i => (Pn i).c) P.c
    (fun i => (Pn i).hc) hc Hn H (fun i => (hHn i).1.continuous) hH.1.continuous hHnI hHI hA
  have hφ := radial_phase_clamped_uniform P.R (by linarith [P.hR]) (fun i => (Pn i).c) P.c
    (fun i => (Pn i).hc) hc Hn H (fun i => (hHn i).1.continuous) hH.1.continuous hHnI hHI hA
  have hr : P.R ∈ Icc 0 P.R := ⟨by linarith [P.hR],le_rfl⟩
  let J : ℝ × ℝ × ℝ × ℝ → ℂ × ℂ := fun z =>
    ((z.1 : ℂ)*Complex.exp (Complex.I*(z.2.2.2 : ℂ)),
      ((z.2.1 : ℂ)+Complex.I*(z.1 : ℂ)*(z.2.2.1 : ℂ))*Complex.exp (Complex.I*(z.2.2.2 : ℂ)))
  have hJ : Continuous J := by dsimp [J]; fun_prop
  have hh := hJ.continuousAt.tendsto.comp
    ((hA.tendsto_at hr).prodMk_nhds ((hD.tendsto_at hr).prodMk_nhds
      ((hv.tendsto_at hr).prodMk_nhds (hφ.tendsto_at hr))))
  have hdn (i : ℕ) : deriv (radialPolar (Hn i)
      (radialPhase (Pn i).c (radialClampedAmplitude P.R (Hn i)))) P.R=
      radialPolarSlope (Hn i) (deriv (Hn i)) (radialPhaseSpeed (Pn i).c (Hn i))
        (radialPhase (Pn i).c (radialClampedAmplitude P.R (Hn i))) P.R := by
    simpa only [hR i] using radial_coupled_polar_deriv (Pn i) (Hn i) (hHn i) P.R
      (by simpa only [hR i] using hr)
  dsimp only
  simp only [hdn,radial_coupled_polar_deriv P H hH P.R hr]
  simpa only [J,radialPolar,radialPolarSlope] using! hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerShootingFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical nonlinear inner family and its continuous complex boundary map. -/

open Set Filter
namespace DefocusingNLS

theorem continuous_radialShootingInnerBoundary (n : ℕ) :
    Continuous (radialShootingInnerBoundary n) := by
  apply SeqContinuous.continuous
  intro w w₀ hw
  have hlo : Tendsto (fun i => (radialShootingInnerData n (w i)).lo) atTop
      (nhds (radialShootingInnerData n w₀).lo) := by
    simpa only [radialShootingInnerData_lo] using!
      continuous_radialFreeInner_boundary.fst.norm.continuousAt.tendsto.comp hw
  have hc : Tendsto (fun i => (radialShootingInnerData n (w i)).c) atTop
      (nhds (radialShootingInnerData n w₀).c) := by
    simp only [radialShootingInnerData_c]
    exact tendsto_const_nhds
  have hbc : Continuous radialShootingB := by unfold radialShootingB; fun_prop
  have hb : Tendsto (fun i => (radialShootingInnerData n (w i)).b) atTop
      (nhds (radialShootingInnerData n w₀).b) := by
    simpa only [radialShootingInnerData_b] using! hbc.continuousAt.tendsto.comp hw
  have hh := radial_coupled_complex_parameter_limit (radialShootingInnerData n w₀)
    (fun i => radialShootingInnerData n (w i))
    (fun i => by rw [radialShootingInnerData_p,radialShootingInnerData_p])
    (fun i => by rw [radialShootingInnerData_R,radialShootingInnerData_R]) hlo hc hb
    (radialShootingInnerAmplitude n w₀) (fun i => radialShootingInnerAmplitude n (w i))
    (radialShootingInnerAmplitude_spec n w₀) (fun i => radialShootingInnerAmplitude_spec n (w i))
  simpa only [radialShootingInnerData_R,radialShootingInnerBoundary,radialShootingInnerComplex] using! hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerShootingLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the actual nonlinear inner boundary jet on the shooting disk. -/

open Set Filter
namespace DefocusingNLS

theorem radialShootingInner_subsequence_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (w : ℕ → RadialShootingDisk) (w₀ : RadialShootingDisk)
    (hw : Tendsto w atTop (nhds w₀)) :
    Tendsto (fun i => radialShootingInnerBoundary (s i) (w i)) atTop
      (nhds (radialFreeInnerJet w₀ innerBoundaryRadius)) := by
  have hsn : Tendsto (fun i => s i+radialInnerShootingThreshold) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hs.tendsto_atTop
  have hp : Tendsto (fun i => (radialShootingInnerData (s i) (w i)).p) atTop atTop := by
    simp only [radialShootingInnerData_p]
    exact tendsto_atTop_mono (fun i => by omega) hs.tendsto_atTop
  have hc : Tendsto (fun i => (radialShootingInnerData (s i) (w i)).c) atTop (nhds 6) := by
    simp only [radialShootingInnerData_c]
    have ht := ((tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (nhds 0)).comp hsn).const_sub 6
    simpa only [Function.comp_def,sub_zero] using ht
  have hbc : Continuous radialShootingB := by unfold radialShootingB; fun_prop
  have hb : Tendsto (fun i => (radialShootingInnerData (s i) (w i)).b) atTop
      (nhds (radialShootingB w₀)) := by
    simpa only [radialShootingInnerData_b] using! hbc.continuousAt.tendsto.comp hw
  have hlo : Tendsto (fun i => (radialShootingInnerData (s i) (w i)).lo) atTop
      (nhds ‖(radialFreeInnerJet w₀ innerBoundaryRadius).1‖) := by
    simpa only [radialShootingInnerData_lo] using!
      continuous_radialFreeInner_boundary.fst.norm.continuousAt.tendsto.comp hw
  obtain ⟨hb₀,hR₀,hu,hlu,hwidth,hshell⟩ := radialShooting_geometry w₀
  have hslt : radialShootingR w₀ < innerBoundaryRadius := by linarith [hshell.1]
  obtain ⟨hJ,hFI,hGI,hbound,_⟩ := radialFreeInnerJet_spec w₀
  have hconv := radial_coupled_complex_boundary_convergence innerBoundaryRadius (radialShootingR w₀)
    (radialShootingB w₀) innerBoundaryRadius_lower hu hR₀ hslt hwidth hb₀
    (fun r => (radialFreeInnerJet w₀ r).1) (fun r => (radialFreeInnerJet w₀ r).2)
    hJ.fst hJ.snd hFI hGI (fun r _ => hbound r)
    (fun i => radialShootingInnerData (s i) (w i)) (fun i => radialShootingInnerData_R (s i) (w i))
    (fun i => radialShootingInnerAmplitude (s i) (w i))
    (fun i => by simpa only [radialShootingInnerData_R] using
      radialShootingInnerAmplitude_spec (s i) (w i)) hp hc hb hlo
  simpa only [radialShootingInnerBoundary,radialShootingInnerComplex] using! hconv

theorem radialShootingInner_uniform_limit :
    TendstoUniformly radialShootingInnerBoundary
      (fun w => radialFreeInnerJet w innerBoundaryRadius) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra h
  obtain ⟨s,hs,w,w₀,hw,hbad⟩ := radial_compact_bad_subsequence
    (fun n w => dist (radialFreeInnerJet w innerBoundaryRadius) (radialShootingInnerBoundary n w) < ε) h
  have hI := radialShootingInner_subsequence_limit s hs w w₀ hw
  have hF := continuous_radialFreeInner_boundary.continuousAt.tendsto.comp hw
  have hd : Tendsto (fun i => dist (radialShootingInnerBoundary (s i) (w i))
      (radialFreeInnerJet (w i) innerBoundaryRadius)) atTop (nhds 0) := by
    simpa only [dist_self] using! hI.dist hF
  obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact hbad i (by simpa only [dist_comm] using hi)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWronskian
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact Wronskian transport for the free radial matching equation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_free_wronskian_derivative (b r : ℝ) (F F₁ G G₁ : ℝ → ℂ)
    (hF : HasDerivAt F (F₁ r) r) (hG : HasDerivAt G (G₁ r) r)
    (hF₁ : HasDerivAt F₁ (-radialFreeCoefficient r*F₁ r-(b : ℂ)*F r) r)
    (hG₁ : HasDerivAt G₁ (-radialFreeCoefficient r*G₁ r-(b : ℂ)*G r) r) :
    HasDerivAt (fun t => F t*G₁ t-F₁ t*G t)
      (-radialFreeCoefficient r*(F r*G₁ r-F₁ r*G r)) r := by
  convert (hF.mul hG₁).sub (hF₁.mul hG) using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem radial_free_weighted_wronskian_derivative (b r : ℝ) (hr : r ≠ 0)
    (F F₁ G G₁ : ℝ → ℂ)
    (hF : HasDerivAt F (F₁ r) r) (hG : HasDerivAt G (G₁ r) r)
    (hF₁ : HasDerivAt F₁ (-radialFreeCoefficient r*F₁ r-(b : ℂ)*F r) r)
    (hG₁ : HasDerivAt G₁ (-radialFreeCoefficient r*G₁ r-(b : ℂ)*G r) r) :
    HasDerivAt (fun t => (t^11 : ℝ)*Complex.exp (Complex.I*(t^2/4 : ℝ))*
      (F t*G₁ t-F₁ t*G t)) 0 r := by
  have hw := radial_free_wronskian_derivative b r F F₁ G G₁ hF hG hF₁ hG₁
  have hp := ((hasDerivAt_id r).pow 11).ofReal_comp
  have hq := ((((hasDerivAt_id r).pow 2).div_const 4).ofReal_comp.const_mul Complex.I).cexp
  refine ((hp.mul hq).mul hw).congr_deriv (Eq.symm ?_)
  · simp only [Pi.pow_apply,Pi.mul_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one,radialFreeCoefficient]
    push_cast
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    field_simp
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeMatchingWronskian
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact free logarithmic mismatch at the fixed matching radius. -/

open Set MeasureTheory Filter
namespace DefocusingNLS

theorem radialFreeInnerJet_hasDerivAt (w : RadialShootingDisk) (r : ℝ)
    (hr : r ∈ Ioo (radialShootingR w) innerBoundaryRadius) :
    HasDerivAt (fun t => (radialFreeInnerJet w t).1) (radialFreeInnerJet w r).2 r ∧
    HasDerivAt (fun t => (radialFreeInnerJet w t).2)
      (-radialFreeCoefficient r*(radialFreeInnerJet w r).2-
        (radialShootingB w : ℂ)*(radialFreeInnerJet w r).1) r := by
  obtain ⟨hJ,hFI,hGI,_⟩ := radialFreeInnerJet_spec w
  have he : ∀ᶠ t in nhds r, t ∈ Icc (radialShootingR w) innerBoundaryRadius :=
    mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self
  have hi := (hJ.snd.integral_hasStrictDerivAt (radialShootingR w) r).hasDerivAt
  have hc := (radialFreeField_continuousOn_curve (radialShootingB w)
    (radialShootingR w) innerBoundaryRadius
    (by linarith [(radialShooting_geometry w).2.1]) (radialFreeInnerJet w) hJ).snd
  have hc' := hc.continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hint : IntervalIntegrable (fun t => -radialFreeCoefficient t*(radialFreeInnerJet w t).2-
      (radialShootingB w : ℂ)*(radialFreeInnerJet w t).1) volume (radialShootingR w) r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1.le
      (hc.mono (fun t ht => ⟨ht.1,ht.2.trans hr.2.le⟩))
  refine ⟨?_,?_⟩
  · exact (hi.const_add 1).congr_of_eventuallyEq (he.mono (fun t ht => hFI t ht))
  · exact (intervalIntegral.integral_hasDerivAt_right hint
      ⟨Icc (radialShootingR w) innerBoundaryRadius,Icc_mem_nhds hr.1 hr.2,
        hc.aestronglyMeasurable measurableSet_Icc⟩ hc').congr_of_eventuallyEq
      (he.mono (fun t ht => hGI t ht))

theorem radialFreeInner_logarithmic_mismatch (w : RadialShootingDisk) :
    (radialFreeInnerJet w innerBoundaryRadius).2/(radialFreeInnerJet w innerBoundaryRadius).1-
      radialFreeLog (radialShootingB w) innerBoundaryRadius=
      radialFreeMatchingFactor w*ProfileCertificate.diskProfile w := by
  let R := radialShootingR w
  let B := innerBoundaryRadius
  let F := fun r => (radialFreeInnerJet w r).1
  let D := fun r => (radialFreeInnerJet w r).2
  let G := radialFreeRaw (radialShootingB w)
  have hR : 0 < R := by dsimp [R] <;> linarith [(radialShooting_geometry w).2.1]
  have hRB : R ≤ B := (radialShooting_geometry w).2.2.2.1
  have hFc : Continuous F := (radialFreeInnerJet_spec w).1.fst
  have hDc : Continuous D := (radialFreeInnerJet_spec w).1.snd
  have hG (r : ℝ) (hr : r ∈ Icc R B) : HasDerivAt G (deriv G r) r :=
    (radialFreeRaw_hasDerivAt (radialShootingB w) r (hR.trans_le hr.1)).differentiableAt.hasDerivAt
  have hD (r : ℝ) (hr : r ∈ Icc R B) :=
    radialFreeRaw_hasDerivAt_deriv (radialShootingB w) r (hR.trans_le hr.1)
  have hc : ContinuousOn (fun t => (t^11 : ℝ)*Complex.exp (Complex.I*(t^2/4 : ℝ))*
      (F t*deriv G t-D t*G t)) (Icc R B) := by
    have hGc : ContinuousOn G (Icc R B) := fun r hr => (hG r hr).continuousAt.continuousWithinAt
    have hDGc : ContinuousOn (deriv G) (Icc R B) := fun r hr => (hD r hr).continuousAt.continuousWithinAt
    exact ((Complex.continuous_ofReal.comp (continuous_id.pow 11)).continuousOn.mul
      (by fun_prop)).mul ((hFc.continuousOn.mul hDGc).sub (hDc.continuousOn.mul hGc))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRB hc
    (fun t ht => radial_free_weighted_wronskian_derivative (radialShootingB w) t
      (ne_of_gt (hR.trans ht.1)) F D G (deriv G)
      (radialFreeInnerJet_hasDerivAt w t ht).1 (hG t ⟨ht.1.le,ht.2.le⟩)
      (radialFreeInnerJet_hasDerivAt w t ht).2 (hD t ⟨ht.1.le,ht.2.le⟩))
    (continuous_const.intervalIntegrable R B)
  rw [intervalIntegral.integral_zero] at he
  have hF0 : F R=1 := by simpa [F,R] using (radialFreeInnerJet_spec w).2.1 R ⟨le_rfl,hRB⟩
  have hD0 : D R=0 := by simpa [D,R] using (radialFreeInnerJet_spec w).2.2.1 R ⟨le_rfl,hRB⟩
  have hGR : G R ≠ 0 := radialShootingRaw_ne_zero w R le_rfl
  have hGB : G B ≠ 0 := radialShootingRaw_ne_zero w B hRB
  have hFB : F B ≠ 0 := radialFreeInner_boundary_ne_zero w
  have hZ : 0 ≤ radialShootingZ w := by
    have hh := (ProfileCertificate.disk_coordinates w).2
    dsimp [radialShootingZ]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hh ⊢
    linarith [(abs_le.mp hh).1]
  have hsq : R^2/4=radialShootingZ w := freeProfileRadius_sq hZ
  have hlog := radialFreeLog_eq_j (radialShootingB w) R hR
  rw [hsq] at hlog
  change deriv G R/G R=Complex.I*(R/2 : ℝ)*ProfileCertificate.diskProfile w at hlog
  have hdR := (div_eq_iff hGR).mp hlog
  simp only [hF0,hD0,one_mul,zero_mul,sub_zero] at he
  rw [hdR] at he
  change D B/F B-deriv G B/G B=_
  unfold radialFreeMatchingFactor
  change D B/F B-deriv G B/G B=
    (-((R^11 : ℝ) : ℂ)*Complex.exp (Complex.I*(R^2/4 : ℝ))*(Complex.I*(R/2 : ℝ))*G R/
      (((B^11 : ℝ) : ℂ)*Complex.exp (Complex.I*(B^2/4 : ℝ))*F B*G B))*_
  have hB : ((B^11 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by dsimp [B] <;> linarith [innerBoundaryRadius_bounds.1]))
  field_simp [hFB,hGB,hB,Complex.exp_ne_zero]
  linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchingFactorContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the nonzero Wronskian normalization on the certified disk. -/

namespace DefocusingNLS

theorem continuous_radialShootingRaw_radius :
    Continuous (fun w : RadialShootingDisk =>
      radialFreeRaw (radialShootingB w) (radialShootingR w)) := by
  have hp : Continuous (fun w : RadialShootingDisk => (radialShootingB w,radialShootingZ w)) := by
    unfold radialShootingB radialShootingZ
    fun_prop
  have hm (w : RadialShootingDisk) : (radialShootingB w,radialShootingZ w) ∈ freeParameterRectangle := by
    have hb := (radialShooting_geometry w).1
    have hz := (ProfileCertificate.disk_coordinates w).2
    dsimp [freeParameterRectangle,radialShootingZ]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hz ⊢
    exact ⟨by rw [abs_of_pos (by linarith [hb.1])]; linarith [hb.2],
      by linarith [(abs_le.mp hz).1],by linarith [(abs_le.mp hz).2]⟩
  have h := (continuousOn_free_regularizedSlowSolution 0 (by norm_num) 6).comp_continuous hp hm
  have he (w : RadialShootingDisk) : (radialShootingR w)^2/4=radialShootingZ w :=
    freeProfileRadius_sq (by have hh := (hm w).2.1; linarith)
  simpa only [Function.comp_def,radialFreeRaw,freeRadialArgument,he,freeShiftedQ,freeSpatialArgument,
    Complex.ofReal_zero,zero_sub,neg_mul] using! h

theorem continuous_radialShootingRaw_boundary :
    Continuous (fun w : RadialShootingDisk =>
      radialFreeRaw (radialShootingB w) innerBoundaryRadius) := by
  have hp : Continuous (fun w : RadialShootingDisk =>
      (radialShootingB w,innerBoundaryRadius^2/4)) := by
    unfold radialShootingB
    fun_prop
  have hm (w : RadialShootingDisk) :
      (radialShootingB w,innerBoundaryRadius^2/4) ∈ freeParameterRectangle := by
    have hb := (radialShooting_geometry w).1
    have hl : (3 : ℝ) ≤ innerBoundaryRadius :=
      (radialShooting_geometry w).2.1.trans (radialShooting_geometry w).2.2.2.1
    have hu := (radialShooting_geometry w).2.2.1
    exact ⟨by rw [abs_of_pos (by linarith [hb.1])]; linarith [hb.2],
      by nlinarith,by nlinarith⟩
  have h := (continuousOn_free_regularizedSlowSolution 0 (by norm_num) 6).comp_continuous hp hm
  simpa only [Function.comp_def,radialFreeRaw,freeRadialArgument,freeShiftedQ,freeSpatialArgument,
    Complex.ofReal_zero,zero_sub,neg_mul] using! h

theorem continuous_radialFreeMatchingFactor : Continuous radialFreeMatchingFactor := by
  have hR : Continuous radialShootingR := by unfold radialShootingR radialShootingZ; fun_prop
  have hnum : Continuous (fun w : RadialShootingDisk =>
      -((radialShootingR w)^11 : ℝ)*Complex.exp (Complex.I*((radialShootingR w)^2/4 : ℝ))*
        (Complex.I*(radialShootingR w/2 : ℝ))*radialFreeRaw (radialShootingB w) (radialShootingR w)) := by
    apply Continuous.mul _ continuous_radialShootingRaw_radius
    fun_prop
  have hden : Continuous (fun w : RadialShootingDisk =>
      (((innerBoundaryRadius^11 : ℝ) : ℂ)*Complex.exp (Complex.I*(innerBoundaryRadius^2/4 : ℝ)))*
        (radialFreeInnerJet w innerBoundaryRadius).1*radialFreeRaw (radialShootingB w) innerBoundaryRadius) :=
    ((continuous_const.mul continuous_radialFreeInner_boundary.fst).mul
    continuous_radialShootingRaw_boundary)
  exact hnum.div hden (fun w => mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (pow_ne_zero _ (by linarith [innerBoundaryRadius_bounds.1]))) (Complex.exp_ne_zero _))
        (radialFreeInner_boundary_ne_zero w))
    (radialShootingRaw_ne_zero w _ (radialShooting_geometry w).2.2.2.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchingMap
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The simultaneous nonlinear boundary-value and logarithmic-slope matching map. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

theorem continuousAt_radialMatchingTransform (z : ProfileMatchingBall) (e : ℝ)
    (I E : ℂ × ℂ) (hI : I.1 ≠ 0) (hE : E.1 ≠ 0) :
    ContinuousAt
      (fun t : ProfileMatchingBall × ℝ × (ℂ × ℂ) × (ℂ × ℂ) =>
        radialMatchingTransform t.1 t.2.1 t.2.2.1 t.2.2.2) (z,e,I,E) := by
  have hν : Continuous (fun t : ProfileMatchingBall × ℝ × (ℂ × ℂ) × (ℂ × ℂ) =>
      radialMatchingNu t.1 t.2.1) := by
    unfold radialMatchingNu radialShootingB profileMatchingParameter
    fun_prop
  have hK := continuous_radialFreeMatchingFactor.comp
    (continuous_profileMatchingParameter.comp
      (continuous_fst : Continuous (fun t : ProfileMatchingBall × ℝ × (ℂ × ℂ) × (ℂ × ℂ) => t.1)))
  have hB : (innerBoundaryRadius : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [innerBoundaryRadius_bounds.1])
  unfold radialMatchingTransform
  apply ContinuousAt.prodMk
  · fun_prop
  · exact ((continuous_snd.snd.fst.snd.continuousAt.div
      continuous_snd.snd.fst.fst.continuousAt hI).sub
      (((hν.continuousAt.mul continuous_snd.snd.snd.fst.continuousAt).add
        continuous_snd.snd.snd.snd.continuousAt).div
          (continuousAt_const.mul continuous_snd.snd.snd.fst.continuousAt) (mul_ne_zero hB hE))).div
      hK.continuousAt (radialFreeMatchingFactor_ne_zero (profileMatchingParameter z))

theorem radialShootingFreeJet_ne_zero (z : ProfileMatchingBall) :
    (radialFreeSlowJet (radialShootingQ z) (radialShootingM z)
      (Real.log innerBoundaryRadius)).1 ≠ 0 := by
  intro he
  have h := radialShooting_free_value z
  change Complex.exp _*(radialFreeSlowJet (radialShootingQ z) (radialShootingM z)
    (Real.log innerBoundaryRadius)).1=radialShootingValue z at h
  rw [he,mul_zero] at h
  exact (norm_pos_iff.mp (radialShootingValue_norm z).1) h.symm

theorem continuous_radialShootingFreeJet :
    Continuous (fun z : ProfileMatchingBall =>
      radialFreeSlowJet (radialShootingQ z) (radialShootingM z) (Real.log innerBoundaryRadius)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (continuousAt_radialFreeSlowJet_parameter _ _ (by simp [radialShootingQ]) _).comp
    (f := fun z => (radialShootingQ z,radialShootingM z)) (x := z)
    (continuous_radialShootingQ.prodMk continuous_radialShootingM).continuousAt

theorem radialMatchingTransform_free (z : ProfileMatchingBall) :
    radialMatchingTransform z 0
      (radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius)
      (radialFreeSlowJet (radialShootingQ z) (radialShootingM z)
        (Real.log innerBoundaryRadius))=(z.val.1,diskProfile (profileMatchingParameter z)) := by
  have hν : radialMatchingNu z 0=2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
    simp only [radialMatchingNu,Complex.ofReal_zero,sub_zero]
  have hlog := radialFreeSlow_physical_log (radialShootingB (profileMatchingParameter z))
    innerBoundaryRadius (by linarith [innerBoundaryRadius_bounds.1]) (radialShootingM z)
    (radialShootingFreeJet_ne_zero z)
  apply Prod.ext
  · change 100*(Complex.exp _*_ - _)=z.val.1
    rw [hν]
    simp only [radialFreeSlowJet]
    rw [radialShooting_free_value]
    unfold radialShootingValue
    ring
  · change (_-_)/_=diskProfile _
    rw [hν]
    unfold radialShootingQ
    rw [hlog,radialFreeInner_logarithmic_mismatch]
    exact mul_div_cancel_left₀ _ (radialFreeMatchingFactor_ne_zero _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchingLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform nonlinear matching and existence of matching parameters at every large power. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

private theorem radial_uniform_pair {K E F : Type*} [MetricSpace E] [MetricSpace F]
    (f : ℕ → K → E) (g : K → E) (h : ℕ → K → F) (j : K → F)
    (hf : TendstoUniformly f g atTop) (hh : TendstoUniformly h j atTop) :
    TendstoUniformly (fun n x => (f n x,h n x)) (fun x => (g x,j x)) atTop := by
  rw [Metric.tendstoUniformly_iff] at hf hh ⊢
  intro ε hε
  filter_upwards [hf ε hε,hh ε hε] with n hn hj x
  change max (dist (g x) (f n x)) (dist (j x) (h n x)) < ε
  exact max_lt (hn x) (hj x)

theorem radialMatchingMap_continuous : ∀ᶠ n in atTop, Continuous (radialMatchingMap n) := by
  have hs : Tendsto (fun n : ℕ => n+radialInnerShootingThreshold) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  filter_upwards [hs.eventually radialShootingExterior_continuous,
    hs.eventually radialShootingExterior_exists] with n hE hX
  apply continuous_iff_continuousAt.mpr
  intro z
  have hI := (continuous_radialShootingInnerBoundary n).comp continuous_profileMatchingParameter
  have hZE : (radialShootingExteriorJet (n+radialInnerShootingThreshold) z).1 ≠ 0 :=
    ((radialExteriorCanonical_spec (hX z)).2.2 (Real.log innerBoundaryRadius) le_rfl).1
  exact (continuousAt_radialMatchingTransform z _ _ _
    (radialShootingInnerBoundary_ne_zero n (profileMatchingParameter z)) hZE).comp
      (f := fun z => (z,1/((n+radialInnerShootingThreshold : ℕ) : ℝ),
        radialShootingInnerBoundary n (profileMatchingParameter z),
        radialShootingExteriorJet (n+radialInnerShootingThreshold) z)) (x := z)
      (continuous_id.prodMk (continuous_const.prodMk (hI.prodMk hE))).continuousAt

theorem radialMatchingMap_limit :
    TendstoUniformly radialMatchingMap
      (fun z => (z.val.1,diskProfile (profileMatchingParameter z))) atTop := by
  let I₀ := fun z : ProfileMatchingBall => radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius
  let E₀ := fun z : ProfileMatchingBall => radialFreeSlowJet (radialShootingQ z) (radialShootingM z)
    (Real.log innerBoundaryRadius)
  have hs : Tendsto (fun n : ℕ => n+radialInnerShootingThreshold) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  have hε : TendstoUniformly
      (fun n (_ : ProfileMatchingBall) => 1/((n+radialInnerShootingThreshold : ℕ) : ℝ))
      (fun _ => (0 : ℝ)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    have ht := (tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (nhds 0)).comp hs
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp ht) ε hε] with n hn z
    simpa only [Function.comp_def,dist_comm] using hn
  have hI : TendstoUniformly (fun n z => radialShootingInnerBoundary n (profileMatchingParameter z)) I₀ atTop :=
    radialShootingInner_uniform_limit.comp profileMatchingParameter
  have hE : TendstoUniformly (fun n => radialShootingExteriorJet (n+radialInnerShootingThreshold)) E₀ atTop :=
    fun u hu => hs.eventually (radialShootingExterior_limit u hu)
  have hdata := radial_uniform_pair _ _ _ _ hε (radial_uniform_pair _ _ _ _ hI hE)
  have hg : Continuous (fun z : ProfileMatchingBall => ((0 : ℝ),I₀ z,E₀ z)) :=
    continuous_const.prodMk
      ((continuous_radialFreeInner_boundary.comp continuous_profileMatchingParameter).prodMk
        continuous_radialShootingFreeJet)
  have hconv := radial_compact_transform_limit _ _ hg hdata
    (fun t : ProfileMatchingBall × ℝ × (ℂ × ℂ) × (ℂ × ℂ) =>
      radialMatchingTransform t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun z => continuousAt_radialMatchingTransform z 0 (I₀ z) (E₀ z)
      (radialFreeInner_boundary_ne_zero (profileMatchingParameter z)) (radialShootingFreeJet_ne_zero z))
  simpa only [I₀,E₀,radialMatchingMap,radialMatchingTransform_free] using! hconv

theorem exists_radialMatchingMap_zero :
    ∀ᶠ n in atTop, ∃ z : ProfileMatchingBall, radialMatchingMap n z=0 :=
  zero_of_profile_product_limit radialMatchingMap radialMatchingMap_continuous radialMatchingMap_limit

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalReferenceModulation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The modulation chart represents the actual physical reference data -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem physicalStartingAmplitude_expandingRadius (a : ℝ) (M R : Radius)
    (t θ : ℝ) (hR : R.1 = expandingRadius M.1 t) :
    physicalStartingAmplitude a M θ * (R.1 ^ (2 * a) : ℝ) =
      Complex.exp ((a * t : ℝ) - (θ : ℂ) * Complex.I) := by
  have hM : 0 < M.1 := lt_of_lt_of_le zero_lt_one M.2
  have hp : M.1 ^ (-2 * a) * R.1 ^ (2 * a) = Real.exp (a * t) := by
    rw [hR, expandingRadius, Real.mul_rpow hM.le (Real.exp_pos _).le,
      ← mul_assoc, ← Real.rpow_add hM, ← Real.exp_mul]
    simp only [neg_mul, neg_add_cancel, Real.rpow_zero, one_mul]
    congr 1
    ring
  unfold physicalStartingAmplitude
  rw [mul_assoc, ← Complex.ofReal_mul, hp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStableBlowup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite-time blowup of the constructed stable cutoff orbits

The conclusion retains the stable initial coordinates. The additional physical
parameter argument is needed to obtain an open set of initial data.
-/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem sampledCutoffProfileOrbit_center (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ y : E, ‖y‖ < 1 / 2 → χ y = 1)
    (hχzero : ∀ y : E, 2 < ‖y‖ → χ y = 0)
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (s : ℝ) (hs : 0 ≤ s) :
    expandingTorusFunction a k (expandingRadius L s)
      (sampledCutoffProfileOrbit a k L ha1 hk hL
        (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Qp hQp s) 0 =
      Qp 0 := by
  unfold sampledCutoffProfileOrbit sampledCutoffProfileAtRadius
  simp only [max_eq_right hs]
  exact sampledCutoffProfile_center a k (expandingRadius L s) ha ha1 hk
    (hL.trans (expandingRadius_ge L s hL hs)) χ hχ hχone hχzero Qp hQp

theorem cutoffGlobal_blowup (a b k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (m : ℕ) (ham : 2 * a * m = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ y : E, ‖y‖ < 1 / 2 → χ y = 1)
    (hχzero : ∀ y : E, 2 < ‖y‖ → χ y = 0)
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (hQzero : Qp 0 ≠ 0)
    (u : ℝ → FourierL2) (hu : ContinuousOn u (Ici 0))
    (hsol : ∀ (S : ℝ) (hS : 0 < S), expandingSlabRestriction u hu S =
      expandingPicard a b k L S ha hk hL hS.le
        (expandingNonlinearReaction a k L S ha ha1 hk hL m) (u 0)
        (expandingSlabRestriction u hu S))
    (hdecay : Tendsto (fun s => ‖u s - sampledCutoffProfileOrbit a k L ha1 hk hL
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Qp hQp s‖)
        atTop (𝓝 0)) :
    let f := expandingPhysicalInitialEquiv a k L ha ha1 hk hL (u 0)
    BddAbove (maximalSobolevInteractionDomain k (by linarith) m f) ∧
      sSup (maximalSobolevInteractionDomain k (by linarith) m f) = L ^ (-2 : ℝ) ∧
      Tendsto (fun t => (L ^ (-2 : ℝ) - t) ^ a *
        ‖sobolevTorusFunction k (maximalSobolevSchrodingerFlow k (by linarith) m f t) 0‖)
        (𝓝[<] (L ^ (-2 : ℝ))) (𝓝 ‖Qp 0‖) := by
  let q := sampledCutoffProfileOrbit a k L ha1 hk hL
    (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Qp hQp
  have hq : ∀ s, 0 ≤ s → expandingTorusFunction a k (expandingRadius L s) (q s) 0 = Qp 0 :=
    sampledCutoffProfileOrbit_center a k L ha ha1 hk hL χ hχ hχone hχzero Qp hQp
  have htime := expandingGlobal_lifespan a b k L ha ha1 hk hL m ham u hu hsol
    q 0 (Qp 0) hQzero hq hdecay
  exact ⟨htime.1, htime.2, expandingGlobal_rescaled_limit a b k L ha ha1 hk hL m ham
    u hu hsol q 0 (Qp 0) hq hdecay⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalStartingInverse
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI

/-! # Undoing the physical starting-coordinate map -/

namespace DefocusingNLS
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem expandingPhysicalInitial_physicalStarting (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : Radius) (θ : ℝ) (x : SchrodingerTorus) (f : FourierL2) :
    expandingPhysicalInitialEquiv a k L.1 ha ha1 hk L.2
        (physicalStartingOperator a k ha hk L θ x f) =
      Complex.exp ((-θ : ℝ) * Complex.I) • sobolevTranslation x f := by
  have hInv (v : FourierL2) : expandingInverseTransfer a k L.1 ha hk L.2
      (expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2 v) = v :=
    congrArg (fun A : FourierL2 →L[ℂ] FourierL2 => A v)
      (expandingWeightUnit a k L.1 ha hk L.2).inv_val
  have hAmp : physicalStartingAmplitude a L θ * (L.1 ^ (2 * a) : ℝ) =
      Complex.exp ((-θ : ℝ) * Complex.I) := by
    have h := physicalStartingAmplitude_expandingRadius a L L 0 θ (by simp [expandingRadius])
    simpa using h
  rw [expandingPhysicalInitialEquiv_apply]
  change ((L.1 ^ (2 * a) : ℝ) : ℂ) • expandingToSobolev a k ha1 hk
      (expandingInverseTransfer a k L.1 ha hk L.2
        (physicalStartingAmplitude a L θ • expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2
          (sobolevToExpanding a k ha hk (sobolevTranslation x f)))) = _
  rw [map_smul, map_smul, hInv, expandingToSobolev_sobolevToExpanding, smul_smul,
    mul_comm ((L.1 ^ (2 * a) : ℝ) : ℂ), hAmp]

theorem maximalSobolev_phase_translation_norm (k : ℝ) (hk : 6 < k) (m : ℕ)
    (c : Circle) (x : SchrodingerTorus) (f : FourierL2) (t : ℝ)
    (ht : t ∈ maximalSobolevInteractionDomain k hk m f) :
    ‖sobolevTorusFunction k (maximalSobolevSchrodingerFlow k hk m
        (sobolevPhase c (sobolevTranslation x f)) t) 0‖ =
      ‖sobolevTorusFunction k (maximalSobolevSchrodingerFlow k hk m f t) x‖ := by
  rw [maximalSobolevSchrodingerFlow_phase k hk m c (sobolevTranslation x f) t
    (by rwa [maximalSobolevInteractionDomain_translation]),
    maximalSobolevSchrodingerFlow_translation k hk m x f t ht,
    sobolevTorusFunction_phase k hk, sobolevTorusFunction_translation k hk, add_zero, norm_mul]
  simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalCutoffBlowup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical open-family orbits have the asserted finite-time singularity -/

open Set Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] physicalStartingOperator expandingPhysicalInitialEquiv
  maximalSobolevSchrodingerFlow maximalSobolevInteractionDomain

theorem HasPhysicalCutoffOrbit.blowup (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (ham : 2 * a * m = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ y : E, ‖y‖ < 1 / 2 → χ y = 1)
    (hχzero : ∀ y : E, 2 < ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (hQzero : Q 0 ≠ 0)
    (f : FourierL2)
    (h : HasPhysicalCutoffOrbit a b k ha ha1 hk m
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ f) :
    HasFiniteTimeSelfSimilarBlowup k (by linarith) m a f := by
  obtain ⟨L, θ, x, u, hu, hu0, hsol, hdecay⟩ := h
  let g := expandingPhysicalInitialEquiv a k L.1 ha ha1 hk L.2 (u 0)
  let phase := Circle.exp (-θ)
  have hg : g = sobolevPhase phase (sobolevTranslation x f) := by
    dsimp only [g]
    rw [hu0, expandingPhysicalInitial_physicalStarting]
    rfl
  have hdom : maximalSobolevInteractionDomain k (by linarith) m g =
      maximalSobolevInteractionDomain k (by linarith) m f := by
    rw [hg, maximalSobolevInteractionDomain_phase, maximalSobolevInteractionDomain_translation]
  obtain ⟨hbounded, hend, hlimit⟩ := cutoffGlobal_blowup a b k L.1 ha ha1 hk L.2 m ham
    χ hχ hχone hχzero Q hQ hQzero u hu hsol hdecay
  change BddAbove (maximalSobolevInteractionDomain k (by linarith) m g) at hbounded
  change sSup (maximalSobolevInteractionDomain k (by linarith) m g) = L.1 ^ (-2 : ℝ) at hend
  change Tendsto (fun t => (L.1 ^ (-2 : ℝ) - t) ^ a *
    ‖sobolevTorusFunction k (maximalSobolevSchrodingerFlow k (by linarith) m g t) 0‖)
      (𝓝[<] (L.1 ^ (-2 : ℝ))) (𝓝 ‖Q 0‖) at hlimit
  have hT : 0 < L.1 ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith [L.2]) _
  have hsub : Ico 0 (L.1 ^ (-2 : ℝ)) ⊆ maximalSobolevInteractionDomain k (by linarith) m f := by
    intro t ht
    rw [← hdom]
    exact expandingGlobal_mem_maximal a b k L.1 ha ha1 hk L.2 m ham u hu hsol t ht
  have hlim : Tendsto (fun t => (L.1 ^ (-2 : ℝ) - t) ^ a *
      ‖sobolevTorusFunction k (maximalSobolevSchrodingerFlow k (by linarith) m f t) x‖)
      (𝓝[<] (L.1 ^ (-2 : ℝ))) (𝓝 ‖Q 0‖) := by
    apply hlimit.congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [hg, maximalSobolev_phase_translation_norm k (by linarith) m phase x f t (hsub ⟨ht.1.le, ht.2⟩)]
  refine ⟨L.1 ^ (-2 : ℝ), hT, x, ‖Q 0‖, norm_pos_iff.mpr hQzero,
    hsub, ?_, ?_, hlim, ?_⟩
  · rwa [← hdom]
  · rwa [← hdom]
  · exact no_continuous_extension_of_positive_rescaled_norm
      (maximalSobolevSchrodingerFlow k (by linarith) m f)
      (sobolevPointEvaluation k (by linarith) x) _ a ‖Q 0‖ ha (norm_pos_iff.mpr hQzero)
      (sobolevPointEvaluation k (by linarith) x).continuous
      (by simpa only [sobolevTorusFunction_apply k (by linarith)] using hlim)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedBlowup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual finite-time blowup data at every sufficiently large odd power

The constructed stable orbits give finite-time blowup with the profile's
self-similar growth rate.
-/

open Filter Topology Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousRealCoreCutoff_support : HasCompactSupport (homogeneousRealCoreCutoff : E → ℝ) :=
  homogeneousCoreBump.hasCompactSupport

theorem homogeneousRealCoreCutoff_one (y : E) (hy : ‖y‖ ≤ 1 / 2) :
    homogeneousRealCoreCutoff y = 1 := by
  apply homogeneousCoreBump.one_of_mem_closedBall
  simpa only [homogeneousCoreBump, Metric.mem_closedBall, dist_zero_right] using hy

theorem homogeneousRealCoreCutoff_zero (y : E) (hy : 1 ≤ ‖y‖) :
    homogeneousRealCoreCutoff y = 0 := by
  apply homogeneousCoreBump.zero_of_le_dist
  simpa only [homogeneousCoreBump, dist_zero_right] using hy

theorem radialShootingA_scaling (n : ℕ) (z : ProfileMatchingBall) :
    2 * radialShootingA n * ((n + radialInnerShootingThreshold : ℕ) : ℝ) = 1 := by
  have hm : ((n + radialInnerShootingThreshold : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (radialShootingInner_power_pos n (profileMatchingParameter z)).ne'
  unfold radialShootingA
  push_cast at hm
  push_cast
  field_simp [hm]

attribute [local irreducible] homogeneousStableCoordinates diagonalRealCoordinates


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedOpenBlowup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The matched profiles give open sets of physical finite-time blowup data -/

open Set Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup HasPhysicalCutoffOrbit
  HasPhysicalCoordinateStableOrbits homogeneousStableCoordinates

theorem radialMatched_exists_open_blowup (hRou : RectangleRouche) :
    ∀ᶠ n in atTop, ∃ (N : ℕ) (hk : 8 < ((N + 1 : ℕ) : ℝ)),
      ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧ ∀ f ∈ U,
        HasFiniteTimeSelfSimilarBlowup (N + 1 : ℕ) (by linarith)
          (n + radialInnerShootingThreshold) (radialShootingA n) f := by
  have hs : Tendsto (fun n : ℕ => n + radialInnerShootingThreshold) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  filter_upwards [radialMatched_exists_coordinate_stable_orbits hRou,
    exists_radialMatchingMap_zero, hs.eventually radialShootingExterior_exists] with n hn hz hX
  obtain ⟨z, hz⟩ := hz
  obtain ⟨N, hk10, q, _, P, _, hfin, hstable⟩ := hn z (hX z) hz
    homogeneousRealCoreCutoff homogeneousRealCoreCutoff_support
    homogeneousRealCoreCutoff_zero homogeneousRealCoreCutoff_one
  let : FiniteDimensional ℂ P.range := hfin
  have hk : 8 < ((N + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hk10
  let a := radialShootingA n
  let b := radialShootingB (profileMatchingParameter z)
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
  let Q := radialMatchedCartesian n z
  have hQ := radialMatchedCartesian_contDiff n z (hX z) hz
  have hS : HasCartesianSymbol (-2 * a) Q :=
    ⟨hQ, fun j => radialMatchedCartesian_symbol n z (hX z) hz j⟩
  let χ := homogeneousRealCoreCutoff.postcompCLM Complex.ofRealCLM
  have hχ := hasCompactSupport_complexCutoff homogeneousRealCoreCutoff homogeneousRealCoreCutoff_support
  have hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0 := by
    intro y hy
    simp only [χ, SchwartzMap.postcompCLM_apply,
      homogeneousRealCoreCutoff_zero y hy, map_zero]
  have hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1 := by
    intro y hy
    simp only [χ, SchwartzMap.postcompCLM_apply,
      homogeneousRealCoreCutoff_one y hy, Complex.ofRealCLM_apply, Complex.ofReal_one]
  obtain ⟨U, hUn, hUo, hU⟩ := physicalCoordinateStableOrbits_open a b (N + 1 : ℕ) ha ha1 hk
    (n + radialInnerShootingThreshold) χ hχ hχzero hχone Q hQ hS
    (homogeneousStableCoordinates a (N + 1 : ℕ) ha ha1 hk P) hstable
  refine ⟨N, hk, U, hUn, hUo, fun f hf => ?_⟩
  have hQzero : Q 0 ≠ 0 := by
    simpa only [Q, radialMatchedCartesian, norm_zero] using
      radialMatchedProfile_ne_zero n z (hX z) 0 le_rfl
  exact (hU f hf).blowup a b (N + 1 : ℕ) ha ha1 hk (n + radialInnerShootingThreshold)
    (radialShootingA_scaling n z) homogeneousRealCoreCutoff homogeneousRealCoreCutoff_support
    (fun y hy => homogeneousRealCoreCutoff_one y hy.le)
    (fun y hy => homogeneousRealCoreCutoff_zero y (by linarith)) Q hQ hQzero f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ConditionalMain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The paper's main statements conditional on the published rectangle Rouché input

The sole explicit published input is `RectangleRouche`, the rectangle specialization
of the corollary after Ahlfors, *Complex Analysis*, third edition, Chapter 4,
§5.2, Theorem 18, p.153. The conclusions combine the profile, spectral, nonlinear, physical-openness
and probabilistic arguments.
-/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup IsClassicalDefocusingFlow
  maximalSobolevInteractionDomain

/-- Theorem 1.1, with an arbitrary lower bound on the odd power. -/
theorem stable_blowup_conditional (hRou : RectangleRouche) (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧ ∀ f ∈ U,
        IsClassicalDefocusingFlow k (by linarith) ((p - 1) / 2) f ∧
        HasFiniteTimeSelfSimilarBlowup k (by linarith) ((p - 1) / 2)
          (1 / ((p : ℝ) - 1)) f := by
  obtain ⟨n, hn, hlarge⟩ := ((radialMatched_exists_open_blowup hRou).and
    (eventually_ge_atTop (max 1 p₀))).exists
  obtain ⟨N, hk, U, hUn, hUo, hU⟩ := hn
  let m := n + radialInnerShootingThreshold
  let p := 2 * m + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hodd : Odd p := ⟨m, rfl⟩
  have hp : p₀ ≤ p := by dsimp [p, m]; omega
  have hp3 : 3 ≤ p := by dsimp [p]; omega
  have hdiv : (p - 1) / 2 = m := by dsimp [p]; omega
  have ha : radialShootingA n = 1 / ((p : ℝ) - 1) := by
    dsimp [radialShootingA, p, m]
    push_cast
    congr 1
    ring
  refine ⟨p, N + 1, hp, hodd, hp3, hk, U, hUn, hUo, ?_⟩
  intro f hf
  refine ⟨maximalSobolev_classical _ _ _ f, ?_⟩
  simpa only [hdiv, ← ha] using hU f hf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_MainTheorems
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Stable defocusing Schrödinger blowup

Theorem 1.1 and Corollary 1.2 of OpenAI, *Stable self-similar blowup for a
supercritical defocusing Schrödinger equation on the torus* (September 2026).
-/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup IsClassicalDefocusingFlow
  maximalSobolevInteractionDomain

/-- Theorem 1.1: arbitrarily large odd powers admit a nonempty open family of
classical solutions with finite-time self-similar blowup on the twelve-torus. -/
theorem stable_blowup_oai (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧ ∀ f ∈ U,
        IsClassicalDefocusingFlow k (by linarith) ((p - 1) / 2) f ∧
        HasFiniteTimeSelfSimilarBlowup k (by linarith) ((p - 1) / 2)
          (1 / ((p : ℝ) - 1)) f :=
  stable_blowup_conditional rectangle_rouche p₀

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.stable_blowup_oai := @OAI.DefocusingNLS.stable_blowup_oai
