-- Prove2me | solution 1 for OAI.DefocusingNLS.cutoffProfile_diagonal_coordinate_transfer
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:38:07.7003+00:00
-- url     : https://prove2.me/submissions/47281b55-4e3d-4300-aa2c-4fe94e8a63d9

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
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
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
import Definitions.hex_2b.hex_a5.Def_OAIQ533NLSB004
import Definitions.hex_15.hex_a3.Def_OAIQ533NLSB005
import Theorems.hex_5b.hex_dd.Thm_OAI_DefocusingNLS_cutoffProfile_coordinate_transfer_of_inverse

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGeneratorEigenvector
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Generator eigenvectors and the contour radius

The exponential representation identifies generator eigenvectors with step
multipliers and converts their modulus into a real-part estimate.
-/

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem operator_exp_apply_of_eigenvector (G : E →L[ℂ] E) (lam : ℂ) (u : E)
    (hu : G u = lam • u) : NormedSpace.exp G u = Complex.exp lam • u := by
  have hp (n : ℕ) : (G ^ n) u = lam ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hu]
        simp only [smul_smul, pow_succ, mul_comm]
  have hs := (ContinuousLinearMap.apply ℂ E u).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) G)
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) lam).smul_const u
  have he : NormedSpace.exp G u = NormedSpace.exp lam • u := by
    apply HasSum.unique hs
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    ext n
    simp only [ContinuousLinearMap.apply_apply, smul_apply,
      hp, smul_smul, smul_eq_mul]
  simpa only [← Complex.exp_eq_exp_ℂ] using he

theorem real_smul_operator_exp_apply_of_eigenvector (G : E →L[ℂ] E)
    (lam : ℂ) (u : E) (hu : G u = lam • u) (t : ℝ) :
    NormedSpace.exp (t • G) u = Complex.exp ((t : ℂ) * lam) • u := by
  apply operator_exp_apply_of_eigenvector
  rw [smul_apply, hu, ← smul_assoc, Complex.real_smul]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRealStableCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real stable coordinates induced by the actual complex contour projection -/

open Set
open scoped NNReal

namespace DefocusingNLS

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

local notation "H" => HomogeneousY a k

theorem homogeneousComplexification_embed (A : H →L[ℝ] H) (u : H) :
    homogeneousComplexification a k ha ha1 hk A (homogeneousComplexEmbed a k ha ha1 hk u) =
      homogeneousComplexEmbed a k ha ha1 hk (A u) := by
  rw [homogeneousComplexification_apply, homogeneousComplexReal_embed,
    homogeneousComplexImag_embed]
  simp only [map_zero, smul_zero, add_zero, homogeneousComplexEmbed_apply]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRealCoordinateEvolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact evolution of the real contour coordinates -/

open Set
open scoped NNReal

namespace DefocusingNLS

theorem homogeneousStableCoordinates_step (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k)
    (P : (HomogeneousY a k × HomogeneousY a k) →L[ℂ] (HomogeneousY a k × HomogeneousY a k))
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep a b k ha ha1 hk m q t) P)
    (t : ℝ≥0) (u : HomogeneousY a k) :
    homogeneousStableCoordinates a k ha ha1 hk P
      (homogeneousLinearizedStep a b k ha ha1 hk m q t u) =
      projectionSemigroupRestriction (homogeneousComplexLinearizedStep a b k ha ha1 hk m q)
        P hcomm t (homogeneousStableCoordinates a k ha ha1 hk P u) := by
  apply Subtype.ext
  change P (homogeneousComplexEmbed a k ha ha1 hk
    (homogeneousLinearizedStep a b k ha ha1 hk m q t u)) =
    homogeneousComplexLinearizedStep a b k ha ha1 hk m q t
      (P (homogeneousComplexEmbed a k ha ha1 hk u))
  rw [← homogeneousComplexification_embed]
  exact (congrArg (fun A : (HomogeneousY a k × HomogeneousY a k) →L[ℂ]
      (HomogeneousY a k × HomogeneousY a k) => A (homogeneousComplexEmbed a k ha ha1 hk u))
    (hcomm t).eq).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteInvariantInverse
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # An inverse preserves every finite-dimensional invariant subspace -/

namespace DefocusingNLS

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem finite_subspace_inverse_invariant (V : Submodule ℝ F) [FiniteDimensional ℝ V]
    (D R : F →L[ℝ] F) (hRD : ∀ v, R (D v) = v) (_hDR : ∀ v, D (R v) = v)
    (hD : ∀ v ∈ V, D v ∈ V) : ∀ v ∈ V, R v ∈ V := by
  let DV : V →L[ℝ] V := D.restrict hD
  have hDi : Function.Injective D := Function.LeftInverse.injective hRD
  have hi : Function.Injective DV := by
    intro u v huv
    apply Subtype.ext
    exact hDi (congrArg Subtype.val huv)
  have hs : Function.Surjective DV := LinearMap.injective_iff_surjective.mp hi
  intro v hv
  obtain ⟨u, hu⟩ := hs ⟨v, hv⟩
  have he : D (u : F) = v := congrArg Subtype.val hu
  have hr : R v = (u : F) := by rw [← he, hRD]
  rw [hr]
  exact u.property

theorem finite_subspace_contracting_inverse (V : Submodule ℝ F) [FiniteDimensional ℝ V]
    (D R : F →L[ℝ] F) (hRD : ∀ v, R (D v) = v) (hDR : ∀ v, D (R v) = v)
    (hD : ∀ v ∈ V, D v ∈ V) (hR : ‖R‖ ≤ 1) :
    ∃ Dv Rv : V →L[ℝ] V,
      (∀ v : V, (Dv v : F) = D v) ∧
      (∀ v : V, (Rv v : F) = R v) ∧
      (∀ v, Dv (Rv v) = v) ∧ ‖Rv‖ ≤ 1 := by
  have hi := finite_subspace_inverse_invariant V D R hRD hDR hD
  refine ⟨D.restrict hD, R.restrict hi, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro v
    exact Subtype.ext (hDR v)
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    exact (R.le_opNorm v).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg (v : F)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteSymmetryBackward
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward symmetry evolution is a contraction in product coordinates. -/

namespace DefocusingNLS
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem symmetryCoordinateEvolution_inverse (G : V →L[ℂ] V) (t : ℝ)
    (u : SymmetryCoordinates G) :
    symmetryCoordinateEvolution G t (symmetryCoordinateEvolution G (-t) u)=u := by
  change (u.1, ((Real.exp t : ℂ) • ((Real.exp (-t) : ℂ) • u.2.1),
    (Real.exp (t/2) : ℂ) • ((Real.exp ((-t)/2) : ℂ) • u.2.2)))=u
  rw [smul_smul,smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Real.exp_add,← Real.exp_add]
  simp only [add_neg_cancel,neg_div,Real.exp_zero,Complex.ofReal_one,one_smul]

theorem symmetryCoordinateEvolution_backward_norm (G : V →L[ℂ] V)
    (t : ℝ) (ht : 0≤t) : ‖symmetryCoordinateEvolution G (-t)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖(u.1, ((Real.exp (-t) : ℂ) • u.2.1,
    (Real.exp ((-t)/2) : ℂ) • u.2.2))‖ ≤ 1*‖u‖
  simp only [Prod.norm_def,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),one_mul]
  apply max_le_max le_rfl
  apply max_le_max
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

theorem symmetryCoordinateEvolution_intertwines [CompleteSpace V]
    (G : V →L[ℂ] V) (t : ℝ) (u : SymmetryCoordinates G) :
    NormedSpace.exp (t • G) (symmetryCoordinateSum G u)=
      symmetryCoordinateSum G (symmetryCoordinateEvolution G t u) := by
  have h0 : G (u.1 : V)=(0 : ℂ) • (u.1 : V) :=
    Module.End.mem_eigenspace_iff.mp u.1.property
  have h1 : G (u.2.1 : V)=(1 : ℂ) • (u.2.1 : V) :=
    Module.End.mem_eigenspace_iff.mp u.2.1.property
  have hh : G (u.2.2 : V)=(1/2 : ℂ) • (u.2.2 : V) :=
    Module.End.mem_eigenspace_iff.mp u.2.2.property
  change NormedSpace.exp (t • G) ((u.1 : V)+(u.2.1 : V)+(u.2.2 : V))=
    (u.1 : V)+(Real.exp t : ℂ) • (u.2.1 : V)+(Real.exp (t/2) : ℂ) • (u.2.2 : V)
  rw [map_add,map_add,real_smul_operator_exp_apply_of_eigenvector G 0 _ h0,
    real_smul_operator_exp_apply_of_eigenvector G 1 _ h1,
    real_smul_operator_exp_apply_of_eigenvector G (1/2) _ hh]
  have hct : (t : ℂ)*(1/2 : ℂ)=((t/2 : ℝ) : ℂ) := by push_cast <;> ring
  simp only [mul_zero,Complex.exp_zero,one_smul,mul_one,hct,← Complex.ofReal_exp]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_DiagonalRealCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real coordinate images inside the diagonal symmetry coordinates -/

namespace DefocusingNLS

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem diagonalRealCoordinates_step (π : H →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (S : H →L[ℝ] H) (t : ℝ)
    (hπ : ∀ u, π (S u) = NormedSpace.exp (t • G) (π u)) (u : H) :
    diagonalRealCoordinates π G hspan hspec (S u) =
      symmetryCoordinateEvolution G t (diagonalRealCoordinates π G hspan hspec u) := by
  let e := symmetryCoordinateEquiv G hspan hspec
  apply e.injective
  change e (e.symm (π (S u))) = e (symmetryCoordinateEvolution G t (e.symm (π u)))
  rw [e.apply_symm_apply, hπ u]
  have he := symmetryCoordinateEvolution_intertwines G t (e.symm (π u))
  change NormedSpace.exp (t • G) (e (e.symm (π u))) =
    e (symmetryCoordinateEvolution G t (e.symm (π u))) at he
  simpa only [e.apply_symm_apply] using he

theorem diagonalRealCoordinates_range_inverse (π : H →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (S : H →L[ℝ] H) (t : ℝ) (ht : 0 ≤ t)
    (hπ : ∀ u, π (S u) = NormedSpace.exp (t • G) (π u)) :
    let c := diagonalRealCoordinates π G hspan hspec
    ∃ D R : c.range →L[ℝ] c.range,
      (∀ v : c.range, (D v : SymmetryCoordinates G) = symmetryCoordinateEvolution G t v) ∧
      (∀ v : c.range, (R v : SymmetryCoordinates G) = symmetryCoordinateEvolution G (-t) v) ∧
      (∀ v, D (R v) = v) ∧ ‖R‖ ≤ 1 ∧
      (∀ u, D (c.rangeRestrict u) = c.rangeRestrict (S u)) := by
  intro c
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have hd : ∀ v ∈ c.range, symmetryCoordinateEvolution G t v ∈ c.range := by
    rintro v ⟨u, rfl⟩
    exact ⟨S u, diagonalRealCoordinates_step π G hspan hspec S t hπ u⟩
  obtain ⟨D, R, hD, hR, hDR, hRn⟩ := finite_subspace_contracting_inverse c.range
    ((symmetryCoordinateEvolution G t).restrictScalars ℝ)
    ((symmetryCoordinateEvolution G (-t)).restrictScalars ℝ)
    (fun v => by
      change symmetryCoordinateEvolution G (-t) (symmetryCoordinateEvolution G t v) = v
      simpa only [neg_neg] using symmetryCoordinateEvolution_inverse G (-t) v)
    (symmetryCoordinateEvolution_inverse G t) hd
    (by simpa only [ContinuousLinearMap.norm_restrictScalars] using
      symmetryCoordinateEvolution_backward_norm G t ht)
  refine ⟨D, R, hD, hR, hDR, hRn, fun u => Subtype.ext ?_⟩
  rw [hD]
  exact (diagonalRealCoordinates_step π G hspan hspec S t hπ u).symm

theorem diagonalRealCoordinates_has_inverse (π : H →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (S : H →L[ℝ] H) (t : ℝ) (ht : 0 ≤ t)
    (hπ : ∀ u, π (S u) = NormedSpace.exp (t • G) (π u)) :
    HasContractingCoordinateInverse (diagonalRealCoordinates π G hspan hspec) S := by
  obtain ⟨D, R, _, _, hDR, hR, hD⟩ :=
    diagonalRealCoordinates_range_inverse π G hspan hspec S t ht hπ
  exact ⟨D, R, hDR, hR, fun u => (hD u).symm⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDiagonalCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Diagonal real coordinates of the actual whole-space evolution -/

open Set
open scoped NNReal

namespace DefocusingNLS

attribute [local irreducible] diagonalRealCoordinates homogeneousStableCoordinates
  homogeneousLinearizedStep homogeneousComplexLinearizedStep

theorem homogeneousDiagonalCoordinates_inverse (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k)
    (P : (HomogeneousY a k × HomogeneousY a k) →L[ℂ] (HomogeneousY a k × HomogeneousY a k))
    [FiniteDimensional ℂ P.range]
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep a b k ha ha1 hk m q t) P)
    (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep a b k ha ha1 hk m q) P hcomm t =
        NormedSpace.exp ((t : ℝ) • G))
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : P.range), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2) (T : ℝ≥0) :
    HasContractingCoordinateInverse
      (diagonalRealCoordinates (homogeneousStableCoordinates a k ha ha1 hk P) G hspan hspec)
      (homogeneousLinearizedStep a b k ha ha1 hk m q T) := by
  have hπ (u : HomogeneousY a k) :
      homogeneousStableCoordinates a k ha ha1 hk P
        (homogeneousLinearizedStep a b k ha ha1 hk m q T u) =
      NormedSpace.exp ((T : ℝ) • G) (homogeneousStableCoordinates a k ha ha1 hk P u) := by
    exact (homogeneousStableCoordinates_step a b k ha ha1 hk m q P hcomm T u).trans
      (congrArg (fun A : P.range →L[ℂ] P.range =>
        A (homogeneousStableCoordinates a k ha ha1 hk P u)) (hG T))
  exact diagonalRealCoordinates_has_inverse
    (homogeneousStableCoordinates a k ha ha1 hk P) G hspan hspec
    (homogeneousLinearizedStep a b k ha ha1 hk m q T) T T.2 hπ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffDiagonalTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual torus coordinate transfer with a contracting backward map -/

open Set
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

attribute [local irreducible] diagonalRealCoordinates homogeneousStableCoordinates
  homogeneousLinearizedStep homogeneousComplexLinearizedStep

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem cutoffProfile_diagonal_coordinate_transfer_oai (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 10 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (q : HomogeneousY a k)
    (hq : ∀ y, homogeneousPhysicalCLM a k ha ha1 (by linarith) q y = Qp y)
    (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius,
      ‖cutoffProfileCoefficient a k ha1 (by linarith) χ hχ Qp hQp L‖ ≤ Q)
    (P : (HomogeneousY a k × HomogeneousY a k) →L[ℂ] (HomogeneousY a k × HomogeneousY a k))
    [FiniteDimensional ℂ P.range]
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep a b k ha ha1 (by linarith) m q t) P)
    (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep a b k ha ha1 (by linarith) m q) P hcomm t =
        NormedSpace.exp ((t : ℝ) • G))
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : P.range), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2) (T : ℝ≥0) :
    HasContractingTorusCoordinateTransfer a k ha ha1 (by linarith) χ
      (diagonalRealCoordinates (homogeneousStableCoordinates a k ha ha1 (by linarith) P)
        G hspan hspec) T
      (cutoffProfileEndpoint a b k ha ha1 (by linarith) m χ hχ Qp hQp Q hQ hqb T) := by
  let : FiniteDimensional ℝ P.range := FiniteDimensional.trans ℝ ℂ P.range
  let : FiniteDimensional ℝ (SymmetryCoordinates G) :=
    FiniteDimensional.trans ℝ ℂ (SymmetryCoordinates G)
  have hk8 : 8 < k := by linarith
  apply cutoffProfile_coordinate_transfer_of_inverse a b k ha ha1 hk m χ hχ hχzero hχone
    Qp hQp q hq Q hQ hqb _ T
  exact homogeneousDiagonalCoordinates_inverse a b k ha ha1 hk8 m q
    P hcomm G hG hspan hspec T

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.cutoffProfile_diagonal_coordinate_transfer_oai := @OAI.DefocusingNLS.cutoffProfile_diagonal_coordinate_transfer_oai
