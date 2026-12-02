-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralTurning_uniform_boundary_systems
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:32:42.077539+00:00
-- url     : https://prove2.me/submissions/9ada4acf-b292-4856-a743-8fda6e7b1fe1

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
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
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
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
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
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Polynomial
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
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
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_2b.hex_11.Def_OAIQ533NLSB001
import Definitions.hex_8f.hex_d0.Def_OAIQ533NLSB002
import Theorems.hex_3f.hex_0f.Thm_OAI_DefocusingNLS_spectralTurning_outgoing_uniform_relative_bounds

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Monotonicity and the uniformly oscillatory remote region of the actual
Liouville frequency.  These are the geometric inputs to outgoing transfer. -/

open Set
namespace DefocusingNLS

theorem homogeneousSpectralLocalizationFrequency_hasDerivAt
    (h b eta omega r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousSpectralLocalizationFrequency h b eta omega)
      (r / 8 + 2 * (eta + 99 / 4) / r^3) r := by
  have hs := ((hasDerivAt_id r).pow 2).div_const 16
  have hi := (((hasDerivAt_id r).pow 2).inv (pow_ne_zero 2 hr.ne')).const_mul
    (eta + 99 / 4)
  refine ((((hs.add_const b).sub_const (h * omega)).sub hi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [homogeneousSpectralLocalizationFrequency, div_eq_mul_inv,
      Pi.sub_apply, Pi.pow_apply, Pi.inv_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq]
    field_simp [hr.ne']
    ring

theorem homogeneousSpectralLocalizationFrequency_strictMono
    (h b eta omega : ℝ) (heta : 0 ≤ eta) :
    StrictMonoOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Ioi 0) := by
  have hd := homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro r hr
    exact (hd r hr).continuousAt.continuousWithinAt
  · intro r hr
    have hr0 : 0 < r := by simpa only [interior_Ioi, mem_Ioi] using hr
    rw [(hd r hr0).deriv]
    positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationWKB
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact residual of the scalar WKB logarithmic derivative.  The same
identity covers both exponential and oscillatory outer intervals. -/

namespace DefocusingNLS

theorem homogeneousSpectralWKBLog_identity (chi p v w : ℂ) (hp : p ≠ 0) :
    (chi * v - w / (2 * p) + v^2 / (2 * p^2)) +
        homogeneousSpectralWKBLog chi p v ^ 2 =
      chi^2 * p^2 + homogeneousSpectralWKBResidual p v w := by
  dsimp only [homogeneousSpectralWKBLog, homogeneousSpectralWKBResidual]
  field_simp [hp]
  ring

theorem homogeneousSpectralWKBLog_hasDerivAt
    (chi : ℂ) (p v : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r ≠ 0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r) :
    HasDerivAt (fun t => homogeneousSpectralWKBLog chi (p t) (v t))
      (chi * v r - w / (2 * p r) + (v r)^2 / (2 * (p r)^2)) r := by
  have hd := (hp.const_mul chi).sub ((hv.div hp hp0).div_const 2)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    change chi*p t-v t/(2*p t)=chi*p t-(v t/p t)/2
    ring
  · field_simp [hp0]
    ring

theorem homogeneousSpectralWKB_acceleration
    (chi : ℂ) (p v U : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r ≠ 0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r)
    (hU : HasDerivAt U (homogeneousSpectralWKBLog chi (p r) (v r) * U r) r) :
    HasDerivAt (fun t => homogeneousSpectralWKBLog chi (p t) (v t) * U t)
      ((chi^2 * (p r)^2 + homogeneousSpectralWKBResidual (p r) (v r) w) * U r) r := by
  have hd := (homogeneousSpectralWKBLog_hasDerivAt chi p v w r hp0 hp hv).mul hU
  apply hd.congr_deriv
  have he := homogeneousSpectralWKBLog_identity chi (p r) (v r) w hp0
  linear_combination he * U r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralIntegralGronwall
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The variable-coefficient integral estimate needed for the WKB residual.
Only its integral, rather than its supremum times the interval length, enters. -/

open Set MeasureTheory
namespace DefocusingNLS

private theorem primitive_deriv (a b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (r : ℝ) (hr : r ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ t in a..s, f t) (f r) r := by
  have hi : IntervalIntegrable f volume a r := ContinuousOn.intervalIntegrable_of_Icc hr.1.le
    (hf.mono (Icc_subset_Icc le_rfl hr.2.le))
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) r hr)
    (hf.continuousAt (Icc_mem_nhds hr.1 hr.2))

private theorem primitive_continuous (a b : ℝ) (hab : a≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s => ∫ t in a..s, f t) (Icc a b) := by
  have hi : IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable_of_Icc hab hf
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show a ∈ uIcc a b from left_mem_uIcc)
  rwa [uIcc_of_le hab] at hc

theorem spectral_integral_gronwall (a b A : ℝ) (hab : a≤ b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hg0 : ∀ r ∈ Icc a b, 0≤ g r)
    (hbound : ∀ r ∈ Icc a b, f r≤ A+∫ t in a..r, g t*f t) :
    ∀ r ∈ Icc a b, f r≤ A*Real.exp (∫ t in a..r, g t) := by
  let P := fun r => ∫ t in a..r, g t
  let F := fun r => A+∫ t in a..r, g t*f t
  let Z := fun r => Real.exp (-P r)*F r
  have hPc : ContinuousOn P (Icc a b) := primitive_continuous a b hab g hg
  have hFc : ContinuousOn F (Icc a b) := continuousOn_const.add
    (primitive_continuous a b hab _ (hg.mul hf))
  have hZc : ContinuousOn Z (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hPc.neg).mul hFc
  have hZD (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt Z (Real.exp (-P r)*g r*(f r-F r)) r := by
    have hp := primitive_deriv a b g hg r hr
    have hF := (primitive_deriv a b _ (hg.mul hf) r hr).const_add A
    apply (hp.neg.exp.mul hF).congr_deriv
    dsimp only [F,P,Pi.neg_apply,Pi.mul_apply]
    ring
  have hanti : AntitoneOn Z (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hZc
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      exact (hZD r hr').differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      rw [(hZD r hr').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le (hg0 r ⟨hr'.1.le,hr'.2.le⟩))
        (sub_nonpos.mpr (hbound r ⟨hr'.1.le,hr'.2.le⟩))
  intro r hr
  have hz := hanti ⟨le_rfl,hab⟩ hr hr.1
  have hza : Z a=A := by simp only [Z,P,F,intervalIntegral.integral_same,neg_zero,Real.exp_zero,add_zero,one_mul]
  rw [hza] at hz
  have hmul : F r≤ A*Real.exp (P r) := by
    have hh := mul_le_mul_of_nonneg_left hz (Real.exp_pos (P r)).le
    have he : Real.exp (P r)*Real.exp (-P r)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    change Real.exp (P r)*(Real.exp (-P r)*F r)≤ Real.exp (P r)*A at hh
    rw [← mul_assoc,he,one_mul] at hh
    simpa only [mul_comm] using hh
  exact (hbound r hr).trans hmul

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralActionGronwall
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Remove the same-channel action before applying Gronwall. This keeps the
integral of the WKB residual, rather than the length of the whole shell. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_action_gronwall (a b A : ℝ) (hab : a≤ b) (X g H : ℝ → ℝ)
    (hX : ContinuousOn X (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hH : ContinuousOn H (Icc a b)) (hg0 : ∀ r ∈ Icc a b, 0≤ g r)
    (hbound : ∀ r ∈ Icc a b,
      X r≤ A*Real.exp (H r)+∫ t in a..r, g t*Real.exp (H r-H t)*X t) :
    ∀ r ∈ Icc a b, X r≤ A*Real.exp (H r+∫ t in a..r, g t) := by
  let Y := fun r => Real.exp (-H r)*X r
  have hY : ContinuousOn Y (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hH.neg).mul hX
  have hprod (r t : ℝ) :
      Real.exp (-H r)*(g t*Real.exp (H r-H t)*X t)=g t*Y t := by
    have he : Real.exp (-H r)*Real.exp (H r-H t)=Real.exp (-H t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [Y]
    calc
      _ = g t*(Real.exp (-H r)*Real.exp (H r-H t))*X t := by ring
      _ = _ := by rw [he]; ring
  have hYbound (r : ℝ) (hr : r ∈ Icc a b) : Y r≤ A+∫ t in a..r, g t*Y t := by
    have hb := mul_le_mul_of_nonneg_left (hbound r hr) (Real.exp_pos (-H r)).le
    have he : Real.exp (-H r)*Real.exp (H r)=1 := by
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    change Y r≤ _ at hb
    calc
      Y r ≤ Real.exp (-H r)*(A*Real.exp (H r)+∫ t in a..r, g t*Real.exp (H r-H t)*X t) := hb
      _ = A+∫ t in a..r, g t*Y t := by
        rw [mul_add,← mul_assoc, mul_comm (Real.exp (-H r)) A,mul_assoc,he,mul_one,
          ← intervalIntegral.integral_const_mul]
        congr 1
        exact intervalIntegral.integral_congr (fun t _ => hprod r t)
  intro r hr
  have hh := spectral_integral_gronwall a b A hab Y g hY hg hg0 hYbound r hr
  have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos (H r)).le
  have he : Real.exp (H r)*Real.exp (-H r)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  change Real.exp (H r)*(Real.exp (-H r)*X r)≤ _ at hm
  rw [← mul_assoc,he,one_mul] at hm
  calc
    X r ≤ Real.exp (H r)*(A*Real.exp (∫ t in a..r, g t)) := hm
    _ = _ := by rw [← mul_assoc,mul_comm (Real.exp (H r)) A,mul_assoc,← Real.exp_add]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar Dirichlet/outgoing Green formula used on the high-frequency shell.
The sign of its diagonal jump is recorded explicitly. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_hasDerivAt
    (D U : ℝ → ℂ × ℂ) (V : ℂ) (r : ℝ)
    (hD : HasDerivAt D (spectralScalarField V (D r)) r)
    (hU : HasDerivAt U (spectralScalarField V (U r)) r) :
    HasDerivAt (fun t => spectralScalarWronskian (D t) (U t)) 0 r := by
  have hD₁ : HasDerivAt (fun t => (D t).1) (D r).2 r :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hD₂ : HasDerivAt (fun t => (D t).2) (-V*(D r).1) r :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hU₁ : HasDerivAt (fun t => (U t).1) (U r).2 r :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have hU₂ : HasDerivAt (fun t => (U t).2) (-V*(U r).1) r :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have h := (hD₁.mul hU₂).sub (hD₂.mul hU₁)
  apply h.congr_deriv
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scaled value/derivative norm in the fixed-shell transfer estimate.
Here `k` is the square root of the regularized frequency magnitude. -/

namespace DefocusingNLS

theorem spectralShellNorm_nonneg (k : ℝ) (hk : 0≤ k) (u : ℂ × ℂ) :
    0≤ spectralShellNorm k u := by
  exact add_nonneg (mul_nonneg hk (norm_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hk) (norm_nonneg _))

theorem spectralShellNorm_smul (k : ℝ) (c : ℂ) (u : ℂ × ℂ) :
    spectralShellNorm k (c • u)=‖c‖*spectralShellNorm k u := by
  simp only [spectralShellNorm,Prod.smul_fst,Prod.smul_snd,norm_smul]
  ring

theorem spectralShellNorm_add_le (k : ℝ) (hk : 0≤ k) (u v : ℂ × ℂ) :
    spectralShellNorm k (u+v)≤ spectralShellNorm k u+spectralShellNorm k v := by
  dsimp only [spectralShellNorm,Prod.fst_add,Prod.snd_add]
  calc
    _ ≤ k*(‖u.1‖+‖v.1‖)+k⁻¹*(‖u.2‖+‖v.2‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) hk)
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hk))
    _ = _ := by ring

theorem spectralShellNorm_value (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    ‖u.1‖ ≤ spectralShellNorm k u/k := by
  apply (le_div_iff₀ hk).mpr
  dsimp only [spectralShellNorm]
  nlinarith [mul_nonneg (inv_nonneg.mpr hk.le) (norm_nonneg u.2)]

theorem spectralShellNorm_slope (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    ‖u.2‖ ≤ k*spectralShellNorm k u := by
  dsimp only [spectralShellNorm]
  have he : k*k⁻¹=1 := mul_inv_cancel₀ hk.ne'
  rw [mul_add,← mul_assoc k k⁻¹,he,one_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem spectralShellNorm_zero (k : ℝ) : spectralShellNorm k 0=0 := by
  simp only [spectralShellNorm,Prod.fst_zero,Prod.snd_zero,norm_zero,mul_zero,add_zero]

theorem spectralShellNorm_eq_zero (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    spectralShellNorm k u=0 ↔ u=0 := by
  constructor
  · intro h
    have hf := spectralShellNorm_value k hk u
    have hg := spectralShellNorm_slope k hk u
    rw [h,zero_div] at hf
    rw [h,mul_zero] at hg
    exact Prod.ext (norm_eq_zero.mp (le_antisymm hf (norm_nonneg _)))
      (norm_eq_zero.mp (le_antisymm hg (norm_nonneg _)))
  · rintro rfl
    exact spectralShellNorm_zero k

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCouplingEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two-channel perturbation has small Green norm when the scalar shell
frequencies are large. The coefficient decay is exactly the exterior r⁻² decay. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_inverse_square_integral (R E : ℝ) (hR : 0<R) (hRE : R≤ E) :
    (∫ t in R..E, (t^2)⁻¹)=R⁻¹-E⁻¹ := by
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc R E) :=
    continuousOn_id.inv₀ (fun t ht => ne_of_gt (hR.trans_le ht.1))
  have hi : IntervalIntegrable (fun t : ℝ => -(t^2)⁻¹) volume R E := by
    apply ContinuousOn.intervalIntegrable_of_Icc hRE
    exact (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (ne_of_gt (hR.trans_le ht.1))) |>.neg
  have hd (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt (fun x : ℝ => x⁻¹) (-(t^2)⁻¹) t := by
    convert! (hasDerivAt_id t).inv (ne_of_gt (hR.trans ht.1)) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [id_eq,neg_div,one_div]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRE hc hd hi
  rw [intervalIntegral.integral_neg] at he
  linarith

theorem spectral_inverse_square_integral_le (R E : ℝ) (hR : 0<R) (hRE : R≤ E) :
    (∫ t in R..E, (t^2)⁻¹)≤ R⁻¹ := by
  rw [spectral_inverse_square_integral R E hR hRE]
  exact sub_le_self _ (inv_nonneg.mpr (hR.trans_le hRE).le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellGreenBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two action factors in the scalar Green kernel stay in their own channel.
No comparison between the actions of distinct channels is needed. -/

namespace DefocusingNLS

private theorem action_ratio (C c k H A B : ℝ)
    (hc : c≠0) (hk : k≠0) :
    (C*Real.exp A/k)/(c*Real.exp H)*(C*Real.exp (H-B))=
      C^2/(c*k)*Real.exp (A-B) := by
  have he : Real.exp A*Real.exp (H-B)=Real.exp H*Real.exp (A-B) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  field_simp
  linear_combination C^2*he

theorem spectralShellNorm_green_factor (kr kt C c HR Hr Ht : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c)
    (D U : ℂ × ℂ) (W : ℂ)
    (hD : spectralShellNorm kr D≤ C*Real.exp (HR-Hr))
    (hU : spectralShellNorm kt U≤ C*Real.exp Ht)
    (hW : c*Real.exp HR≤‖W‖) :
    spectralShellNorm kr ((U.1/W) • D)≤ C^2/(c*kt)*Real.exp (Ht-Hr) := by
  have hw : 0<‖W‖ := lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hW
  have hD0 := spectralShellNorm_nonneg kr hkr D
  have hU0 := spectralShellNorm_nonneg kt hkt.le U
  have hv := spectralShellNorm_value kt hkt U
  rw [spectralShellNorm_smul,norm_div]
  calc
    _ ≤ (spectralShellNorm kt U/kt)/‖W‖*spectralShellNorm kr D := by
      gcongr
    _ ≤ (C*Real.exp Ht/kt)/(c*Real.exp HR)*(C*Real.exp (HR-Hr)) := by
      gcongr
    _ = _ := action_ratio C c kt HR Ht Hr hc.ne' hkt.ne'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGreenScaledFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing normalization cancels between its value bound and the
Wronskian, so the Green bound is independent of the size of that solution. -/

namespace DefocusingNLS

theorem spectralShellNorm_green_scaled (kr kt A B c N HR Hr Ht : ℝ)
    (hkr : 0 ≤ kr) (hkt : 0 < kt) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : 0 < c) (hN : 0 < N) (D U : ℂ × ℂ) (W : ℂ)
    (hD : spectralShellNorm kr D ≤ A*Real.exp (HR-Hr))
    (hU : spectralShellNorm kt U ≤ B*N*Real.exp Ht)
    (hW : c*N*Real.exp HR ≤ ‖W‖) :
    spectralShellNorm kr ((U.1/W) • D) ≤ A*B/(c*kt)*Real.exp (Ht-Hr) := by
  have hw : 0 < ‖W‖ := lt_of_lt_of_le (by positivity : 0 < c*N*Real.exp HR) hW
  have hD0 := spectralShellNorm_nonneg kr hkr D
  have hU0 := spectralShellNorm_nonneg kt hkt.le U
  have hv := spectralShellNorm_value kt hkt U
  rw [spectralShellNorm_smul,norm_div]
  calc
    _ ≤ (spectralShellNorm kt U/kt)/‖W‖*spectralShellNorm kr D := by gcongr
    _ ≤ (B*N*Real.exp Ht/kt)/(c*N*Real.exp HR)*(A*Real.exp (HR-Hr)) := by gcongr
    _ = _ := by
      rw [Real.exp_sub,Real.exp_sub]
      field_simp

theorem spectralScalarGreenState_scaled_bound
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (k H : ℝ → ℝ)
    (A B c N HR r t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hN : 0 < N)
    (hkr : 0 < k r) (hkt : 0 < k t)
    (hD : ∀ s ∈ ({r,t} : Set ℝ), spectralShellNorm (k s) (D s) ≤ A*Real.exp (HR-H s))
    (hU : ∀ s ∈ ({r,t} : Set ℝ), spectralShellNorm (k s) (U s) ≤ B*N*Real.exp (H s))
    (hW : c*N*Real.exp HR ≤ ‖W‖)
    (hH : AntitoneOn H (Set.Icc (min r t) (max r t))) :
    spectralShellNorm (k r) (spectralScalarGreenState D U W r t) ≤ A*B/(c*k t) := by
  have hrr : r ∈ ({r,t} : Set ℝ) := by simp only [Set.mem_insert_iff,true_or]
  have htt : t ∈ ({r,t} : Set ℝ) := by simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_true]
  have hrmem : r ∈ Set.Icc (min r t) (max r t) := ⟨min_le_left _ _,le_max_left _ _⟩
  have htmem : t ∈ Set.Icc (min r t) (max r t) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hconst : 0 ≤ A*B/(c*k t) := by positivity
  by_cases hrt : r ≤ t
  · rw [spectralScalarGreenState,ite_eq_left hrt]
    apply (spectralShellNorm_green_scaled (k r) (k t) A B c N HR (H r) (H t)
      hkr.le hkt hA hB hc hN (D r) (U t) W (hD r hrr) (hU t htt) hW).trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hH hrmem htmem hrt))) hconst
  · rw [spectralScalarGreenState,ite_eq_right hrt]
    have hw : 0 < ‖W‖ := lt_of_lt_of_le (by positivity : 0 < c*N*Real.exp HR) hW
    rw [spectralShellNorm_smul,norm_div]
    have hvalue := spectralShellNorm_value (k t) hkt (D t)
    have hvalue' := hvalue.trans (div_le_div_of_nonneg_right (hD t htt) hkt.le)
    have hUnonneg := spectralShellNorm_nonneg (k r) hkr.le (U r)
    calc
      _ ≤ (A*Real.exp (HR-H t)/(k t))/(c*N*Real.exp HR)*(B*N*Real.exp (H r)) := by
        gcongr
        exact hU r hrr
      _ = A*B/(c*k t)*Real.exp (H r-H t) := by
        rw [Real.exp_sub,Real.exp_sub]
        field_simp
      _ ≤ A*B/(c*k t) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hH htmem hrmem (le_of_not_ge hrt)))) hconst

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarTransferKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The initial-value transfer kernel of an approximate scalar frame.
Its exponential factor involves only the difference of the same channel's action. -/

namespace DefocusingNLS

theorem spectralShellNorm_neg (k : ℝ) (u : ℂ × ℂ) :
    spectralShellNorm k (-u)=spectralShellNorm k u := by
  simp only [spectralShellNorm,Prod.fst_neg,Prod.snd_neg,norm_neg]

theorem spectralShellNorm_sub_le (k : ℝ) (hk : 0≤ k) (u v : ℂ × ℂ) :
    spectralShellNorm k (u-v)≤ spectralShellNorm k u+spectralShellNorm k v := by
  simpa only [sub_eq_add_neg,spectralShellNorm_neg] using spectralShellNorm_add_le k hk u (-v)

theorem spectralScalarTransferKernel_bound
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (kr kt C c Hr Ht r t : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c) (hW : c≤‖W‖)
    (hDr : spectralShellNorm kr (D r)≤ C*Real.exp Hr)
    (hDt : spectralShellNorm kt (D t)≤ C*Real.exp Ht)
    (hUr : spectralShellNorm kr (U r)≤ C*Real.exp (-Hr))
    (hUt : spectralShellNorm kt (U t)≤ C*Real.exp (-Ht)) :
    spectralShellNorm kr (spectralScalarTransferKernel D U W r t)≤
      (2*C^2/(c*kt))*Real.exp |Hr-Ht| := by
  have hW0 : c*Real.exp 0≤‖W‖ := by simpa only [Real.exp_zero,mul_one] using hW
  have hfirst := spectralShellNorm_green_factor kr kt C c 0 Hr Ht hkr hkt hC hc
    (U r) (D t) W (by simpa only [zero_sub] using hUr) hDt hW0
  have hsecond := spectralShellNorm_green_factor kr kt C c 0 (-Hr) (-Ht) hkr hkt hC hc
    (D r) (U t) W (by simpa only [zero_sub,neg_neg] using hDr) hUt hW0
  have hc0 : 0≤ C^2/(c*kt) := by positivity
  have h1 : Ht-Hr≤|Hr-Ht| := by simpa only [abs_sub_comm] using le_abs_self (Ht-Hr)
  have h2 : -Ht- -Hr≤|Hr-Ht| := by linarith [le_abs_self (Hr-Ht)]
  calc
    _ ≤ spectralShellNorm kr (((D t).1/W) • U r)+
        spectralShellNorm kr (((U t).1/W) • D r) := spectralShellNorm_sub_le kr hkr _ _
    _ ≤ C^2/(c*kt)*Real.exp (Ht-Hr)+C^2/(c*kt)*Real.exp (-Ht- -Hr) :=
      add_le_add hfirst hsecond
    _ ≤ C^2/(c*kt)*Real.exp |Hr-Ht|+C^2/(c*kt)*Real.exp |Hr-Ht| :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hc0)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hc0)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarInitialBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The homogeneous term in variation of constants is controlled in the same
weighted norm as the forcing kernel. -/

namespace DefocusingNLS

theorem spectralScalarWronskian_shell_bound (k : ℝ) (hk : 0<k) (u v : ℂ × ℂ) :
    ‖spectralScalarWronskian u v‖≤ spectralShellNorm k u*spectralShellNorm k v := by
  have he : spectralShellNorm k u*spectralShellNorm k v=
      k^2*‖u.1‖*‖v.1‖+‖u.1‖*‖v.2‖+‖u.2‖*‖v.1‖+
        k⁻¹^2*‖u.2‖*‖v.2‖ := by
    dsimp only [spectralShellNorm]
    field_simp
    ring
  have hb : ‖spectralScalarWronskian u v‖≤‖u.1‖*‖v.2‖+‖u.2‖*‖v.1‖ := by
    simpa only [spectralScalarWronskian,norm_mul] using norm_sub_le (u.1*v.2) (u.2*v.1)
  rw [he]
  have h₁ : 0≤k^2*‖u.1‖*‖v.1‖ := by positivity
  have h₂ : 0≤k⁻¹^2*‖u.2‖*‖v.2‖ := by positivity
  linarith

theorem spectralScalarInitialTerm_bound
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (q : ℂ × ℂ)
    (kr kt C c Hr Ht r t : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c) (hW : c≤‖W‖)
    (hDr : spectralShellNorm kr (D r)≤ C*Real.exp Hr)
    (hDt : spectralShellNorm kt (D t)≤ C*Real.exp Ht)
    (hUr : spectralShellNorm kr (U r)≤ C*Real.exp (-Hr))
    (hUt : spectralShellNorm kt (U t)≤ C*Real.exp (-Ht)) :
    spectralShellNorm kr ((spectralScalarWronskian q (U t)/W) • D r+
      (spectralScalarWronskian (D t) q/W) • U r)≤
      (2*C^2/c)*Real.exp |Hr-Ht| * spectralShellNorm kt q := by
  have hW0 : 0<‖W‖ := hc.trans_le hW
  have hn := spectralShellNorm_nonneg kt hkt.le q
  have hd0 := spectralShellNorm_nonneg kr hkr (D r)
  have hu0 := spectralShellNorm_nonneg kr hkr (U r)
  have hU0 := spectralShellNorm_nonneg kt hkt.le (U t)
  have hD0 := spectralShellNorm_nonneg kt hkt.le (D t)
  have hexp1 : Hr-Ht≤|Hr-Ht| := le_abs_self _
  have hexp2 : Ht-Hr≤|Hr-Ht| := by simpa only [abs_sub_comm] using le_abs_self (Ht-Hr)
  have hfirst : (spectralShellNorm kt q*spectralShellNorm kt (U t))/‖W‖*
      spectralShellNorm kr (D r)≤ C^2/c*Real.exp (Hr-Ht)*spectralShellNorm kt q := by
    calc
      _ ≤ (spectralShellNorm kt q*(C*Real.exp (-Ht)))/c*(C*Real.exp Hr) := by gcongr
      _ = _ := by rw [Real.exp_sub,Real.exp_neg]; field_simp
  have hsecond : (spectralShellNorm kt (D t)*spectralShellNorm kt q)/‖W‖*
      spectralShellNorm kr (U r)≤ C^2/c*Real.exp (Ht-Hr)*spectralShellNorm kt q := by
    calc
      _ ≤ ((C*Real.exp Ht)*spectralShellNorm kt q)/c*(C*Real.exp (-Hr)) := by gcongr
      _ = _ := by rw [Real.exp_sub,Real.exp_neg]; field_simp
  calc
    _ ≤ spectralShellNorm kr ((spectralScalarWronskian q (U t)/W) • D r)+
        spectralShellNorm kr ((spectralScalarWronskian (D t) q/W) • U r) :=
      spectralShellNorm_add_le kr hkr _ _
    _ = ‖spectralScalarWronskian q (U t)‖/‖W‖*spectralShellNorm kr (D r)+
        ‖spectralScalarWronskian (D t) q‖/‖W‖*spectralShellNorm kr (U r) := by
      rw [spectralShellNorm_smul,spectralShellNorm_smul,norm_div,norm_div]
    _ ≤ (spectralShellNorm kt q*spectralShellNorm kt (U t))/‖W‖*spectralShellNorm kr (D r)+
        (spectralShellNorm kt (D t)*spectralShellNorm kt q)/‖W‖*spectralShellNorm kr (U r) := by
      gcongr
      · exact spectralScalarWronskian_shell_bound kt hkt _ _
      · exact spectralScalarWronskian_shell_bound kt hkt _ _
    _ ≤ C^2/c*Real.exp (Hr-Ht)*spectralShellNorm kt q+
        C^2/c*Real.exp (Ht-Hr)*spectralShellNorm kt q := add_le_add hfirst hsecond
    _ ≤ C^2/c*Real.exp |Hr-Ht| * spectralShellNorm kt q+
        C^2/c*Real.exp |Hr-Ht| * spectralShellNorm kt q := by gcongr
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarFiniteExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Existence of the scalar comparison solutions on every compact interval,
using the weighted Picard construction. -/

open Set
namespace DefocusingNLS

theorem spectralScalarField_lipschitz (V : ℂ) (u v : ℂ × ℂ) :
    ‖spectralScalarField V u-spectralScalarField V v‖≤(1+‖V‖)*‖u-v‖ := by
  have hfst : ‖u.1-v.1‖≤‖u-v‖ := norm_fst_le (u-v)
  have hsnd : ‖u.2-v.2‖≤‖u-v‖ := norm_snd_le (u-v)
  have he : -V*u.1- -V*v.1= -V*(u.1-v.1) := by ring
  change max ‖u.2-v.2‖ ‖-V*u.1- -V*v.1‖≤_
  rw [he,norm_mul,norm_neg]
  apply max_le
  · nlinarith [mul_nonneg (norm_nonneg V) (norm_nonneg (u-v))]
  · have hh := mul_le_mul_of_nonneg_left hfst (norm_nonneg V)
    nlinarith [norm_nonneg (u-v)]

theorem spectralScalar_finite_exists (a b B : ℝ) (hab : a≤b) (hB : 0≤B)
    (V : ℝ → ℂ) (hV : Continuous V) (hbound : ∀ r ∈ Icc a b, ‖V r‖≤B)
    (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q a=x ∧
      ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField (V r) (q r)) r := by
  have hT : 0≤b-a := sub_nonneg.mpr hab
  have hF (t : Icc (0 : ℝ) (b-a)) (u v : ℂ × ℂ) :
      ‖spectralScalarFiniteField a (b-a) V hV (t,u)-spectralScalarFiniteField a (b-a) V hV (t,v)‖≤
        (1+B)*‖u-v‖ := by
    apply (spectralScalarField_lipschitz (V (a+t)) u v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have ht : a+(t : ℝ) ∈ Icc a b := by constructor <;> linarith [t.2.1,t.2.2]
    linarith [hbound _ ht]
  obtain ⟨z,hz,hz0,hzd⟩ := exists_radial_finite_solution (b-a) hT
    (spectralScalarFiniteField a (b-a) V hV) (1+B) (by positivity) hF x
  refine ⟨fun r => z (r-a),hz.comp (continuous_id.sub continuous_const),?_,?_⟩
  · simpa only [sub_self] using hz0
  · intro r hr
    have ht : r-a ∈ Icc (0 : ℝ) (b-a) := by constructor <;> linarith [hr.1,hr.2]
    have hd := (hzd (r-a) ht).scomp r ((hasDerivAt_id r).sub_const a)
    simp only [Function.comp_def,one_smul,id_eq] at hd
    change HasDerivAt (fun t => z (t-a)) (spectralScalarField (V (a+(r-a))) (z (r-a))) r at hd
    simpa only [show a+(r-a)=r by ring] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarLocalExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Scalar comparison solutions need only local coefficient continuity on the
interval under consideration. The coefficient is extended by clamping. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_local_exists (a b : ℝ) (hab : a≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q a=x ∧
      ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField (V r) (q r)) r := by
  let W := fun r : ℝ => V (projIcc a b hab r)
  have hW : Continuous W := hV.domRestrict.comp continuous_projIcc
  have hWeq (r : ℝ) (hr : r ∈ Icc a b) : W r=V r := by
    simp only [W,projIcc_of_mem _ hr]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hbound (r : ℝ) (hr : r ∈ Icc a b) : ‖W r‖≤ max B 0 := by
    rw [hWeq r hr]
    exact (hB r hr).trans (le_max_left _ _)
  obtain ⟨q,hq,hqa,hqd⟩ := spectralScalar_finite_exists a b (max B 0) hab
    (le_max_right _ _) W hW hbound x
  refine ⟨q,hq,hqa,?_⟩
  intro r hr
  simpa only [hWeq r hr] using hqd r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarReverseTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Wronskian duality turns a forward bound for all scalar solutions into a
reverse bound. The comparison basis is constructed, not assumed. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_eq (a b : ℝ) (hab : a≤ b) (V : ℝ → ℂ)
    (D U : ℝ → ℂ × ℂ) (hD : ContinuousOn D (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hDD : ∀ t ∈ Ioo a b, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hUD : ∀ t ∈ Ioo a b, HasDerivAt U (spectralScalarField (V t) (U t)) t) :
    spectralScalarWronskian (D b) (U b)=spectralScalarWronskian (D a) (U a) := by
  have hc : ContinuousOn (fun t => spectralScalarWronskian (D t) (U t)) (Icc a b) :=
    (hD.fst.mul hU.snd).sub (hD.snd.mul hU.fst)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) := spectralScalarWronskian_hasDerivAt D U (V t) t
    (hDD t ht) (hUD t ht)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    (intervalIntegrable_const (c := (0 : ℂ)))
  simpa only [intervalIntegral.integral_zero,sub_eq_zero] using he.symm

theorem spectralScalarWronskian_coordinate_norm (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    spectralShellNorm k u=
      ‖spectralScalarWronskian u (0,(k : ℂ))‖+
      ‖spectralScalarWronskian ((k⁻¹ : ℂ),0) u‖ := by
  simp only [spectralShellNorm,spectralScalarWronskian,mul_zero,zero_mul,sub_zero,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,norm_inv]
  ring

theorem spectralScalar_reverse_transfer (a b ka kb C : ℝ) (hab : a≤ b)
    (hka : 0<ka) (hkb : 0<kb) (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b))
    (hforward : ∀ u : ℝ → ℂ × ℂ, ContinuousOn u (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt u (spectralScalarField (V t) (u t)) t) →
      spectralShellNorm kb (u b)≤ C*spectralShellNorm ka (u a))
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc a b))
    (hqD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t) :
    spectralShellNorm ka (q a)≤(2*C)*spectralShellNorm kb (q b) := by
  obtain ⟨D,hD,hDa,hDD⟩ := spectralScalar_local_exists a b hab V hV ((ka⁻¹ : ℂ),0)
  obtain ⟨U,hU,hUa,hUD⟩ := spectralScalar_local_exists a b hab V hV (0,(ka : ℂ))
  have hDD' (t : ℝ) (ht : t ∈ Ioo a b) := hDD t ⟨ht.1.le,ht.2.le⟩
  have hUD' (t : ℝ) (ht : t ∈ Ioo a b) := hUD t ⟨ht.1.le,ht.2.le⟩
  have hDnorm : spectralShellNorm ka (D a)=1 := by
    rw [hDa]
    simp only [spectralShellNorm,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hka,
      norm_zero,mul_zero,add_zero,mul_inv_cancel₀ hka.ne']
  have hUnorm : spectralShellNorm ka (U a)=1 := by
    rw [hUa]
    simp only [spectralShellNorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hka,
      norm_zero,mul_zero,zero_add,inv_mul_cancel₀ hka.ne']
  have hDb : spectralShellNorm kb (D b)≤ C := by simpa only [hDnorm,mul_one] using hforward D hD.continuousOn hDD'
  have hUb : spectralShellNorm kb (U b)≤ C := by simpa only [hUnorm,mul_one] using hforward U hU.continuousOn hUD'
  have hWqU := spectralScalarWronskian_eq a b hab V q U hq hU.continuousOn hqD hUD'
  have hWDq := spectralScalarWronskian_eq a b hab V D q hD.continuousOn hq hDD' hqD
  have hNq : 0≤ spectralShellNorm kb (q b) := spectralShellNorm_nonneg kb hkb.le _
  calc
    _ = ‖spectralScalarWronskian (q a) (U a)‖+‖spectralScalarWronskian (D a) (q a)‖ := by
      rw [hUa,hDa]
      exact spectralScalarWronskian_coordinate_norm ka hka (q a)
    _ = ‖spectralScalarWronskian (q b) (U b)‖+‖spectralScalarWronskian (D b) (q b)‖ := by rw [hWqU,hWDq]
    _ ≤ spectralShellNorm kb (q b)*spectralShellNorm kb (U b)+
        spectralShellNorm kb (D b)*spectralShellNorm kb (q b) :=
      add_le_add (spectralScalarWronskian_shell_bound kb hkb _ _)
        (spectralScalarWronskian_shell_bound kb hkb _ _)
    _ ≤ spectralShellNorm kb (q b)*C+C*spectralShellNorm kb (q b) :=
      add_le_add (mul_le_mul_of_nonneg_left hUb hNq) (mul_le_mul_of_nonneg_right hDb hNq)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDirichletGreenScaled
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A Dirichlet/outgoing Green construction with separate transfer constants
and arbitrary nonzero outgoing normalization. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_dirichlet_green_scaled_data (R E A B c N : ℝ) (hRE : R ≤ E)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hN : 0 < N) (V : ℝ → ℂ) (k H : ℝ → ℝ)
    (hV : ContinuousOn V (Icc R E)) (hk : ∀ r ∈ Icc R E, 0 < k r)
    (hH : AntitoneOn H (Icc R E)) (U : ℝ → ℂ × ℂ)
    (hUc : ContinuousOn U (Icc R E))
    (hUD : ∀ r ∈ Ioo R E, HasDerivAt U (spectralScalarField (V r) (U r)) r)
    (hUb : ∀ r ∈ Icc R E, spectralShellNorm (k r) (U r) ≤ B*N*Real.exp (H r))
    (hUR : c*N*Real.exp (H R) ≤ k R*‖(U R).1‖)
    (htransfer : ∀ q : ℝ → ℂ × ℂ, ContinuousOn q (Icc R E) →
      (∀ r ∈ Ioo R E, HasDerivAt q (spectralScalarField (V r) (q r)) r) →
      ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r) ≤
        A*Real.exp (H R-H r)*spectralShellNorm (k R) (q R)) :
    ∃ (D : ℝ → ℂ × ℂ) (W : ℂ),
      Continuous D ∧ D R = (0,(k R : ℂ)) ∧
      (∀ r ∈ Icc R E, HasDerivAt D (spectralScalarField (V r) (D r)) r) ∧
      W ≠ 0 ∧
      (∀ r ∈ Icc R E, spectralScalarWronskian (D r) (U r) = W) ∧
      (∀ r ∈ Icc R E, spectralShellNorm (k r) (D r) ≤ A*Real.exp (H R-H r)) ∧
      c*N*Real.exp (H R) ≤ ‖W‖ ∧
      ∀ r ∈ Icc R E, ∀ t ∈ Icc R E,
        spectralShellNorm (k r) (spectralScalarGreenState D U W r t) ≤ A*B/(c*k t) := by
  obtain ⟨D,hDc,hDR,hDD⟩ := spectralScalar_local_exists R E hRE V hV (0,(k R : ℂ))
  have hkR := hk R ⟨le_rfl,hRE⟩
  let W := spectralScalarWronskian (D R) (U R)
  have hWnorm : ‖W‖ = k R*‖(U R).1‖ := by
    simp only [W,hDR,spectralScalarWronskian,zero_mul,zero_sub,norm_neg,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hkR]
  have hW : c*N*Real.exp (H R) ≤ ‖W‖ := hWnorm ▸ hUR
  have hW0 : W ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (mul_pos hc hN) (Real.exp_pos _)) hW)
  have hDN : spectralShellNorm (k R) (D R) = 1 := by
    rw [hDR]
    simp only [spectralShellNorm,norm_zero,mul_zero,zero_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hkR,inv_mul_cancel₀ hkR.ne']
  have hDb (r : ℝ) (hr : r ∈ Icc R E) :
      spectralShellNorm (k r) (D r) ≤ A*Real.exp (H R-H r) := by
    simpa only [hDN,mul_one] using htransfer D hDc.continuousOn
      (fun t ht => hDD t ⟨ht.1.le,ht.2.le⟩) r hr
  have hdet (r : ℝ) (hr : r ∈ Icc R E) : spectralScalarWronskian (D r) (U r) = W := by
    have hsub : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
    exact spectralScalarWronskian_eq R r hr.1 V D U (hDc.continuousOn.mono hsub)
      (hUc.mono hsub) (fun t ht => hDD t ⟨ht.1.le,ht.2.le.trans hr.2⟩)
      (fun t ht => hUD t ⟨ht.1,ht.2.trans_le hr.2⟩)
  refine ⟨D,W,hDc,hDR,hDD,hW0,hdet,hDb,hW,?_⟩
  intro r hr t ht
  apply spectralScalarGreenState_scaled_bound D U W k H A B c N (H R) r t hA hB hc hN (hk r hr) (hk t ht)
  · intro s hs
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hs : s = r ∨ s = t) with rfl | rfl
    · exact hDb _ hr
    · exact hDb _ ht
  · intro s hs
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hs : s = r ∨ s = t) with rfl | rfl
    · exact hUb _ hr
    · exact hUb _ ht
  · exact hW
  · exact hH.mono (fun s hs => ⟨(le_min hr.1 ht.1).trans hs.1,
      hs.2.trans (max_le hr.2 ht.2)⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreenRepresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Mixed endpoint variation of constants. Every actual scalar solution is
recovered from its left outgoing coefficient, right Dirichlet coefficient,
and the Green integral, without a separate uniqueness assumption. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_forced
    (D U : ℝ → ℂ × ℂ) (V f g : ℂ) (r : ℝ)
    (hD : HasDerivAt D (spectralScalarField V (D r)+(0,f)) r)
    (hU : HasDerivAt U (spectralScalarField V (U r)+(0,g)) r) :
    HasDerivAt (fun t => spectralScalarWronskian (D t) (U t))
      ((D r).1*g-f*(U r).1) r := by
  have hD₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hD₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hU₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have hU₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  apply ((hD₁.mul hU₂).sub (hD₂.mul hU₁)).congr_deriv
  dsimp only [spectralScalarField,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',Function.comp_apply,Prod.fst_add,Prod.snd_add]
  ring

theorem spectralScalarWronskian_decomposition (D U q : ℂ × ℂ) (W : ℂ)
    (hW : W≠0) (hdet : spectralScalarWronskian D U=W) :
    (spectralScalarWronskian q U/W) • D +
      (spectralScalarWronskian D q/W) • U=q := by
  have he : D.1*U.2-D.2*U.1=W := hdet
  apply Prod.ext
  · dsimp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,spectralScalarWronskian]
    field_simp
    linear_combination q.1*he
  · dsimp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,spectralScalarWronskian]
    field_simp
    linear_combination q.2*he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integration in the scaled value/derivative norm on a finite interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralShellNorm_integral_le (a b k : ℝ) (hab : a≤ b) (hk : 0≤ k)
    (F : ℝ → ℂ × ℂ) (hF : ContinuousOn F (Icc a b)) :
    spectralShellNorm k (∫ t in a..b, F t)≤∫ t in a..b, spectralShellNorm k (F t) := by
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF
  have hif := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF.fst.norm
  have hig := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF.snd.norm
  have hf := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hi
  have hg := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hi
  change (∫ t in a..b, (F t).1)=(∫ t in a..b, F t).1 at hf
  change (∫ t in a..b, (F t).2)=(∫ t in a..b, F t).2 at hg
  dsimp only [spectralShellNorm]
  rw [← hf,← hg,intervalIntegral.integral_add (hif.const_mul k) (hig.const_mul k⁻¹),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) hk)
    (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) (inv_nonneg.mpr hk))

theorem spectralShellNorm_integral_bound (a b k : ℝ) (hab : a≤ b) (hk : 0≤ k)
    (F : ℝ → ℂ × ℂ) (B : ℝ → ℝ)
    (hF : ContinuousOn F (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hbound : ∀ t ∈ Icc a b, spectralShellNorm k (F t)≤ B t) :
    spectralShellNorm k (∫ t in a..b, F t)≤∫ t in a..b, B t := by
  apply (spectralShellNorm_integral_le a b k hab hk F hF).trans
  have hN : ContinuousOn (fun t => spectralShellNorm k (F t)) (Icc a b) :=
    (continuousOn_const.mul hF.fst.norm).add (continuousOn_const.mul hF.snd.norm)
  exact intervalIntegral.integral_mono_on hab
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hN)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hB) hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarDuhamel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Initial-value variation of constants on a closed shell. The frame and the
solution need differential equations only in the interior. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarDuhamel_representation
    (R E : ℝ) (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W≠0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t)=W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (r : ℝ) (hr : r ∈ Icc R E) :
    q r=(spectralScalarWronskian (q R) (U R)/W) • D r +
      (spectralScalarWronskian (D R) (q R)/W) • U r +
      spectralScalarDuhamelIntegral R D U W f r := by
  let A := fun t => spectralScalarWronskian (D t) (q t)/W
  let B := fun t => spectralScalarWronskian (q t) (U t)/W
  have hAc : ContinuousOn A (Icc R E) := by dsimp only [A,spectralScalarWronskian]; fun_prop
  have hBc : ContinuousOn B (Icc R E) := by dsimp only [B,spectralScalarWronskian]; fun_prop
  have hAD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt A ((D t).1*f t/W) t := by
    have hd : HasDerivAt D (spectralScalarField (V t) (D t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hD t ht
    simpa only [zero_mul,sub_zero] using
      (spectralScalarWronskian_forced D q (V t) 0 (f t) t hd (hq t ht)).div_const W
  have hBD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt B (-((U t).1*f t/W)) t := by
    have hu : HasDerivAt U (spectralScalarField (V t) (U t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hU t ht
    apply ((spectralScalarWronskian_forced q U (V t) (f t) 0 t (hq t ht) hu).div_const W).congr_deriv
    ring
  have hs : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
  have hiA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hAc.mono hs)
    (fun t ht => hAD t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.1 (((hDc.fst.mul hfc).div_const W).mono hs))
  have hiB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hBc.mono hs)
    (fun t ht => hBD t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.1 ((((hUc.fst.mul hfc).div_const W).neg).mono hs))
  rw [intervalIntegral.integral_neg] at hiB
  have ha : A r=A R+∫ t in R..r, (D t).1*f t/W := by linear_combination -hiA
  have hb : B r=B R-∫ t in R..r, (U t).1*f t/W := by linear_combination -hiB
  have he := spectralScalarWronskian_decomposition (D r) (U r) (q r) W hW (hdet r hr)
  change B r • D r+A r • U r=q r at he
  rw [ha,hb] at he
  rw [← he]
  dsimp only [A,B,spectralScalarDuhamelIntegral]
  module

theorem spectralScalarDuhamelIntegral_eq_integral
    (R r : ℝ) (hr : R≤ r) (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hf : ContinuousOn f (Icc R r)) :
    spectralScalarDuhamelIntegral R D U W f r=
      ∫ t in R..r, (f t) • spectralScalarTransferKernel D U W r t := by
  have hA : IntervalIntegrable (fun t => ((D t).1*f t/W) • U r) volume R r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (((hD.fst.mul hf).div_const W).smul continuousOn_const)
  have hB : IntervalIntegrable (fun t => ((U t).1*f t/W) • D r) volume R r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (((hU.fst.mul hf).div_const W).smul continuousOn_const)
  have he (t : ℝ) : (f t) • spectralScalarTransferKernel D U W r t=
      ((D t).1*f t/W) • U r-((U t).1*f t/W) • D r := by
    dsimp only [spectralScalarTransferKernel]
    rw [smul_sub,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub hA hB,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDuhamelEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A weighted estimate for the actual Duhamel integral, with its same-channel
exponential factor retained for the subsequent Gronwall step. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarDuhamelIntegral_bound (R r kr : ℝ) (hr : R≤ r) (hk : 0≤ kr)
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ) (B : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hf : ContinuousOn f (Icc R r)) (hB : ContinuousOn B (Icc R r))
    (hbound : ∀ t ∈ Icc R r, spectralShellNorm kr (spectralScalarTransferKernel D U W r t)≤ B t) :
    spectralShellNorm kr (spectralScalarDuhamelIntegral R D U W f r)≤
      ∫ t in R..r, B t*‖f t‖ := by
  rw [spectralScalarDuhamelIntegral_eq_integral R r hr D U W f hD hU hf]
  have hK : ContinuousOn (fun t => spectralScalarTransferKernel D U W r t) (Icc R r) :=
    ((hD.fst.div_const W).smul continuousOn_const).sub
      ((hU.fst.div_const W).smul continuousOn_const)
  apply spectralShellNorm_integral_bound R r kr hr hk _ _ (hf.smul hK) (hB.mul hf.norm)
  intro t ht
  change spectralShellNorm kr ((f t) • spectralScalarTransferKernel D U W r t)≤ B t*‖f t‖
  rw [spectralShellNorm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

theorem spectralScalarDuhamelIntegral_residual_bound
    (R r A : ℝ) (hr : R≤ r) (hA : 0≤ A)
    (D U q : ℝ → ℂ × ℂ) (W : ℂ) (e : ℝ → ℂ) (k H : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hq : ContinuousOn q (Icc R r)) (he : ContinuousOn e (Icc R r))
    (hk : ContinuousOn k (Icc R r)) (hH : ContinuousOn H (Icc R r))
    (hk0 : ∀ t ∈ Icc R r, 0<k t)
    (hbound : ∀ t ∈ Icc R r,
      spectralShellNorm (k r) (spectralScalarTransferKernel D U W r t)≤
        A/k t*Real.exp (H r-H t)) :
    spectralShellNorm (k r) (spectralScalarDuhamelIntegral R D U W (fun t => e t*(q t).1) r)≤
      ∫ t in R..r, (A*‖e t‖/(k t)^2)*Real.exp (H r-H t)*spectralShellNorm (k t) (q t) := by
  have hkc : ContinuousOn (fun t => A/k t*Real.exp (H r-H t)) (Icc R r) :=
    (continuousOn_const.div hk (fun t ht => (hk0 t ht).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hH))
  have hb := spectralScalarDuhamelIntegral_bound R r (k r) hr (hk0 r ⟨hr,le_rfl⟩).le
    D U W (fun t => e t*(q t).1) _ hD hU (he.mul hq.fst) hkc hbound
  apply hb.trans
  have hN : ContinuousOn (fun t => spectralShellNorm (k t) (q t)) (Icc R r) :=
    (hk.mul hq.fst.norm).add (hk.inv₀ (fun t ht => (hk0 t ht).ne') |>.mul hq.snd.norm)
  have hright : ContinuousOn
      (fun t => (A*‖e t‖/(k t)^2)*Real.exp (H r-H t)*spectralShellNorm (k t) (q t)) (Icc R r) :=
    (((continuousOn_const.mul he.norm).div (hk.pow 2) (fun t ht => pow_ne_zero _ (hk0 t ht).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hH))).mul hN
  apply intervalIntegral.integral_mono_on hr
    (ContinuousOn.intervalIntegrable_of_Icc hr (hkc.mul (he.mul hq.fst).norm))
    (ContinuousOn.intervalIntegrable_of_Icc hr hright)
  intro t ht
  dsimp only [Pi.mul_apply]
  have hkt := hk0 t ht
  rw [norm_mul]
  calc
    _ ≤ (A/k t*Real.exp (H r-H t))*(‖e t‖*(spectralShellNorm (k t) (q t)/k t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (spectralShellNorm_value (k t) (hk0 t ht) (q t)) (norm_nonneg _)
    _ = _ := by field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBWeightedPrimitives
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two exact weighted primitives used in the outer WKB residual integral. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_integral_cube (a b : ℝ) (hab : a≤b) (p g : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, g t/(p t)^3)=2/p a-2/p b := by
  let A := fun t => (-2 : ℝ)*(p t)⁻¹
  have hAc : ContinuousOn A (Icc a b) := continuousOn_const.mul (hp.inv₀ (fun t ht => (hp0 t ht).ne'))
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (g t/(p t)^3) t := by
    apply ((hD t ht).inv (hp0 t ⟨ht.1.le,ht.2.le⟩).ne' |>.const_mul (-2)).congr_deriv
    field_simp
  have hi : IntervalIntegrable (fun t => g t/(p t)^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 3) (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc hAd hi
  dsimp only [A] at he
  calc
    _ = -2*(p b)⁻¹-(-2*(p a)⁻¹) := he
    _ = _ := by ring

theorem spectralWKB_integral_fifth (a b : ℝ) (hab : a≤b) (p g : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, g t/(p t)^5)=2/(3*(p a)^3)-2/(3*(p b)^3) := by
  let A := fun t => (-2/3 : ℝ)*((p t)^3)⁻¹
  have hAc : ContinuousOn A (Icc a b) :=
    continuousOn_const.mul ((hp.pow 3).inv₀ (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (g t/(p t)^5) t := by
    apply (((hD t ht).pow 3).inv (pow_ne_zero _ (hp0 t ⟨ht.1.le,ht.2.le⟩).ne') |>.const_mul (-2/3)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [(hp0 t ⟨ht.1.le,ht.2.le⟩).ne']
    ring
  have hi : IntervalIntegrable (fun t => g t/(p t)^5) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 5) (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc hAd hi
  dsimp only [A] at he
  calc
    _ = (-2/3)*((p b)^3)⁻¹-((-2/3)*((p a)^3)⁻¹) := he
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralInverseCubeIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact inverse-cubic integration for the far oscillatory error. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_inverse_cube_integral (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ t in a..b, 1/t^3)=1/(2*a^2)-1/(2*b^2) := by
  let A := fun t : ℝ => (-1/2)*(t^2)⁻¹
  have hp (t : ℝ) (ht : t ∈ Icc a b) : t≠0 := (ha.trans_le ht.1).ne'
  have hAc : ContinuousOn A (Icc a b) :=
    continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hp t ht)))
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (1/t^3) t := by
    apply (((hasDerivAt_id t).pow 2).inv (pow_ne_zero _ (hp t ⟨ht.1.le,ht.2.le⟩)) |>.const_mul (-1/2)).congr_deriv
    simp only [Pi.pow_apply,id_eq]
    field_simp [hp t ⟨ht.1.le,ht.2.le⟩]
    ring
  have hi : IntervalIntegrable (fun t => 1/t^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero _ (hp t ht)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc hAd hi
  dsimp only [A] at he
  calc
    _ = (-1/2)*(b^2)⁻¹-(-1/2)*(a^2)⁻¹ := he
    _ = _ := by ring

theorem spectral_inverse_cube_bound (a b : ℝ) (ha : 0<a) (hab : a≤b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (hbound : ∀ t ∈ Icc a b, f t≤64/t^3) :
    (∫ t in a..b, f t)≤32/a^2 := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) : t≠0 := (ha.trans_le ht.1).ne'
  have hi : IntervalIntegrable (fun t => 64/t^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero _ (hp t ht)))
  calc
    _ ≤ ∫ t in a..b, 64/t^3 := intervalIntegral.integral_mono_on hab
      (hf.intervalIntegrable_of_Icc hab) hi hbound
    _ = 64*(1/(2*a^2)-1/(2*b^2)) := by
      rw [show (fun t : ℝ => 64/t^3)=(fun t => 64*(1/t^3)) by funext t; ring,
        intervalIntegral.integral_const_mul,spectral_inverse_cube_integral a b ha hab]
    _ ≤ 32/a^2 := by
      have hb : 0<b := ha.trans_le hab
      have hh : 0≤1/(2*b^2) := by positivity
      calc
        _ ≤ 64*(1/(2*a^2)) := by linarith
        _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPotentialResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The WKB residual written in terms of derivatives of the squared momentum.
These are exactly the two terms integrated away from a turning point. -/

namespace DefocusingNLS

theorem spectralWKB_potential_residual (p d e : ℂ) (hp : p≠0) :
    homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))=
      (5/16 : ℂ)*d^2/p^4-e/(4*p^2) := by
  dsimp only [homogeneousSpectralWKBResidual]
  field_simp [hp]
  ring

theorem spectralWKB_potential_residual_norm (p d e : ℂ) (hp : p≠0) :
    ‖homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))‖≤
      (5/16 : ℝ)*‖d‖^2/‖p‖^4+‖e‖/(4*‖p‖^2) := by
  rw [spectralWKB_potential_residual p d e hp]
  have hb := norm_sub_le ((5/16 : ℂ)*d^2/p^4) (e/(4*p^2))
  norm_num only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat] at hb
  exact hb

theorem spectralWKB_potential_residual_weighted (p d e : ℂ) (k : ℝ)
    (hk : 0<k) (hkp : k≤‖p‖) :
    ‖homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))‖/‖p‖≤
      (5/16 : ℝ)*‖d‖^2/k^5+‖e‖/(4*k^3) := by
  have hp0 : 0<‖p‖ := hk.trans_le hkp
  calc
    _ ≤ ((5/16 : ℝ)*‖d‖^2/‖p‖^4+‖e‖/(4*‖p‖^2))/‖p‖ :=
      div_le_div_of_nonneg_right (spectralWKB_potential_residual_norm p d e (norm_pos_iff.mp hp0)) hp0.le
    _ = (5/16 : ℝ)*‖d‖^2/‖p‖^5+‖e‖/(4*‖p‖^3) := by field_simp
    _ ≤ _ := by gcongr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSquareRoot
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuously chosen square root on the positive-real-part region,
with its derivative in the rational form needed by the WKB residual. -/

open Set
namespace DefocusingNLS

theorem spectralComplexSqrt_sq (z : ℂ) : (Complex.sqrt z)^2=z :=
  Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ)≠0)

theorem spectralComplexSqrt_ne_zero (z : ℂ) (hz : z≠0) : Complex.sqrt z≠0 := by
  intro he
  have hh := spectralComplexSqrt_sq z
  rw [he,zero_pow (by decide : 2≠0)] at hh
  exact hz hh.symm

theorem spectralComplexSqrt_hasDerivAt (Z : ℝ → ℂ) (d : ℂ) (r : ℝ)
    (hZ : HasDerivAt Z d r) (hRe : 0<(Z r).re) :
    HasDerivAt (fun t => Complex.sqrt (Z t)) (d/(2*Complex.sqrt (Z r))) r := by
  have hslit : Z r ∈ Complex.slitPlane := Or.inl hRe
  have hp := ((Complex.differentiableAt_sqrt hslit).restrictScalars ℝ).comp r hZ.differentiableAt
  have hpd := hp.hasDerivAt
  have hsq := hpd.pow 2
  have heq : (fun t => (Complex.sqrt (Z t))^2)=Z := funext (fun t => spectralComplexSqrt_sq (Z t))
  change HasDerivAt (fun t => (Complex.sqrt (Z t))^2) _ r at hsq
  rw [heq] at hsq
  have he := hsq.unique hZ
  have hz : Z r≠0 := by intro hz; rw [hz] at hRe; norm_num at hRe
  have hp0 := spectralComplexSqrt_ne_zero (Z r) hz
  apply hpd.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply] at he
  apply (eq_div_iff (mul_ne_zero (by norm_num) hp0)).mpr
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

theorem spectralComplexSqrt_norm_sq (z : ℂ) : ‖Complex.sqrt z‖^2=‖z‖ := by
  simpa only [norm_pow] using congrArg norm (spectralComplexSqrt_sq z)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSquareRootJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact first two momentum derivatives used in the WKB residual. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_slope_hasDerivAt (Z d : ℝ → ℂ) (e : ℂ) (r : ℝ)
    (hZ : HasDerivAt Z (d r) r) (hd : HasDerivAt d e r) (hRe : 0<(Z r).re) :
    HasDerivAt (fun t => d t/(2*Complex.sqrt (Z t)))
      (e/(2*Complex.sqrt (Z r))-(d r)^2/(4*(Complex.sqrt (Z r))^3)) r := by
  have hp := spectralComplexSqrt_hasDerivAt Z (d r) r hZ hRe
  have hz : Z r≠0 := by intro he; rw [he] at hRe; norm_num at hRe
  have hp0 := spectralComplexSqrt_ne_zero (Z r) hz
  apply (hd.div (hp.const_mul 2) (mul_ne_zero (by norm_num) hp0)).congr_deriv
  field_simp [hp0]
  ring

theorem spectralWKBSquaredMomentum_re (sign F gamma : ℝ) :
    (spectralWKBSquaredMomentum sign F gamma).re=sign*F := by
  simp only [spectralWKBSquaredMomentum,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]

theorem spectralWKBSquaredMomentum_norm_lower (sign F gamma : ℝ)
    (hs : sign^2=1) : |F|≤‖spectralWKBSquaredMomentum sign F gamma‖ := by
  have hsign : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have he : |(spectralWKBSquaredMomentum sign F gamma).re|=|F| := by
    rw [spectralWKBSquaredMomentum_re,abs_mul,hsign,one_mul]
  rw [← he]
  exact Complex.abs_re_le_norm _

theorem spectralWKBSqrt_frequency_lower (sign F gamma : ℝ) (hs : sign^2=1) :
    Real.sqrt |F|≤‖Complex.sqrt (spectralWKBSquaredMomentum sign F gamma)‖ := by
  have hn := spectralWKBSquaredMomentum_norm_lower sign F gamma hs
  have hp := spectralComplexSqrt_norm_sq (spectralWKBSquaredMomentum sign F gamma)
  have hsq := Real.sq_sqrt (abs_nonneg F)
  nlinarith [Real.sqrt_nonneg |F|,norm_nonneg (Complex.sqrt (spectralWKBSquaredMomentum sign F gamma))]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleFrequencyJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Momentum jets for the actual scalar Liouville frequency on either side of its turn. -/

namespace DefocusingNLS

theorem spectralLiouvilleSlope_hasDerivAt (eta r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralLiouvilleSlope eta) (spectralLiouvilleSecond eta r) r := by
  have hd := ((hasDerivAt_id r).div_const 8).add
    ((((hasDerivAt_id r).pow 3).inv (pow_ne_zero 3 hr.ne')).const_mul (2*(eta+99/4)))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    dsimp only [spectralLiouvilleSlope,Pi.add_apply,Pi.inv_apply,Pi.pow_apply,id_eq]
    ring
  · dsimp only [spectralLiouvilleSecond,Pi.pow_apply,id_eq]
    field_simp [hr.ne']
    ring

theorem spectralLiouvilleMomentum_hasDerivAt (sign h b eta omega gamma r : ℝ)
    (hr : 0 < r) (hpos : 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega r) :
    HasDerivAt (spectralLiouvilleMomentum sign h b eta omega gamma)
      ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma r)) r := by
  have hd := ((homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega r hr).ofReal_comp.add_const
    (Complex.I*(gamma : ℂ))).const_mul (sign : ℂ)
  exact spectralComplexSqrt_hasDerivAt _ _ r hd
    (by simpa only [spectralWKBSquaredMomentum_re] using hpos)

theorem spectralLiouvilleMomentumSlope_hasDerivAt (sign h b eta omega gamma r : ℝ)
    (hr : 0 < r) (hpos : 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega r) :
    HasDerivAt (fun t => (sign : ℂ)*(spectralLiouvilleSlope eta t : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma t))
      ((sign : ℂ)*(spectralLiouvilleSecond eta r : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma r)-
      ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ))^2/
        (4*(spectralLiouvilleMomentum sign h b eta omega gamma r)^3)) r := by
  have hd := ((homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega r hr).ofReal_comp.add_const
    (Complex.I*(gamma : ℂ))).const_mul (sign : ℂ)
  have he := (spectralLiouvilleSlope_hasDerivAt eta r hr).ofReal_comp.const_mul (sign : ℂ)
  exact spectralComplexSqrt_slope_hasDerivAt _ _ _ r hd he
    (by simpa only [spectralWKBSquaredMomentum_re] using hpos)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSqrtApproximation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex momentum differs from the positive real momentum by at most
|gamma|/sqrt(x). This is the pointwise estimate behind the bounded action error. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_re_nonneg (z : ℂ) : 0≤(Complex.sqrt z).re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

theorem spectralComplexSqrt_approx (x gamma : ℝ) (hx : 0<x) :
    ‖Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))-(Real.sqrt x : ℂ)‖≤
      |gamma|/Real.sqrt x := by
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))
  let s := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hp := spectralComplexSqrt_sq ((x : ℂ)+Complex.I*(gamma : ℂ))
  have hsC : (s : ℂ)^2=(x : ℂ) := by
    exact_mod_cast Real.sq_sqrt hx.le
  have hre : 0≤ p.re := spectralComplexSqrt_re_nonneg _
  have hsum : s≤‖p+(s : ℂ)‖ := by
    have hh := Complex.re_le_norm (p+(s : ℂ))
    simp only [Complex.add_re,Complex.ofReal_re] at hh
    linarith
  have he : (p-(s : ℂ))*(p+(s : ℂ))=Complex.I*(gamma : ℂ) := by
    change p^2=(x : ℂ)+Complex.I*(gamma : ℂ) at hp
    linear_combination hp-hsC
  have hn : ‖p-(s : ℂ)‖*‖p+(s : ℂ)‖=|gamma| := by
    have hh := congrArg norm he
    simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using hh
  apply (le_div_iff₀ hs).mpr
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg (p-(s : ℂ)))).trans_eq hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleActionOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real forbidden action decreases toward its endpoint. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_action_antitone (h b eta omega gamma R E : ℝ)
    (hR : 0 < R)
    (hF : ∀ t ∈ Icc R E, 0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
    AntitoneOn (fun r => (∫ t in r..E, p t).re) (Icc R E) := by
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
  have hpc : ContinuousOn p (Icc R E) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt (-1) h b eta omega gamma t
      (hR.trans_le ht.1) (hF t ht)).continuousAt.continuousWithinAt
  change AntitoneOn (fun r => (∫ t in r..E, p t).re) (Icc R E)
  intro r hr s hs hrs
  have hi₁ : IntervalIntegrable p volume r s :=
    (hpc.mono (Icc_subset_Icc hr.1 hs.2)).intervalIntegrable_of_Icc hrs
  have hi₂ : IntervalIntegrable p volume s E :=
    (hpc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
  have he := congrArg Complex.re (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂)
  have hn : 0 ≤ (∫ t in r..s, p t).re := by
    have heRe : (∫ t in r..s, p t).re = ∫ t in r..s, (p t).re :=
      (intervalIntegral.intervalIntegral_re hi₁).symm
    rw [heRe]
    exact intervalIntegral.integral_nonneg hrs (fun t _ => spectralComplexSqrt_re_nonneg _)
  simp only [Complex.add_re] at he
  change (∫ t in s..E, p t).re ≤ (∫ t in r..E, p t).re
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact residual of the complex Liouville momentum is controlled by the
real frequency derivatives, on either side of a turning point. -/

namespace DefocusingNLS

theorem spectralLiouville_weighted_residual_le
    (sign h b eta omega gamma r : ℝ) (hs : sign^2=1)
    (hF : homogeneousSpectralLocalizationFrequency h b eta omega r≠0) :
    ‖spectralLiouvilleResidual sign h b eta omega gamma r‖/
        ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖≤
      (5/16 : ℝ)*(spectralLiouvilleSlope eta r)^2/
        (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|)^5+
      |spectralLiouvilleSecond eta r|/
        (4*(Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|)^3) := by
  have hk : 0<Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r| :=
    Real.sqrt_pos.2 (abs_pos.2 hF)
  have hsp : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have hh := spectralWKB_potential_residual_weighted
    (spectralLiouvilleMomentum sign h b eta omega gamma r)
    ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ))
    ((sign : ℂ)*(spectralLiouvilleSecond eta r : ℂ))
    (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|) hk
    (spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma hs)
  simpa only [spectralLiouvilleResidual,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    hsp,one_mul,sq_abs] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleResidualContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual complex WKB residual away from the turning point. -/

open Set
namespace DefocusingNLS

theorem spectralLiouvilleResidual_continuousOn
    (sign h b eta omega gamma a c : ℝ) (hs : sign^2=1)
    (ha : 0<a) (hF : ∀ t ∈ Icc a c,
      0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ContinuousOn (spectralLiouvilleResidual sign h b eta omega gamma) (Icc a c) ∧
    ContinuousOn (fun t => ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖) (Icc a c) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let D := fun t => (sign : ℂ)*(spectralLiouvilleSlope eta t : ℂ)
  let E := fun t => (sign : ℂ)*(spectralLiouvilleSecond eta t : ℂ)
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha.trans_le ht.1
  have hp : ContinuousOn p (Icc a c) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t (ht0 t ht)
      (hF t ht)).continuousAt.continuousWithinAt
  have hpn (t : ℝ) (ht : t ∈ Icc a c) : p t≠0 := by
    have hf : homogeneousSpectralLocalizationFrequency h b eta omega t≠0 := by
      intro he
      have := hF t ht
      rw [he,mul_zero] at this
      exact lt_irrefl _ this
    have hk := spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma hs
    have hkn := Real.sqrt_pos.2 (abs_pos.2 hf)
    exact norm_pos_iff.mp (lt_of_lt_of_le hkn hk)
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) :=
    fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have he : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hD : ContinuousOn D (Icc a c) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)
  have hE : ContinuousOn E (Icc a c) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn he)
  have hres : ContinuousOn (spectralLiouvilleResidual sign h b eta omega gamma) (Icc a c) := by
    have hc : ContinuousOn (fun t => (5/16 : ℂ)*(D t)^2/(p t)^4-
        E t/(4*(p t)^2)) (Icc a c) :=
      ((continuousOn_const.mul (hD.pow 2)).div (hp.pow 4)
      (fun t ht => pow_ne_zero _ (hpn t ht))).sub
      (hE.div (continuousOn_const.mul (hp.pow 2))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
    apply hc.congr
    intro t ht
    exact spectralWKB_potential_residual (p t) (D t) (E t) (hpn t ht)
  exact ⟨hres,hres.norm.div hp.norm (fun t ht => norm_ne_zero_iff.mpr (hpn t ht))⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPhaseIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A phase integral controlled by the momentum derivative and endpoint size. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_phase_integral (a b c B sign : ℝ) (hab : a≤b)
    (hc : 0 < c) (hs : sign^2=1) (p g : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ t ∈ Icc a b, 0<p t) (hcg : ∀ t ∈ Icc a b, c≤g t)
    (haB : p a≤B) (hbB : p b≤B)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (sign*g t/(2*p t)) t) :
    (∫ t in a..b, 1/p t)≤4*B/c := by
  have hi : IntervalIntegrable (fun t => g t/p t) volume a b :=
    (hg.div hp (fun t ht => (hp0 t ht).ne')).intervalIntegrable_of_Icc hab
  have hA : ContinuousOn (fun t => (2*sign)*p t) (Icc a b) := continuousOn_const.mul hp
  have hAD (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => (2*sign)*p t) (g t/p t) t := by
    apply ((hD t ht).const_mul (2*sign)).congr_deriv
    calc
      _ = sign^2*(g t/p t) := by ring
      _ = _ := by rw [hs,one_mul]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hA hAD hi
  have hio : IntervalIntegrable (fun t => 1/p t) volume a b :=
    (continuousOn_const.div hp (fun t ht => (hp0 t ht).ne')).intervalIntegrable_of_Icc hab
  have hle : (∫ t in a..b, 1/p t)≤(1/c)*(∫ t in a..b, g t/p t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hio (hi.const_mul _)
    intro t ht
    have hpt := hp0 t ht
    have hh : 1/p t≤g t/(c*p t) := by
      apply (div_le_div_iff₀ hpt (mul_pos hc hpt)).mpr
      simpa only [one_mul,mul_comm c (p t)] using mul_le_mul_of_nonneg_right (hcg t ht) hpt.le
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hpa : 0≤p a := (hp0 a ⟨le_rfl,hab⟩).le
  have hpb : 0≤p b := (hp0 b ⟨hab,le_rfl⟩).le
  have hend : (2*sign)*p b-(2*sign)*p a≤4*B := by
    rcases sq_eq_one_iff.mp hs with hs' | hs'
    · rw [hs']; nlinarith
    · rw [hs']; nlinarith
  rw [he] at hle
  calc
    _ ≤ (1/c)*((2*sign)*p b-(2*sign)*p a) := hle
    _ ≤ (1/c)*(4*B) := mul_le_mul_of_nonneg_left hend (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvillePhaseApprox
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex action differs from the real action by a uniformly integrable
error, with its imaginary constant displayed explicitly. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_phase_pointwise (sign h b eta omega gamma r : ℝ)
    (hs : sign^2=1)
    (hF : 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega r) :
    ‖spectralLiouvilleMomentum sign h b eta omega gamma r-
      (Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega r) : ℂ)‖≤
      |gamma|/Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega r) := by
  have hsign : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have he : spectralWKBSquaredMomentum sign
      (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma=
      ((sign*homogeneousSpectralLocalizationFrequency h b eta omega r : ℝ) : ℂ)+
        Complex.I*((sign*gamma : ℝ) : ℂ) := by
    dsimp only [spectralWKBSquaredMomentum]
    push_cast
    ring
  dsimp only [spectralLiouvilleMomentum]
  rw [he]
  simpa only [abs_mul,hsign,one_mul] using spectralComplexSqrt_approx
    (sign*homogeneousSpectralLocalizationFrequency h b eta omega r) (sign*gamma) hF

theorem spectralLiouville_phase_integral_error
    (sign h b eta omega gamma R E : ℝ) (hs : sign^2=1) (hR : 0<R) (hRE : R≤E)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ‖∫ t in R..E, spectralLiouvilleMomentum sign h b eta omega gamma t-
      (Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t) : ℂ)‖≤
      |gamma| *(∫ t in R..E, 1/Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let q := fun t => Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)
  have hp : ContinuousOn p (Icc R E) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t
      (hR.trans_le ht.1) (hF t ht)).continuousAt.continuousWithinAt
  have hFc : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc R E) :=
    fun t ht => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  have hq : ContinuousOn q (Icc R E) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hFc)
  have hi : ContinuousOn (fun t => p t-(q t : ℂ)) (Icc R E) :=
    hp.sub (Complex.continuous_ofReal.comp_continuousOn hq)
  have hqn (t : ℝ) (ht : t ∈ Icc R E) : q t≠0 := (Real.sqrt_pos.2 (hF t ht)).ne'
  have hqc : ContinuousOn (fun t => |gamma| *(1/q t)) (Icc R E) :=
    continuousOn_const.mul (continuousOn_const.div hq hqn)
  calc
    _ ≤ ∫ t in R..E, ‖p t-(q t : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hRE
    _ ≤ ∫ t in R..E, |gamma| *(1/q t) := intervalIntegral.integral_mono_on hRE
      (hi.norm.intervalIntegrable_of_Icc hRE) (hqc.intervalIntegrable_of_Icc hRE)
      (fun t ht => by
        have hb := spectralLiouville_phase_pointwise sign h b eta omega gamma t hs (hF t ht)
        simpa only [div_eq_mul_inv,one_mul] using hb)
    _ = _ := intervalIntegral.integral_const_mul _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An explicit WKB frame with constant Wronskian, for the scalar transfer
on either side of the turning interval. -/

namespace DefocusingNLS

theorem spectralWKBValue_product (a S : ℂ) :
    spectralWKBValue a S*spectralWKBValue a (-S)=a^2 := by
  dsimp only [spectralWKBValue]
  calc
    _ = a^2*(Complex.exp S*Complex.exp (-S)) := by ring
    _ = a^2 := by rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

theorem spectralWKBState_wronskian (chi p v a S : ℂ) (ha : p*a^2=1) :
    spectralScalarWronskian (spectralWKBState chi p v a S)
      (spectralWKBState (-chi) p v a (-S))= -2*chi := by
  have hp := spectralWKBValue_product a S
  calc
    _ = -2*chi*p*(spectralWKBValue a S*spectralWKBValue a (-S)) := by
      dsimp only [spectralScalarWronskian,spectralWKBState,homogeneousSpectralWKBLog]
      ring
    _ = -2*chi := by rw [hp]; linear_combination -2*chi*ha

theorem spectralWKBValue_hasDerivAt
    (chi : ℂ) (p v a S : ℝ → ℂ) (r : ℝ)
    (ha : HasDerivAt a (-(v r/(2*p r))*a r) r)
    (hS : HasDerivAt S (chi*p r) r) :
    HasDerivAt (fun t => spectralWKBValue (a t) (S t))
      (homogeneousSpectralWKBLog chi (p r) (v r)*spectralWKBValue (a r) (S r)) r := by
  apply (ha.mul hS.cexp).congr_deriv
  dsimp only [homogeneousSpectralWKBLog,spectralWKBValue]
  ring

theorem spectralWKBState_hasDerivAt
    (chi : ℂ) (p v a S : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r≠0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r)
    (ha : HasDerivAt a (-(v r/(2*p r))*a r) r)
    (hS : HasDerivAt S (chi*p r) r) :
    HasDerivAt (fun t => spectralWKBState chi (p t) (v t) (a t) (S t))
      ((spectralWKBState chi (p r) (v r) (a r) (S r)).2,
        (chi^2*(p r)^2+homogeneousSpectralWKBResidual (p r) (v r) w)*
          (spectralWKBState chi (p r) (v r) (a r) (S r)).1) r := by
  have hz := spectralWKBValue_hasDerivAt chi p v a S r ha hS
  exact hz.prodMk (homogeneousSpectralWKB_acceleration chi p v
    (fun t => spectralWKBValue (a t) (S t)) w r hp0 hp hv hz)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBAmplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the WKB amplitude by an actual scalar integral. Its normalization
is propagated by differentiation; no choice of a logarithm branch is needed. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralShellPrimitive_hasDerivAt (R E : ℝ) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc R E)) (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (fun s => ∫ t in R..s, f t) (f r) r := by
  have hi : IntervalIntegrable f volume R r := ContinuousOn.intervalIntegrable_of_Icc hr.1.le
    (hf.mono (Icc_subset_Icc le_rfl hr.2.le))
  have hc : ContinuousAt f r := hf.continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hm : StronglyMeasurableAtFilter f (nhds r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) r hr
  exact intervalIntegral.integral_hasDerivAt_right hi hm hc

theorem spectralWKBAmplitude_initial (R : ℝ) (a₀ : ℂ) (p v : ℝ → ℂ) :
    spectralWKBAmplitude R a₀ p v R=a₀ := by
  simp only [spectralWKBAmplitude,intervalIntegral.integral_same,Complex.exp_zero,mul_one]

theorem spectralWKBAmplitude_continuousOn (R E : ℝ) (hRE : R≤ E)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0) :
    ContinuousOn (spectralWKBAmplitude R a₀ p v) (Icc R E) := by
  have hq : ContinuousOn (fun t => -(v t/(2*p t))) (Icc R E) :=
    (hv.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hp0 t ht))).neg
  have hi : IntervalIntegrable (fun t => -(v t/(2*p t))) volume R E :=
    ContinuousOn.intervalIntegrable_of_Icc hRE hq
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show R ∈ uIcc R E from left_mem_uIcc)
  rw [uIcc_of_le hRE] at hc
  exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn hc)

theorem spectralWKBAmplitude_hasDerivAt (R E : ℝ)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (spectralWKBAmplitude R a₀ p v)
      (-(v r/(2*p r))*spectralWKBAmplitude R a₀ p v r) r := by
  have hq : ContinuousOn (fun t => -(v t/(2*p t))) (Icc R E) :=
    (hv.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hp0 t ht))).neg
  have hd := (spectralShellPrimitive_hasDerivAt R E _ hq r hr).cexp.const_mul a₀
  apply hd.congr_deriv
  dsimp only [spectralWKBAmplitude]
  ring

theorem spectralWKBAmplitude_normalization (R E : ℝ) (hRE : R≤ E)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r) (ha₀ : p R*a₀^2=1)
    (r : ℝ) (hr : r ∈ Icc R E) :
    p r*(spectralWKBAmplitude R a₀ p v r)^2=1 := by
  have hac := spectralWKBAmplitude_continuousOn R E hRE a₀ p v hp hv hp0
  have hprod : ContinuousOn (fun t => p t*(spectralWKBAmplitude R a₀ p v t)^2) (Icc R E) := hp.mul (hac.pow 2)
  have hd (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt (fun s => p s*(spectralWKBAmplitude R a₀ p v s)^2) 0 t := by
    apply ((hpD t ht).mul ((spectralWKBAmplitude_hasDerivAt R E a₀ p v hp hv hp0 t ht).pow 2)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [hp0 t ⟨ht.1.le,ht.2.le⟩]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (hprod.mono (Icc_subset_Icc le_rfl hr.2))
    (fun t ht => hd t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (continuous_const.intervalIntegrable R r)
  rw [intervalIntegral.integral_zero,spectralWKBAmplitude_initial,ha₀] at hi
  exact sub_eq_zero.mp hi.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar WKB frame is constructed from integrals, including its
normalization. Its constant Wronskian and differential equation are derived. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKBInitialAmplitude_normalization (z : ℂ) (hz : z≠0) :
    z*(spectralWKBInitialAmplitude z)^2=1 := by
  have hs := spectralComplexSqrt_ne_zero z hz
  have he := spectralComplexSqrt_sq z
  dsimp only [spectralWKBInitialAmplitude]
  field_simp
  exact he.symm

theorem spectralWKBPhase_continuousOn (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) :
    ContinuousOn (spectralWKBPhase R chi p) (Icc R E) := by
  have hi : IntervalIntegrable p volume R E := ContinuousOn.intervalIntegrable_of_Icc hRE hp
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show R ∈ uIcc R E from left_mem_uIcc)
  rw [uIcc_of_le hRE] at hc
  exact continuousOn_const.mul hc

theorem spectralWKBPhase_hasDerivAt (R E : ℝ) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (spectralWKBPhase R chi p) (chi*p r) r :=
  (spectralShellPrimitive_hasDerivAt R E p hp r hr).const_mul chi

theorem spectralWKBFrame_continuousOn (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0) :
    ContinuousOn (spectralWKBFrame R chi p v) (Icc R E) := by
  have ha := spectralWKBAmplitude_continuousOn R E hRE
    (spectralWKBInitialAmplitude (p R)) p v hp hv hp0
  have hS := spectralWKBPhase_continuousOn R E hRE chi p hp
  have hL : ContinuousOn (fun r => homogeneousSpectralWKBLog chi (p r) (v r)) (Icc R E) :=
    (continuousOn_const.mul hp).sub (hv.div (continuousOn_const.mul hp)
      (fun r hr => mul_ne_zero (by norm_num) (hp0 r hr)))
  have hz := ha.mul (Complex.continuous_exp.comp_continuousOn hS)
  exact hz.prodMk (hL.mul hz)

theorem spectralWKBFrame_wronskian (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (r : ℝ) (hr : r ∈ Icc R E) :
    spectralScalarWronskian (spectralWKBFrame R chi p v r)
      (spectralWKBFrame R (-chi) p v r)= -2*chi := by
  have ha := spectralWKBAmplitude_normalization R E hRE
    (spectralWKBInitialAmplitude (p R)) p v hp hv hp0 hpD
    (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) r hr
  have hS : spectralWKBPhase R (-chi) p r= -spectralWKBPhase R chi p r := neg_mul _ _
  dsimp only [spectralWKBFrame]
  rw [hS]
  exact spectralWKBState_wronskian _ _ _ _ _ ha

theorem spectralWKBFrame_hasDerivAt (R E : ℝ) (chi : ℂ) (p v : ℝ → ℂ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hp0 : ∀ r ∈ Icc R E, p r≠0) (w : ℂ) (r : ℝ) (hr : r ∈ Ioo R E)
    (hpD : HasDerivAt p (v r) r) (hvD : HasDerivAt v w r) :
    HasDerivAt (spectralWKBFrame R chi p v)
      (spectralScalarField (-(chi^2*(p r)^2+homogeneousSpectralWKBResidual (p r) (v r) w))
        (spectralWKBFrame R chi p v r)) r := by
  have hd := spectralWKBState_hasDerivAt chi p v
    (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v)
    (spectralWKBPhase R chi p) w r (hp0 r ⟨hr.1.le,hr.2.le⟩)
    hpD hvD (spectralWKBAmplitude_hasDerivAt R E _ p v hp hv hp0 r hr)
    (spectralWKBPhase_hasDerivAt R E chi p hp r hr)
  apply hd.congr_deriv
  simp only [spectralScalarField,spectralWKBFrame,neg_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvillePhaseError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real action comparison for the exact Liouville momentum. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_phase_error (sign h b eta omega gamma R E : ℝ)
    (hs : sign^2=1) (hR : 0<R) (hRE : R≤E) (chi : ℂ) (hchi : ‖chi‖=1)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    |(spectralWKBPhase R chi (spectralLiouvilleMomentum sign h b eta omega gamma) E).re-
      chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))|≤
      |gamma| * (∫ t in R..E, 1/Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let q := fun t => Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)
  have hp : ContinuousOn p (Icc R E) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t
      (hR.trans_le ht.1) (hF t ht)).continuousAt.continuousWithinAt
  have hFc : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc R E) :=
    fun t ht => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  have hq : ContinuousOn q (Icc R E) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hFc)
  have hpI : IntervalIntegrable p volume R E := hp.intervalIntegrable_of_Icc hRE
  have hqI : IntervalIntegrable (fun t => (q t : ℂ)) volume R E :=
    (Complex.continuous_ofReal.comp_continuousOn hq).intervalIntegrable_of_Icc hRE
  have heq : chi*(∫ t in R..E, p t)-chi*((∫ t in R..E, q t : ℝ) : ℂ)=
      chi*(∫ t in R..E, p t-(q t : ℂ)) := by
    rw [intervalIntegral.integral_sub hpI hqI,intervalIntegral.integral_ofReal]
    ring
  have ha := Complex.abs_re_le_norm
    (chi*(∫ t in R..E, p t)-chi*((∫ t in R..E, q t : ℝ) : ℂ))
  have hre : (chi*(∫ t in R..E, p t)-chi*((∫ t in R..E, q t : ℝ) : ℂ)).re=
      (spectralWKBPhase R chi p E).re-chi.re*(∫ t in R..E, q t) := by
    simp only [spectralWKBPhase,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
  rw [hre] at ha
  calc
    _ ≤ ‖chi*(∫ t in R..E, p t)-chi*((∫ t in R..E, q t : ℝ) : ℂ)‖ := ha
    _ = ‖∫ t in R..E, p t-(q t : ℂ)‖ := by rw [heq,norm_mul,hchi,one_mul]
    _ ≤ _ := spectralLiouville_phase_integral_error sign h b eta omega gamma R E hs hR hRE hF

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPhaseOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The action is monotone after choosing the orientation of the WKB pair.
For an oscillatory branch the choice depends only on the sign of gamma. -/

open Set
namespace DefocusingNLS

theorem spectralComplexSqrt_re_pos (x y : ℝ) (hx : 0<x) :
    0<(Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))).re := by
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))
  have hp := spectralComplexSqrt_sq ((x : ℂ)+Complex.I*(y : ℂ))
  have hn := spectralComplexSqrt_re_nonneg ((x : ℂ)+Complex.I*(y : ℂ))
  change p^2=(x : ℂ)+Complex.I*(y : ℂ) at hp
  have he := congrArg Complex.re hp
  simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_self,add_zero] at he
  change 0≤p.re at hn
  change 0<p.re
  nlinarith [sq_nonneg p.im]

theorem spectralComplexSqrt_im_sign (x y : ℝ) (hx : 0<x) :
    (0≤y → 0≤(Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))).im) ∧
    (y≤0 → (Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))).im≤0) := by
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))
  have hr : 0<p.re := spectralComplexSqrt_re_pos x y hx
  have he := congrArg Complex.im (spectralComplexSqrt_sq ((x : ℂ)+Complex.I*(y : ℂ)))
  simp only [pow_two,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,one_mul,zero_add] at he
  change p.re*p.im+p.im*p.re=y at he
  constructor <;> intro hy <;> nlinarith

theorem spectralWKBPhase_monotone (R E : ℝ) (hRE : R≤E) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hpositive : ∀ r ∈ Ioo R E, 0≤(chi*p r).re) :
    MonotoneOn (fun r => (spectralWKBPhase R chi p r).re) (Icc R E) := by
  have hc := Complex.continuous_re.comp_continuousOn
    (spectralWKBPhase_continuousOn R E hRE chi p hp)
  have hd (r : ℝ) (hr : r ∈ Ioo R E) :
      HasDerivAt (fun t => (spectralWKBPhase R chi p t).re) (chi*p r).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (spectralWKBPhase_hasDerivAt R E chi p hp r hr)
  apply monotoneOn_of_deriv_nonneg (convex_Icc R E) hc
  · intro r hr
    exact (hd r (by simpa only [interior_Icc] using hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hri : r ∈ Ioo R E := by simpa only [interior_Icc] using hr
    change 0≤deriv (fun t => (spectralWKBPhase R chi p t).re) r
    rw [(hd r hri).deriv]
    exact hpositive r hri

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPerturbedTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A true solution is bounded by an explicitly constructed approximate frame.
The loss is the exponential of the integral of its scaled residual. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_perturbed_transfer
    (R E C c : ℝ) (hRE : R≤ E) (hC : 0≤ C) (hc : 0 < c)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k H : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hec : ContinuousOn e (Icc R E))
    (hkc : ContinuousOn k (Icc R E)) (hHc : ContinuousOn H (Icc R E))
    (hk : ∀ t ∈ Icc R E, 0<k t) (hH : MonotoneOn H (Icc R E))
    (hW : c≤‖W‖) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t)=W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hDb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (D t)≤ C*Real.exp (H t))
    (hUb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (U t)≤ C*Real.exp (-H t)) :
    ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r)≤
      (2*C^2/c)*spectralShellNorm (k R) (q R)*
        Real.exp (H r-H R+∫ t in R..r, (2*C^2/c)*‖e t‖/(k t)^2) := by
  let A := 2*C^2/c
  let X := fun r => spectralShellNorm (k r) (q r)
  let g := fun r => A*‖e r‖/(k r)^2
  have hA : 0≤ A := by dsimp only [A] <;> positivity
  have hX : ContinuousOn X (Icc R E) :=
    (hkc.mul hqc.fst.norm).add ((hkc.inv₀ (fun t ht => (hk t ht).ne')).mul hqc.snd.norm)
  have hg : ContinuousOn g (Icc R E) :=
    (continuousOn_const.mul hec.norm).div (hkc.pow 2) (fun t ht => pow_ne_zero _ (hk t ht).ne')
  have hg0 (t : ℝ) (ht : t ∈ Icc R E) : 0≤ g t := by dsimp only [g] <;> positivity
  have hW0 : W≠0 := norm_pos_iff.mp (hc.trans_le hW)
  have hRI : R ∈ Icc R E := ⟨le_rfl,hRE⟩
  have hbound (r : ℝ) (hr : r ∈ Icc R E) :
      X r≤ (A*X R)*Real.exp (H r-H R)+
        ∫ t in R..r, g t*Real.exp ((H r-H R)-(H t-H R))*X t := by
    have hs : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
    have hi := spectralScalarInitialTerm_bound D U W (q R)
      (k r) (k R) C c (H r) (H R) r R (hk r hr).le (hk R hRI) hC hc hW
      (hDb r hr) (hDb R hRI) (hUb r hr) (hUb R hRI)
    rw [abs_of_nonneg (sub_nonneg.mpr (hH hRI hr hr.1))] at hi
    have hker (t : ℝ) (ht : t ∈ Icc R r) :
        spectralShellNorm (k r) (spectralScalarTransferKernel D U W r t)≤
          A/k t*Real.exp (H r-H t) := by
      have hh := spectralScalarTransferKernel_bound D U W (k r) (k t) C c (H r) (H t)
        r t (hk r hr).le (hk t (hs ht)) hC hc hW
        (hDb r hr) (hDb t (hs ht)) (hUb r hr) (hUb t (hs ht))
      rw [abs_of_nonneg (sub_nonneg.mpr (hH (hs ht) hr ht.2))] at hh
      convert hh using 1
      all_goals try with_reducible_and_instances rfl
      dsimp only [A]
      ring
    have hd := spectralScalarDuhamelIntegral_residual_bound R r A hr.1 hA D U q W e k H
      (hDc.mono hs) (hUc.mono hs) (hqc.mono hs) (hec.mono hs)
      (hkc.mono hs) (hHc.mono hs) (fun t ht => hk t (hs ht)) hker
    have heq := spectralScalarDuhamel_representation R E D U q V
      (fun t => e t*(q t).1) W hDc hUc hqc (hec.mul hqc.fst) hW0 hdet hD hU hq r hr
    calc
      X r ≤ spectralShellNorm (k r)
          ((spectralScalarWronskian (q R) (U R)/W) • D r+
            (spectralScalarWronskian (D R) (q R)/W) • U r)+
          spectralShellNorm (k r) (spectralScalarDuhamelIntegral R D U W (fun t => e t*(q t).1) r) := by
        change spectralShellNorm (k r) (q r)≤ _
        rw [heq]
        exact spectralShellNorm_add_le (k r) (hk r hr).le _ _
      _ ≤ _ := by
        have hdelta (t : ℝ) : (H r-H R)-(H t-H R)=H r-H t := by ring
        simpa only [A,g,X,hdelta,mul_assoc,mul_left_comm,mul_comm] using add_le_add hi hd
  exact spectral_action_gronwall R E (A*X R) hRE X g (fun r => H r-H R)
    hX hg (hHc.sub continuousOn_const) hg0 hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrameBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized WKB frame is uniformly bounded in the scalar transfer norm. -/

namespace DefocusingNLS

theorem spectralWKB_amplitude_norm (p a : ℂ) (k : ℝ) (hk : 0<k)
    (hkp : k^2=‖p‖) (ha : p*a^2=1) : k*‖a‖=1 := by
  have hn : ‖p‖*‖a‖^2=1 := by
    have he := congrArg norm ha
    simpa only [norm_mul,norm_pow,norm_one] using he
  have he : (k*‖a‖)^2=1 := by rw [mul_pow,hkp,hn]
  nlinarith [mul_nonneg hk.le (norm_nonneg a)]

theorem spectralWKB_log_bound (chi p v : ℂ) (hp : p≠0)
    (hchi : ‖chi‖≤ 1) (hv : ‖v‖≤‖p‖^2) :
    ‖homogeneousSpectralWKBLog chi p v‖≤(3/2 : ℝ)*‖p‖ := by
  have hp0 : 0<‖p‖ := norm_pos_iff.mpr hp
  calc
    _ ≤ ‖chi*p‖+‖v/(2*p)‖ := norm_sub_le _ _
    _ = ‖chi‖*‖p‖+‖v‖/(2*‖p‖) := by rw [norm_mul,norm_div,norm_mul]; norm_num
    _ ≤ 1*‖p‖+‖p‖^2/(2*‖p‖) := by gcongr
    _ = _ := by field_simp <;> ring

theorem spectralWKBState_shell_bound (chi p v a S : ℂ) (k : ℝ)
    (hk : 0<k) (hkp : k^2=‖p‖) (ha : p*a^2=1)
    (hchi : ‖chi‖≤ 1) (hv : ‖v‖≤‖p‖^2) :
    spectralShellNorm k (spectralWKBState chi p v a S)≤(5/2 : ℝ)*Real.exp S.re := by
  have hp0 : 0<‖p‖ := by rw [← hkp]; positivity
  have hka := spectralWKB_amplitude_norm p a k hk hkp ha
  have hL := spectralWKB_log_bound chi p v (norm_pos_iff.mp hp0) hchi hv
  have hder : k⁻¹*‖homogeneousSpectralWKBLog chi p v‖*‖a‖≤ 3/2 := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hk.le)) (norm_nonneg a)).trans
    rw [← hkp]
    have he : k⁻¹*((3/2 : ℝ)*k^2)*‖a‖=(3/2 : ℝ)*(k*‖a‖) := by field_simp
    rw [he,hka,mul_one]
  dsimp only [spectralShellNorm,spectralWKBState,spectralWKBValue]
  rw [norm_mul,Complex.norm_exp,norm_mul,norm_mul,Complex.norm_exp]
  calc
    _ = (k*‖a‖+k⁻¹*‖homogeneousSpectralWKBLog chi p v‖*‖a‖)*Real.exp S.re := by ring
    _ ≤ (1+3/2)*Real.exp S.re := mul_le_mul_of_nonneg_right
      (by rw [hka]; linarith) (Real.exp_pos _).le
    _ = _ := by norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Transfer for an actual scalar equation from the explicitly constructed WKB
frame. All frame equations and its nonzero Wronskian are discharged here. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_actual_transfer
    (R E : ℝ) (hRE : R≤ E) (chi : ℂ) (hchi : ‖chi‖=1)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0<k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2=‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖≤‖p r‖^2)
    (hH : MonotoneOn (fun r => (spectralWKBPhase R chi p r).re) (Icc R E))
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (-chi^2*(p r)^2) (q r)) r) :
    ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r)≤
      (25/4 : ℝ)*spectralShellNorm (k R) (q R)*
        Real.exp ((spectralWKBPhase R chi p r).re-(spectralWKBPhase R chi p R).re+
          ∫ t in R..r, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2) := by
  have hp0 (r : ℝ) (hr : r ∈ Icc R E) : p r≠0 := by
    apply norm_pos_iff.mp
    rw [← hkp r hr]
    exact sq_pos_of_pos (hk0 r hr)
  let e := fun r => -homogeneousSpectralWKBResidual (p r) (v r) (w r)
  let V := fun r => -(chi^2*(p r)^2-e r)
  let D := spectralWKBFrame R chi p v
  let U := spectralWKBFrame R (-chi) p v
  let H := fun r => (spectralWKBPhase R chi p r).re
  have he : ContinuousOn e (Icc R E) := by
    exact ((continuousOn_const.mul ((hv.div hp hp0).pow 2)).sub
      (hw.div (continuousOn_const.mul hp)
        (fun r hr => mul_ne_zero (by norm_num) (hp0 r hr)))).neg
  have hDc := spectralWKBFrame_continuousOn R E hRE chi p v hp hv hp0
  have hUc := spectralWKBFrame_continuousOn R E hRE (-chi) p v hp hv hp0
  have hHc : ContinuousOn H (Icc R E) :=
    Complex.continuous_re.comp_continuousOn (spectralWKBPhase_continuousOn R E hRE chi p hp)
  have hD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt D (spectralScalarField (V t) (D t)) t := by
    simpa only [V,e,sub_neg_eq_add] using
      spectralWKBFrame_hasDerivAt R E chi p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
  have hU (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt U (spectralScalarField (V t) (U t)) t := by
    have hh := spectralWKBFrame_hasDerivAt R E (-chi) p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
    simpa only [V,e,sub_neg_eq_add,neg_sq] using hh
  have hODE' (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t := by
    apply (hODE t ht).congr_deriv
    apply Prod.ext
    · simp only [spectralScalarField,Prod.fst_add,add_zero]
    · dsimp only [spectralScalarField,Prod.snd_add,V]
      ring
  have hnorm : ‖(-2 : ℂ)*chi‖=2 := by rw [norm_mul,hchi,mul_one]; norm_num
  have hDb (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (D t)≤(5/2 : ℝ)*Real.exp (H t) := by
    exact spectralWKBState_shell_bound chi (p t) (v t) _ _ (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      hchi.le (hsmall t ht)
  have hUb (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp (-H t) := by
    have hh := spectralWKBState_shell_bound (-chi) (p t) (v t)
      (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v t)
      (spectralWKBPhase R (-chi) p t) (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      (by simpa only [norm_neg] using hchi.le) (hsmall t ht)
    have hsre : (spectralWKBPhase R (-chi) p t).re= -H t := by
      dsimp only [spectralWKBPhase,H]
      rw [neg_mul,Complex.neg_re]
    change spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp ((spectralWKBPhase R (-chi) p t).re) at hh
    rw [hsre] at hh
    exact hh
  have ht := spectral_perturbed_transfer R E (5/2) 2 hRE (by norm_num) (by norm_num)
    D U q V e ((-2 : ℂ)*chi) k H hDc hUc hq he hk hHc hk0 hH
    (by rw [hnorm])
    (spectralWKBFrame_wronskian R E hRE chi p v hp hv hp0 hpD) hD hU hODE' hDb hUb
  simpa only [e,norm_neg,show (2 : ℝ)*(5/2)^2/2=25/4 by norm_num] using ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Apply the constructed WKB frame to the actual Liouville equation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_transfer (sign h b eta omega gamma R E : ℝ)
    (hs : sign^2=1) (hR : 0<R) (hRE : R≤E) (chi : ℂ) (hchi : ‖chi‖=1)
    (hchi2 : chi^2*(sign : ℂ)=-1)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma t‖^3)
    (hphase : ∀ t ∈ Ioo R E, 0≤(chi*spectralLiouvilleMomentum sign h b eta omega gamma t).re)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    ∀ r ∈ Icc R E,
      spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖) (q r)≤
      (25/4 : ℝ)*spectralShellNorm
        (Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma R‖) (q R)*
      Real.exp ((spectralWKBPhase R chi (spectralLiouvilleMomentum sign h b eta omega gamma) r).re-
        (spectralWKBPhase R chi (spectralLiouvilleMomentum sign h b eta omega gamma) R).re+
        ∫ t in R..r, (25/4 : ℝ)*‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
          ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let D := fun t => (sign : ℂ)*(spectralLiouvilleSlope eta t : ℂ)
  let B := fun t => (sign : ℂ)*(spectralLiouvilleSecond eta t : ℂ)
  let v := fun t => D t/(2*p t)
  let w := fun t => B t/(2*p t)-(D t)^2/(4*(p t)^3)
  let k := fun t => Real.sqrt ‖p t‖
  have ht0 (t : ℝ) (ht : t ∈ Icc R E) : 0<t := hR.trans_le ht.1
  have hpD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt p (v t) t :=
    spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hvD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt v (w t) t :=
    spectralLiouvilleMomentumSlope_hasDerivAt sign h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hp : ContinuousOn p (Icc R E) := fun t ht => (hpD t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc R E) := fun t ht => (hvD t ht).continuousAt.continuousWithinAt
  have hpn (t : ℝ) (ht : t ∈ Icc R E) : p t≠0 := by
    have hf : homogeneousSpectralLocalizationFrequency h b eta omega t≠0 := by
      intro he
      have hh := hF t ht
      rw [he,mul_zero] at hh
      exact lt_irrefl _ hh
    have hk := spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma hs
    exact norm_pos_iff.mp ((Real.sqrt_pos.2 (abs_pos.2 hf)).trans_le hk)
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc R E) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hb : ContinuousOn (spectralLiouvilleSecond eta) (Icc R E) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hD : ContinuousOn D (Icc R E) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)
  have hB : ContinuousOn B (Icc R E) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hb)
  have hw : ContinuousOn w (Icc R E) :=
    (hB.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hpn t ht))).sub
      ((hD.pow 2).div (continuousOn_const.mul (hp.pow 3))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
  have hk : ContinuousOn k (Icc R E) := Real.continuous_sqrt.comp_continuousOn hp.norm
  have hk0 (t : ℝ) (ht : t ∈ Icc R E) : 0<k t := Real.sqrt_pos.2 (norm_pos_iff.mpr (hpn t ht))
  have hk2 (t : ℝ) : (k t)^2=‖p t‖ := Real.sq_sqrt (norm_nonneg _)
  have hsign : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have hsv (t : ℝ) (ht : t ∈ Icc R E) : ‖v t‖≤‖p t‖^2 := by
    have hpos : 0<‖p t‖ := norm_pos_iff.mpr (hpn t ht)
    dsimp only [v,D]
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,hsign,
      one_mul,Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0<2*‖p t‖)).mpr
    nlinarith [hsmall t ht]
  have hqD (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (-chi^2*(p t)^2) (q t)) t := by
    have hsq : (p t)^2=(sign : ℂ)*
        ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) :=
      spectralComplexSqrt_sq _
    have he : -chi^2*(p t)^2=
        (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ) := by
      rw [hsq]
      calc
        _ = -(chi^2*(sign : ℂ))*
            ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) := by ring
        _ = _ := by rw [hchi2]; ring
    rw [he]
    exact hODE t ht
  have hh := spectralWKB_actual_transfer R E hRE chi hchi p v w q k hp hv hw hq hk hk0
    (fun t _ => hk2 t) (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩)
    (fun t ht => hvD t ⟨ht.1.le,ht.2.le⟩) hsv
    (spectralWKBPhase_monotone R E hRE chi p hp hphase) hqD
  intro r hr
  have hresult := hh r hr
  simp only [hk2] at hresult
  exact hresult

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleEndpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative endpoint transfer for the scalar equation in terms of its
real phase and residual integrals. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_endpoint_bound (sign h b eta omega gamma R E A B : ℝ)
    (hs : sign^2=1) (hR : 0<R) (hRE : R≤E) (chi : ℂ) (hchi : ‖chi‖=1)
    (hchi2 : chi^2*(sign : ℂ)=-1)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma t‖^3)
    (hphase : ∀ t ∈ Ioo R E, 0≤(chi*spectralLiouvilleMomentum sign h b eta omega gamma t).re)
    (hA : (∫ t in R..E, 1/Real.sqrt
      (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))≤A)
    (hB : (∫ t in R..E, ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖)≤B)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma E‖) (q E)≤
      (25/4 : ℝ)*spectralShellNorm
        (Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma R‖) (q R)*
      Real.exp (chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))+
        |gamma| *A+(25/4)*B) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let N := (25/4 : ℝ)*spectralShellNorm (Real.sqrt ‖p R‖) (q R)
  have hN : 0≤N := mul_nonneg (by norm_num)
    (spectralShellNorm_nonneg _ (Real.sqrt_nonneg _) _)
  have ht := spectralLiouville_transfer sign h b eta omega gamma R E hs hR hRE chi hchi
    hchi2 hF hsmall hphase q hq hODE E ⟨hRE,le_rfl⟩
  have hbase : (spectralWKBPhase R chi p R).re=0 := by
    simp only [spectralWKBPhase,intervalIntegral.integral_same,mul_zero,Complex.zero_re]
  have hgap := spectralLiouville_phase_error sign h b eta omega gamma R E hs hR hRE chi hchi hF
  have hphaseB : (spectralWKBPhase R chi p E).re≤
      chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))+|gamma| *A := by
    have hle := le_abs_self ((spectralWKBPhase R chi p E).re-
      chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)))
    have hm := mul_le_mul_of_nonneg_left hA (abs_nonneg gamma)
    linarith
  have he : (∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual sign h b eta omega gamma t‖/‖p t‖)=
      (25/4 : ℝ)*(∫ t in R..E, ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/‖p t‖) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  have hres : (∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual sign h b eta omega gamma t‖/‖p t‖)≤
      (25/4 : ℝ)*B := by
    rw [he]
    exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have hexp : (spectralWKBPhase R chi p E).re-(spectralWKBPhase R chi p R).re+
      (∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual sign h b eta omega gamma t‖/‖p t‖)≤
      chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))+|gamma| *A+(25/4)*B := by
    rw [hbase,sub_zero]
    exact add_le_add hphaseB hres
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hN)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleNormPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positivity of the actual Liouville Cauchy-state weight away from a turn. -/

namespace DefocusingNLS

theorem spectralLiouville_norm_weight_pos (sign h b eta omega gamma r : ℝ)
    (hs : sign^2=1) (hF : homogeneousSpectralLocalizationFrequency h b eta omega r≠0) :
    0<Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖ := by
  apply Real.sqrt_pos.2
  exact (Real.sqrt_pos.2 (abs_pos.2 hF)).trans_le
    (spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleForbiddenTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Both directions of the actual forbidden scalar evolution have the same
complex-action bound. The reverse estimate follows from conserved Wronskians. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_forbidden_endpoint (h b eta omega gamma R E : ℝ)
    (hR : 0 < R) (hRE : R ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t| ≤
      2*‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖^3)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
    let k := fun t => Real.sqrt ‖p t‖
    let J := ∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/‖p t‖
    let C := (25/4 : ℝ)*Real.exp ((∫ t in R..E, p t).re+J)
    spectralShellNorm (k E) (q E) ≤ C*spectralShellNorm (k R) (q R) ∧
      spectralShellNorm (k R) (q R) ≤ (2*C)*spectralShellNorm (k E) (q E) := by
  dsimp only
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
  let k := fun t => Real.sqrt ‖p t‖
  let V := fun t => (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)
  let J := ∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/‖p t‖
  let C := (25/4 : ℝ)*Real.exp ((∫ t in R..E, p t).re+J)
  have hk (t : ℝ) (ht : t ∈ Icc R E) : 0 < k t :=
    spectralLiouville_norm_weight_pos (-1) h b eta omega gamma t (by norm_num)
      (by intro he; have hf := hF t ht; rw [he,mul_zero] at hf; linarith)
  have hV : ContinuousOn V (Icc R E) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun t ht =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
        (hR.trans_le ht.1)).continuousAt.continuousWithinAt)).add continuousOn_const
  have hfwd (u : ℝ → ℂ × ℂ) (hu : ContinuousOn u (Icc R E))
      (huD : ∀ t ∈ Ioo R E, HasDerivAt u (spectralScalarField (V t) (u t)) t) :
      spectralShellNorm (k E) (u E) ≤ C*spectralShellNorm (k R) (u R) := by
    have ht := spectralLiouville_transfer (-1) h b eta omega gamma R E
      (by norm_num) hR hRE 1 (by norm_num) (by norm_num) hF hsmall
      (fun t _ => by
        simpa only [one_mul,spectralLiouvilleMomentum] using spectralComplexSqrt_re_nonneg
          (spectralWKBSquaredMomentum (-1) (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma))
      u hu huD E ⟨hRE,le_rfl⟩
    simp only [spectralWKBPhase,one_mul,intervalIntegral.integral_same,
      Complex.zero_re,sub_zero] at ht
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    dsimp only [C,J,p,k]
    ring
  exact ⟨hfwd q hq hODE,spectralScalar_reverse_transfer R E (k R) (k E) C hRE
    (hk R ⟨le_rfl,hRE⟩) (hk E ⟨hRE,le_rfl⟩) V hV hfwd q hq hODE⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleForbiddenBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A single residual integral controls transfer from either endpoint at
every point of the forbidden interval, with the action kept in that channel. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_forbidden_bounds (h b eta omega gamma R E : ℝ)
    (hR : 0 < R) (hRE : R ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t| ≤
      2*‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖^3)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
    let k := fun t => Real.sqrt ‖p t‖
    let J := ∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/‖p t‖
    let H := fun r => (∫ t in r..E, p t).re
    ∀ r ∈ Icc R E,
      spectralShellNorm (k r) (q r) ≤ (25/4 : ℝ)*Real.exp J*Real.exp (H R-H r)*
        spectralShellNorm (k R) (q R) ∧
      spectralShellNorm (k r) (q r) ≤ (25/2 : ℝ)*Real.exp J*Real.exp (H r)*
        spectralShellNorm (k E) (q E) := by
  dsimp only
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
  let k := fun t => Real.sqrt ‖p t‖
  let f := fun t => (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/‖p t‖
  let J := ∫ t in R..E, f t
  let H := fun r => (∫ t in r..E, p t).re
  have hNR : 0 ≤ spectralShellNorm (k R) (q R) :=
    spectralShellNorm_nonneg _ (Real.sqrt_nonneg _) _
  have hNE : 0 ≤ spectralShellNorm (k E) (q E) :=
    spectralShellNorm_nonneg _ (Real.sqrt_nonneg _) _
  have hfc : ContinuousOn f (Icc R E) := by
    have hc := (spectralLiouvilleResidual_continuousOn (-1) h b eta omega gamma R E
      (by norm_num) hR hF).2.const_mul (25/4 : ℝ)
    convert hc using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    dsimp only [f,p]
    ring
  have hfi : IntervalIntegrable f volume R E := hfc.intervalIntegrable_of_Icc hRE
  have hf0 : ∀ t, 0 ≤ f t := by intro t; dsimp only [f] <;> positivity
  have hpc : ContinuousOn p (Icc R E) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt (-1) h b eta omega gamma t
      (hR.trans_le ht.1) (hF t ht)).continuousAt.continuousWithinAt
  intro r hr
  have hL : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
  have hT : Icc r E ⊆ Icc R E := Icc_subset_Icc hr.1 le_rfl
  have hJL : (∫ t in R..r, f t) ≤ J :=
    intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 (Filter.Eventually.of_forall hf0) hfi
  have hJT : (∫ t in r..E, f t) ≤ J :=
    intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl (Filter.Eventually.of_forall hf0) hfi
  have ha : (∫ t in R..r, p t).re = H R-H r := by
    have hiL : IntervalIntegrable p volume R r := (hpc.mono hL).intervalIntegrable_of_Icc hr.1
    have hiT : IntervalIntegrable p volume r E := (hpc.mono hT).intervalIntegrable_of_Icc hr.2
    have he := congrArg Complex.re (intervalIntegral.integral_add_adjacent_intervals
      hiL hiT)
    simp only [Complex.add_re] at he
    dsimp only [H]
    linear_combination he
  have hleft := (spectralLiouville_forbidden_endpoint h b eta omega gamma R r hR hr.1
    (fun t ht => hF t (hL ht)) (fun t ht => hsmall t (hL ht)) q (hq.mono hL)
    (fun t ht => hODE t ⟨ht.1,ht.2.trans_le hr.2⟩)).1
  have hright := (spectralLiouville_forbidden_endpoint h b eta omega gamma r E
    (hR.trans_le hr.1) hr.2 (fun t ht => hF t (hT ht)) (fun t ht => hsmall t (hT ht))
    q (hq.mono hT) (fun t ht => hODE t ⟨hr.1.trans_lt ht.1,ht.2⟩)).2
  dsimp only at hleft hright
  change spectralShellNorm (k r) (q r) ≤ (25/4 : ℝ)*Real.exp ((∫ t in R..r, p t).re+
    ∫ t in R..r, f t)*spectralShellNorm (k R) (q R) at hleft
  change spectralShellNorm (k r) (q r) ≤ (2*((25/4 : ℝ)*Real.exp (H r+
    ∫ t in r..E, f t)))*spectralShellNorm (k E) (q E) at hright
  rw [ha] at hleft
  constructor
  · calc
      _ ≤ (25/4 : ℝ)*Real.exp (H R-H r+J)*spectralShellNorm (k R) (q R) :=
        hleft.trans (by gcongr)
      _ = _ := by rw [Real.exp_add]; ring
  · calc
      _ ≤ (2*((25/4 : ℝ)*Real.exp (H r+J)))*spectralShellNorm (k E) (q E) :=
        hright.trans (by gcongr)
      _ = _ := by rw [Real.exp_add]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBResidualIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrated WKB error from exact momentum primitives. The constants only
use derivative bounds and the momentum at the near endpoint. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_residual_integral (a b A B : ℝ) (hab : a≤b)
    (hA : 0≤A) (hB : 0≤B) (p g e : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : ContinuousOn e (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hg0 : ∀ t ∈ Icc a b, 0≤g t) (hgB : ∀ t ∈ Icc a b, g t≤B)
    (heA : ∀ t ∈ Icc a b, |e t|≤A*g t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3))≤
      5*B/(24*(p a)^3)+A/(2*p a) := by
  have hpn (t : ℝ) (ht : t ∈ Icc a b) : p t≠0 := (hp0 t ht).ne'
  have hi3 : IntervalIntegrable (fun t => g t/(p t)^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 3) (fun t ht => pow_ne_zero _ (hpn t ht)))
  have hi5 : IntervalIntegrable (fun t => g t/(p t)^5) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 5) (fun t ht => pow_ne_zero _ (hpn t ht)))
  have hif : IntervalIntegrable
      (fun t => (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (((continuousOn_const.mul (hg.pow 2)).div (hp.pow 5)
        (fun t ht => pow_ne_zero _ (hpn t ht))).add
        (he.abs.div (continuousOn_const.mul (hp.pow 3))
          (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht)))))
  have hbound : (∫ t in a..b, (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3))≤
      (5*B/16)*(∫ t in a..b, g t/(p t)^5)+(A/4)*(∫ t in a..b, g t/(p t)^3) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi5.const_mul _) (hi3.const_mul _)]
    apply intervalIntegral.integral_mono_on hab hif
      ((hi5.const_mul _).add (hi3.const_mul _))
    intro t ht
    have hp5 : 0≤(p t)^5 := (pow_pos (hp0 t ht) _).le
    have hp3 : 0≤(p t)^3 := (pow_pos (hp0 t ht) _).le
    have hb : (g t)^2≤B*g t := by nlinarith [hg0 t ht,hgB t ht]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ)≤5/16)) hp5
    have h2 := div_le_div_of_nonneg_right (heA t ht)
      (mul_nonneg (by norm_num : (0 : ℝ)≤4) hp3)
    convert add_le_add h1 h2 using 1
    all_goals try with_reducible_and_instances rfl
    ring
  rw [spectralWKB_integral_fifth a b hab p g hp hg hp0 hD,
    spectralWKB_integral_cube a b hab p g hp hg hp0 hD] at hbound
  have hpa : 0<p a := hp0 a ⟨le_rfl,hab⟩
  have hpb : 0<p b := hp0 b ⟨hab,le_rfl⟩
  have h3 : 0≤2/(3*(p b)^3) := by positivity
  have h1 : 0≤2/p b := by positivity
  have hdrop3 := mul_nonneg (show 0≤5*B/16 by positivity) h3
  have hdrop1 := mul_nonneg (show 0≤A/4 by positivity) h1
  calc
    _ ≤ (5*B/16)*(2/(3*(p a)^3)-2/(3*(p b)^3))+(A/4)*(2/p a-2/p b) := hbound
    _ ≤ (5*B/16)*(2/(3*(p a)^3))+(A/4)*(2/p a) := by nlinarith
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleIntegralComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integral comparison for the actual complex residual on a fixed-sign interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_residual_integral_le
    (sign h b eta omega gamma a c : ℝ) (hs : sign^2=1) (ha : 0<a) (hac : a ≤ c)
    (hF : ∀ t ∈ Icc a c, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    (∫ t in a..c, ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖)≤
    ∫ t in a..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega t|)^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega t|)^3) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha.trans_le ht.1
  have hFn (t : ℝ) (ht : t ∈ Icc a c) : F t≠0 := by
    intro he
    have hh := hF t ht
    change 0 < sign*F t at hh
    rw [he,mul_zero] at hh
    exact lt_irrefl _ hh
  have hFc : ContinuousOn F (Icc a c) := fun t ht =>
    (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (ht0 t ht)).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun t => Real.sqrt |F t|) (Icc a c) :=
    Real.continuous_sqrt.comp_continuousOn hFc.abs
  have hpn (t : ℝ) (ht : t ∈ Icc a c) : Real.sqrt |F t|≠0 :=
    (Real.sqrt_pos.2 (abs_pos.2 (hFn t ht))).ne'
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have he : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hreal : ContinuousOn (fun t => (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt |F t|)^5+|spectralLiouvilleSecond eta t|/(4*(Real.sqrt |F t|)^3))
      (Icc a c) := ((continuousOn_const.mul (hg.pow 2)).div (hp.pow 5)
      (fun t ht => pow_ne_zero _ (hpn t ht))).add
      (he.abs.div (continuousOn_const.mul (hp.pow 3))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
  have hcomplex := (spectralLiouvilleResidual_continuousOn sign h b eta omega gamma a c hs ha hF).2
  exact intervalIntegral.integral_mono_on hac
    (hcomplex.intervalIntegrable_of_Icc hac) (hreal.intervalIntegrable_of_Icc hac)
    (fun t ht => spectralLiouville_weighted_residual_le sign h b eta omega gamma t hs (hFn t ht))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOrientation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Choose the WKB orientation from the sign of the real coefficient and the
imaginary constant. Its real action is monotone throughout that interval. -/

open Set
namespace DefocusingNLS

theorem spectralLiouville_orientation (sign h b eta omega gamma R E : ℝ)
    (hs : sign^2=1)
    (hF : ∀ t ∈ Ioo R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ∃ chi : ℂ, ‖chi‖=1 ∧ chi^2*(sign : ℂ)=-1 ∧
      ∀ t ∈ Ioo R E, 0≤(chi*spectralLiouvilleMomentum sign h b eta omega gamma t).re := by
  have hs' : sign=1 ∨ sign=-1 := sq_eq_one_iff.mp hs
  rcases hs' with rfl | rfl
  · by_cases hgamma : gamma≤0
    · refine ⟨Complex.I,Complex.norm_I,by norm_num,?_⟩
      intro t ht
      have hf : 0<homogeneousSpectralLocalizationFrequency h b eta omega t := by
        simpa only [one_mul] using hF t ht
      have hh := (spectralComplexSqrt_im_sign _ gamma hf).2 hgamma
      simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
        one_mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] using neg_nonneg.2 hh
    · refine ⟨-Complex.I,by simp only [norm_neg,Complex.norm_I],by norm_num,?_⟩
      intro t ht
      have hf : 0<homogeneousSpectralLocalizationFrequency h b eta omega t := by
        simpa only [one_mul] using hF t ht
      have hh := (spectralComplexSqrt_im_sign _ gamma hf).1 (le_of_not_ge hgamma)
      simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
        one_mul,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
        neg_zero,zero_mul,neg_mul,one_mul,zero_sub,neg_neg] using hh
  · refine ⟨1,by norm_num,by norm_num,?_⟩
    intro t _
    simpa only [one_mul,spectralLiouvilleMomentum] using
      spectralComplexSqrt_re_nonneg (spectralWKBSquaredMomentum (-1)
        (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOscillatoryTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Oscillatory transfer is controlled by the real phase-error integral and
the WKB residual. Both directions use the same finite constant. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_oscillatory_endpoint (h b eta omega gamma R E A B : ℝ)
    (hR : 0 < R) (hRE : R ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t| ≤
      2*‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖^3)
    (hA : (∫ t in R..E, 1/Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t)) ≤ A)
    (hB : (∫ t in R..E, ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖) ≤ B)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    let k := fun t => Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖
    let C := (25/4 : ℝ)*Real.exp (|gamma| *A+(25/4)*B)
    spectralShellNorm (k E) (q E) ≤ C*spectralShellNorm (k R) (q R) ∧
      spectralShellNorm (k R) (q R) ≤ (2*C)*spectralShellNorm (k E) (q E) := by
  dsimp only
  let k := fun t => Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖
  let V := fun t => (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)
  let C := (25/4 : ℝ)*Real.exp (|gamma| *A+(25/4)*B)
  have hF' (t : ℝ) (ht : t ∈ Icc R E) :
      0 < 1*homogeneousSpectralLocalizationFrequency h b eta omega t := by simpa only [one_mul] using hF t ht
  obtain ⟨chi,hchi,hchi2,hphase⟩ := spectralLiouville_orientation 1 h b eta omega gamma R E
    (by norm_num) (fun t ht => hF' t ⟨ht.1.le,ht.2.le⟩)
  have hchiRe : chi.re = 0 := by
    have hc2 : chi^2 = Complex.I^2 := by simpa only [Complex.ofReal_one,mul_one,Complex.I_sq] using hchi2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc2 with hc | hc
    · simp only [hc,Complex.I_re]
    · simp only [hc,Complex.neg_re,Complex.I_re,neg_zero]
  have hkp (t : ℝ) (ht : t ∈ Icc R E) : 0 < k t :=
    spectralLiouville_norm_weight_pos 1 h b eta omega gamma t (by norm_num) (hF t ht).ne'
  have hV : ContinuousOn V (Icc R E) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun t ht =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
        (hR.trans_le ht.1)).continuousAt.continuousWithinAt)).add continuousOn_const
  have hfwd (u : ℝ → ℂ × ℂ) (hu : ContinuousOn u (Icc R E))
      (huD : ∀ t ∈ Ioo R E, HasDerivAt u (spectralScalarField (V t) (u t)) t) :
      spectralShellNorm (k E) (u E) ≤ C*spectralShellNorm (k R) (u R) := by
    have ht := spectralLiouville_endpoint_bound 1 h b eta omega gamma R E A B
      (by norm_num) hR hRE chi hchi hchi2 hF' hsmall hphase
      (by simpa only [one_mul] using hA) hB u hu huD
    simp only [hchiRe,zero_mul,zero_add] at ht
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    dsimp only [C]
    ring
  exact ⟨hfwd q hq hODE,spectralScalar_reverse_transfer R E (k R) (k E) C hRE
    (hkp R ⟨le_rfl,hRE⟩) (hkp E ⟨hRE,le_rfl⟩) V hV hfwd q hq hODE⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOscillatoryBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every subinterval of the oscillatory region has the same transfer bound.
The phase and residual integrals are nonnegative and therefore restrict. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_oscillatory_subinterval (h b eta omega gamma R E A B : ℝ)
    (hR : 0 < R) (hRE : R ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t| ≤
      2*‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖^3)
    (hA : (∫ t in R..E, 1/Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t)) ≤ A)
    (hB : (∫ t in R..E, ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖) ≤ B)
    (r t : ℝ) (hr : r ∈ Icc R E) (ht : t ∈ Icc R E) (hrt : r ≤ t)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ s ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega s : ℂ)+
        Complex.I*(gamma : ℂ)) (q s)) s) :
    let k := fun s => Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma s‖
    let C := (25/4 : ℝ)*Real.exp (|gamma| *A+(25/4)*B)
    spectralShellNorm (k t) (q t) ≤ C*spectralShellNorm (k r) (q r) ∧
      spectralShellNorm (k r) (q r) ≤ (2*C)*spectralShellNorm (k t) (q t) := by
  have hsub : Icc r t ⊆ Icc R E := Icc_subset_Icc hr.1 ht.2
  have hFC : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc R E) :=
    fun s hs => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega s
      (hR.trans_le hs.1)).continuousAt.continuousWithinAt
  have hcA : ContinuousOn (fun s => 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega s)) (Icc R E) :=
    continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hFC)
      (fun s hs => (Real.sqrt_pos.mpr (hF s hs)).ne')
  have hcB := (spectralLiouvilleResidual_continuousOn 1 h b eta omega gamma R E
    (by norm_num) hR (by simpa only [one_mul] using hF)).2
  have hAsub : (∫ s in r..t, 1/Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega s)) ≤ A :=
    (intervalIntegral.integral_mono_interval hr.1 hrt ht.2
      (Filter.Eventually.of_forall (fun s => by positivity))
      (hcA.intervalIntegrable_of_Icc hRE)).trans hA
  have hBsub : (∫ s in r..t, ‖spectralLiouvilleResidual 1 h b eta omega gamma s‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma s‖) ≤ B :=
    (intervalIntegral.integral_mono_interval hr.1 hrt ht.2
      (Filter.Eventually.of_forall (fun s => by positivity))
      (hcB.intervalIntegrable_of_Icc hRE)).trans hB
  exact spectralLiouville_oscillatory_endpoint h b eta omega gamma r t A B
    (hR.trans_le hr.1) hrt (fun s hs => hF s (hsub hs))
    (fun s hs => hsmall s (hsub hs)) hAsub hBsub q (hq.mono hsub)
    (fun s hs => hODE s ⟨hr.1.trans_lt hs.1,hs.2.trans_le ht.2⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleResidualOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Shrinking a forbidden interval decreases its nonnegative scaled residual integral. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouvilleResidual_integral_mono (h b eta omega gamma R L E : ℝ)
    (hR : 0 < R) (hRL : R ≤ L) (hLE : L ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    (∫ t in L..E, (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖) ≤
    ∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖ := by
  have hc := (spectralLiouvilleResidual_continuousOn (-1) h b eta omega gamma R E
    (by norm_num) hR hF).2.const_mul (25/4 : ℝ)
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (hRL.trans hLE)
  simp only [← mul_div_assoc] at hi
  exact intervalIntegral.integral_mono_interval hRL hLE le_rfl
    (Filter.Eventually.of_forall (fun _ => by positivity)) hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingExtensionBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A lower bound on the outgoing value converts the weighted transfer
estimate into a uniform bound for prescribed inner boundary data. -/

namespace DefocusingNLS

theorem spectralOutgoing_extension_bound (k kR B c N Hr HR : ℝ)
    (u uR : ℂ × ℂ) (z : ℂ) (hB : 0 ≤ B) (hc : 0 < c) (hN : 0 < N)
    (horder : Hr ≤ HR)
    (hu : spectralShellNorm k u ≤ B*N*Real.exp Hr)
    (hvalue : c*N*Real.exp HR ≤ kR*‖uR.1‖) :
    spectralShellNorm k ((z/uR.1) • u) ≤ (B/c)*kR*‖z‖ := by
  have hpos : 0 < kR*‖uR.1‖ := (by positivity : 0 < c*N*Real.exp HR).trans_le hvalue
  have hnorm : 0 < ‖uR.1‖ := by
    by_contra hn
    have he : ‖uR.1‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    rw [he,mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hbound : spectralShellNorm k u ≤ (B/c)*kR*‖uR.1‖ := by
    calc
      _ ≤ B*N*Real.exp Hr := hu
      _ ≤ B*N*Real.exp HR := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr horder) (by positivity)
      _ = (B/c)*(c*N*Real.exp HR) := by field_simp [hc.ne',hnorm.ne']
      _ ≤ (B/c)*(kR*‖uR.1‖) := mul_le_mul_of_nonneg_left hvalue (by positivity)
      _ = _ := by ring
  rw [spectralShellNorm_smul, norm_div]
  calc
    _ ≤ (‖z‖/‖uR.1‖)*((B/c)*kR*‖uR.1‖) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by field_simp [hc.ne',hnorm.ne']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarCoefficientStability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite-interval continuous dependence for the actual scalar coefficients,
used for the rescaled Airy limit. -/

open Set
namespace DefocusingNLS

theorem spectralScalarField_coefficient_bound (V W : ℂ) (u v : ℂ × ℂ) :
    ‖spectralScalarField V u-spectralScalarField W v‖≤
      (1+‖V‖)*‖u-v‖+‖W-V‖*‖v‖ := by
  have he : spectralScalarField V u-spectralScalarField W v=
      (spectralScalarField V u-spectralScalarField V v)+(0,(W-V)*v.1) := by
    apply Prod.ext <;> dsimp only [spectralScalarField,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring
  have hn : ‖((0 : ℂ),(W-V)*v.1)‖≤‖W-V‖*‖v‖ := by
    rw [Prod.norm_def,Prod.fst,Prod.snd,norm_zero,max_eq_right (norm_nonneg _),norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (spectralScalarField_lipschitz V u v) hn)

theorem spectralScalar_coefficient_stability
    (T B delta M : ℝ) (hB : 0≤B) (hd : 0≤delta) (hM : 0≤M)
    (V W : ℝ → ℂ) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (hqD : ∀ t ∈ Icc 0 T, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Icc 0 T, HasDerivAt p (spectralScalarField (W t) (p t)) t)
    (hV : ∀ t ∈ Icc 0 T, ‖V t‖≤B)
    (hVW : ∀ t ∈ Icc 0 T, ‖W t-V t‖≤delta)
    (hpb : ∀ t ∈ Icc 0 T, ‖p t‖≤M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖q t-p t‖≤(‖q 0-p 0‖+delta*M/(1+B))*Real.exp ((1+B)*T) := by
  apply radial_finite_difference_bound T (1+B) (delta*M) (by positivity) (mul_nonneg hd hM)
    q p (fun t => spectralScalarField (V t) (q t)) (fun t => spectralScalarField (W t) (p t))
    hq hp hqD hpD _ t ht
  intro s hs
  apply (spectralScalarField_coefficient_bound (V s) (W s) (q s) (p s)).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hV s hs)) (norm_nonneg _))
    (mul_le_mul (hVW s hs) (hpb s hs) (norm_nonneg _) hd)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarIntervalStability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous dependence on any compact interval, in the coordinates used by
the turning-point rescaling. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_interval_stability
    (a b B delta M : ℝ) (hB : 0 ≤ B) (hd : 0 ≤ delta) (hM : 0 ≤ M)
    (V W : ℝ → ℂ) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqD : ∀ t ∈ Icc a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Icc a b, HasDerivAt p (spectralScalarField (W t) (p t)) t)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (hVW : ∀ t ∈ Icc a b, ‖W t - V t‖ ≤ delta)
    (hpb : ∀ t ∈ Icc a b, ‖p t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖q t - p t‖ ≤ (‖q a - p a‖ + delta * M / (1 + B)) *
      Real.exp ((1 + B) * (b - a)) := by
  have hmem (s : ℝ) (hs : s ∈ Icc 0 (b - a)) : a + s ∈ Icc a b := by
    constructor <;> linarith [hs.1,hs.2]
  have hc : ContinuousOn (fun s => a + s) (Icc 0 (b - a)) :=
    (continuous_const.add continuous_id).continuousOn
  have hqd (s : ℝ) (hs : s ∈ Icc 0 (b - a)) :
      HasDerivAt (fun z => q (a + z))
        (spectralScalarField (V (a + s)) (q (a + s))) s := by
    simpa only [Function.comp_def,one_smul,id_eq] using
      (hqD (a + s) (hmem s hs)).scomp s ((hasDerivAt_id s).const_add a)
  have hpd (s : ℝ) (hs : s ∈ Icc 0 (b - a)) :
      HasDerivAt (fun z => p (a + z))
        (spectralScalarField (W (a + s)) (p (a + s))) s := by
    simpa only [Function.comp_def,one_smul,id_eq] using
      (hpD (a + s) (hmem s hs)).scomp s ((hasDerivAt_id s).const_add a)
  have h := spectralScalar_coefficient_stability (b - a) B delta M hB hd hM
    (fun s => V (a + s)) (fun s => W (a + s))
    (fun s => q (a + s)) (fun s => p (a + s))
    (hq.comp hc hmem) (hp.comp hc hmem) hqd hpd
    (fun s hs => hV (a + s) (hmem s hs))
    (fun s hs => hVW (a + s) (hmem s hs))
    (fun s hs => hpb (a + s) (hmem s hs))
    (t - a) ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
  simpa only [add_zero,add_sub_cancel] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarReflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reflection of scalar Cauchy states and construction from terminal data. -/

open Set
namespace DefocusingNLS

theorem spectralScalarReflect_hasDerivAt (a b r : ℝ) (q : ℝ → ℂ × ℂ) (V : ℂ)
    (hq : HasDerivAt q (spectralScalarField V (q (a+b-r))) (a+b-r)) :
    HasDerivAt (spectralScalarReflect a b q)
      (spectralScalarField V (spectralScalarReflect a b q r)) r := by
  have hd := hq.scomp r ((hasDerivAt_id r).const_sub (a+b))
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hd
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hd
  have hh := h1.prodMk h2.neg
  apply hh.congr_deriv
  apply Prod.ext
  · change (((-1 : ℝ) • spectralScalarField V (q (a+b-r))).1)=-(q (a+b-r)).2
    simp [spectralScalarField]
  · change -(((-1 : ℝ) • spectralScalarField V (q (a+b-r))).2)=-V*(q (a+b-r)).1
    simp [spectralScalarField]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact identities and a uniform quadratic error for the Liouville frequency
at its unique turning point. These identify the rescaled limiting equation. -/

namespace DefocusingNLS

theorem spectralTurningFrequency_identity (h b eta omega r₀ r : ℝ)
    (hr₀ : r₀≠0) (hr : r≠0)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    homogeneousSpectralLocalizationFrequency h b eta omega r=
      (r₀^2/16)*((r/r₀)^2-1)+((eta+99/4)/r₀^2)*(1-(r₀/r)^2) := by
  have hz : b-h*omega=(eta+99/4)/r₀^2-r₀^2/16 := by
    dsimp only [homogeneousSpectralLocalizationFrequency] at hzero
    linarith
  dsimp only [homogeneousSpectralLocalizationFrequency]
  calc
    _ = r^2/16+(b-h*omega)-(eta+99/4)/r^2 := by ring
    _ = _ := by rw [hz]; field_simp <;> ring

theorem spectralTurningFrequency_remainder (h b eta omega r₀ delta : ℝ)
    (hr₀ : r₀≠0) (hr : r₀+delta≠0)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    homogeneousSpectralLocalizationFrequency h b eta omega (r₀+delta)-
      (r₀/8+2*(eta+99/4)/r₀^3)*delta=
      delta^2*(1/16-(eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2)) := by
  rw [spectralTurningFrequency_identity h b eta omega r₀ (r₀+delta) hr₀ hr hzero]
  field_simp
  ring

theorem spectralTurningFrequency_remainder_bound (h b eta omega r₀ delta : ℝ)
    (hr₀ : 0 < r₀) (heta : 0≤eta) (hdelta : |delta| ≤ r₀/2)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    |homogeneousSpectralLocalizationFrequency h b eta omega (r₀+delta)-
      (r₀/8+2*(eta+99/4)/r₀^3)*delta|≤
      delta^2*(1/16+16*(eta+99/4)/r₀^4) := by
  have hd := abs_le.mp hdelta
  have hr : 0 < r₀+delta := by linarith
  have hL : 0≤eta+99/4 := by linarith
  have hr2 : 0 < r₀^2 := sq_pos_of_pos hr₀
  have hx2 : 0<(r₀+delta)^2 := sq_pos_of_pos hr
  have hden : 0 < r₀^3*(r₀+delta)^2 := by positivity
  have hnum : 0≤3*r₀+2*delta := by linarith
  have hsq : r₀^2/4≤(r₀+delta)^2 := by nlinarith
  have hf : (3*r₀+2*delta)/(r₀^3*(r₀+delta)^2)≤16/r₀^4 := by
    apply (div_le_div_iff₀ hden (by positivity : 0 < r₀^4)).mpr
    have hh := mul_le_mul_of_nonneg_left hsq (show 0≤16*r₀^3 from by positivity)
    have htop := mul_le_mul_of_nonneg_right (show 3*r₀+2*delta≤4*r₀ from by linarith) (show 0 ≤ r₀^4 from by positivity)
    nlinarith
  rw [spectralTurningFrequency_remainder h b eta omega r₀ delta hr₀.ne' hr.ne' hzero,abs_mul,
    abs_of_nonneg (sq_nonneg delta)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg delta)
  have hn : 0≤(eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2) := by positivity
  have hb := mul_le_mul_of_nonneg_left hf hL
  simp only [← mul_div_assoc] at hb
  have ha : |(1/16 : ℝ)-(eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2)|≤
      |(1/16 : ℝ)|+|(eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2)| := by
    simpa only [Real.norm_eq_abs] using
      norm_sub_le (1/16 : ℝ) ((eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2))
  exact ha.trans (by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ)≤1/16),abs_of_nonneg hn]
    simpa only [mul_comm (eta+99/4) 16] using add_le_add (le_refl (1/16 : ℝ)) hb)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRescale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative convergence of the rescaled potential to the Airy coefficient.
The estimate applies on each fixed rescaled compact interval. -/

namespace DefocusingNLS

theorem spectralTurning_rescaled_error (h b eta omega r₀ d xi : ℝ)
    (hr₀ : 0 < r₀) (heta : 0≤eta) (hdelta : |d*xi| ≤ r₀/2)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) :
    |d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi|≤
      d^4*xi^2*(1/16+16*(eta+99/4)/r₀^4) := by
  have hb := spectralTurningFrequency_remainder_bound h b eta omega r₀ (d*xi)
    hr₀ heta hdelta hzero
  have he : d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi=
      d^2*(homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-
        (r₀/8+2*(eta+99/4)/r₀^3)*(d*xi)) := by
    linear_combination xi*hscale
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg d)]
  calc
    _ ≤ d^2*((d*xi)^2*(1/16+16*(eta+99/4)/r₀^4)) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg d)
    _ = _ := by ring

theorem spectralTurning_rescaled_coefficient (eta r₀ d : ℝ)
    (hr₀ : 0 < r₀) (hd : 0≤d) (heta : 0≤eta)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) :
    d^4*(1/16+16*(eta+99/4)/r₀^4)≤(17/2)*d/r₀ := by
  have hr3 : 0 < r₀^3 := pow_pos hr₀ 3
  have he : (r₀^4/8+2*(eta+99/4))*d^3=r₀^3 := by
    have hh := congrArg (fun x : ℝ => x*r₀^3) hscale
    field_simp at hh
    nlinarith [hh]
  have h₁ : r₀^4*d^3≤8*r₀^3 := by
    nlinarith [mul_nonneg (show 0≤eta+99/4 by linarith) (show 0≤d^3 by positivity)]
  have h₂ : (eta+99/4)*d^3 ≤ r₀^3/2 := by
    nlinarith [mul_nonneg (show 0 ≤ r₀^4 by positivity) (show 0≤d^3 by positivity)]
  have h₁' : r₀^4*d^4≤8*r₀^3*d := by nlinarith [mul_le_mul_of_nonneg_right h₁ hd]
  have h₂' : (eta+99/4)*d^4 ≤ r₀^3*d/2 := by nlinarith [mul_le_mul_of_nonneg_right h₂ hd]
  apply (mul_le_mul_iff_left₀ (show 0 < r₀^4 by positivity)).mp
  field_simp
  nlinarith [h₁',h₂']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex Liouville coefficient converges to the Airy coefficient
on each fixed rescaled interval, with an explicit uniform error. -/

namespace DefocusingNLS

theorem spectralTurningCoefficient_bound (h b eta omega gamma r₀ d M xi : ℝ)
    (hr₀ : 0 < r₀) (hd : 0≤d) (heta : 0≤eta) (hM : 0≤M)
    (hxi : |xi|≤M) (hsmall : d*M ≤ r₀/2)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) :
    ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi-(xi : ℂ)‖≤
      (17/2)*M^2*d/r₀+|gamma| * d^2 := by
  have hdelta : |d*xi| ≤ r₀/2 := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left hxi hd).trans hsmall
  have hb := spectralTurning_rescaled_error h b eta omega r₀ d xi hr₀ heta hdelta hzero hscale
  have hc := spectralTurning_rescaled_coefficient eta r₀ d hr₀ hd heta hscale
  have hxi2 : xi^2≤M^2 := by nlinarith [sq_abs xi,abs_nonneg xi]
  have hre : |d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi|≤
      (17/2)*M^2*d/r₀ := by
    calc
      _ ≤ d^4*xi^2*(1/16+16*(eta+99/4)/r₀^4) := hb
      _ = (d^4*(1/16+16*(eta+99/4)/r₀^4))*xi^2 := by ring
      _ ≤ ((17/2)*d/r₀)*M^2 := mul_le_mul hc hxi2 (sq_nonneg xi) (by positivity)
      _ = _ := by ring
  have he : spectralTurningCoefficient h b eta omega gamma r₀ d xi-(xi : ℂ)=
      ((d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi : ℝ) : ℂ)+
        Complex.I*((gamma*d^2 : ℝ) : ℂ) := by
    dsimp only [spectralTurningCoefficient]
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖((d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi : ℝ) : ℂ)‖+
        ‖Complex.I*((gamma*d^2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi|+|gamma| * d^2 := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg d)]
    _ ≤ _ := add_le_add hre le_rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact Cauchy-state rescaling at a turning point. The value and derivative
factors preserve the complex flux. -/

namespace DefocusingNLS

theorem spectralTurningState_hasDerivAt
    (r₀ d s xi : ℝ) (hs : s≠0) (hsq : s^2=d) (q : ℝ → ℂ × ℂ) (V : ℂ)
    (hq : HasDerivAt q (spectralScalarField V (q (r₀+d*xi))) (r₀+d*xi)) :
    HasDerivAt (spectralTurningState r₀ d s q)
      (spectralScalarField ((d : ℂ)^2*V) (spectralTurningState r₀ d s q xi)) xi := by
  have hsC : (s : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs
  have hsqC : (s : ℂ)^2=(d : ℂ) := by exact_mod_cast hsq
  have hcomp := hq.scomp xi (((hasDerivAt_id xi).const_mul d).const_add r₀)
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt xi hcomp
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt xi hcomp
  apply ((h1.div_const (s : ℂ)).prodMk (h2.const_mul (s : ℂ))).congr_deriv
  apply Prod.ext
  · dsimp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
      Prod.smul_fst,Prod.smul_snd,spectralScalarField,spectralTurningState]
    rw [Complex.real_smul]
    field_simp
    linear_combination -(q (r₀+d*xi)).2*hsqC
  · dsimp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
      Prod.smul_fst,Prod.smul_snd,spectralScalarField,spectralTurningState]
    rw [Complex.real_smul]
    field_simp
    linear_combination -(d : ℂ)*V*(q (r₀+d*xi)).1*hsqC

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningScaledNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The turning-point scaling preserves the shell norm when its frequency
weight is scaled as well. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_scaled_weight (d : ℝ) (hd : 0 ≤ d) (z : ℂ) :
    Real.sqrt d * Real.sqrt ‖Complex.sqrt z‖ =
      Real.sqrt (Real.sqrt ‖(d : ℂ)^2 * z‖) := by
  have hz : Real.sqrt ‖z‖ = ‖Complex.sqrt z‖ := by
    have hsq := spectralComplexSqrt_norm_sq z
    have hrt := Real.sq_sqrt (norm_nonneg z)
    nlinarith [Real.sqrt_nonneg ‖z‖,norm_nonneg (Complex.sqrt z)]
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,
    Real.sqrt_mul (sq_nonneg d),Real.sqrt_sq hd,hz,Real.sqrt_mul hd]

theorem spectralShellNorm_controls_norm (a b k : ℝ) (ha : 0 < a)
    (hak : a ≤ k) (hkb : k ≤ b) (u : ℂ × ℂ) :
    ‖u‖ ≤ max a⁻¹ b * spectralShellNorm k u := by
  have hk : 0 < k := ha.trans_le hak
  have hN := spectralShellNorm_nonneg k hk.le u
  have hf := spectralShellNorm_value k hk u
  have hs := spectralShellNorm_slope k hk u
  rw [Prod.norm_def]
  apply max_le
  · calc
      ‖u.1‖ ≤ spectralShellNorm k u / k := hf
      _ = k⁻¹ * spectralShellNorm k u := by ring
      _ ≤ a⁻¹ * spectralShellNorm k u :=
        mul_le_mul_of_nonneg_right (inv_anti₀ ha hak) hN
      _ ≤ max a⁻¹ b * spectralShellNorm k u :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  · exact hs.trans (mul_le_mul_of_nonneg_right (hkb.trans (le_max_right _ _)) hN)

theorem spectralTurning_scaled_weight
    (h b eta omega gamma r₀ d xi : ℝ) (hd : 0 ≤ d) :
    Real.sqrt d * Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma (r₀+d*xi)‖ =
      Real.sqrt (Real.sqrt ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi‖) := by
  simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
    one_mul,spectralTurningCoefficient,Complex.ofReal_pow] using
    spectralComplexSqrt_scaled_weight d hd
      ((homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi) : ℂ) +
        Complex.I*(gamma : ℂ))


theorem spectralTurningState_shell_norm (r₀ d s xi k : ℝ) (hs : 0 < s) (hk : 0 < k)
    (q : ℝ → ℂ × ℂ) :
    spectralShellNorm (s*k) (spectralTurningState r₀ d s q xi) =
      spectralShellNorm k (q (r₀+d*xi)) := by
  simp only [spectralShellNorm,spectralTurningState,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarIntervalBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact-interval bounds for the scaled scalar Cauchy equation, used to
cross the fixed Airy interval uniformly in the original spectral parameters. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_interval_norm_bound (a b B : ℝ) (hB : 0 ≤ B)
    (V : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc a b))
    (hD : ∀ t ∈ Icc a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ B) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖q t‖ ≤ ‖q a‖*Real.exp ((1+B)*(b-a)) := by
  have hh := spectralScalar_interval_stability a b B 0 0 hB (by norm_num) (by norm_num)
    V V q (fun _ => 0) hq continuousOn_const hD
    (fun t _ => by
      have hz : spectralScalarField (V t) (0 : ℂ × ℂ) = 0 := by
        ext <;> simp only [spectralScalarField,Prod.fst_zero,Prod.snd_zero,mul_zero]
      rw [hz]
      exact hasDerivAt_const t (0 : ℂ × ℂ))
    hV (by simp) (by simp) t ht
  simpa only [sub_zero,mul_zero,zero_div,add_zero] using hh

theorem spectralScalar_interval_norm_reverse (a b B : ℝ) (hab : a ≤ b) (hB : 0 ≤ B)
    (V : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc a b))
    (hD : ∀ t ∈ Icc a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ B) :
    ‖q a‖ ≤ ‖q b‖*Real.exp ((1+B)*(b-a)) := by
  let j := fun t : ℝ => a+b-t
  have hj (t : ℝ) (ht : t ∈ Icc a b) : j t ∈ Icc a b := by
    dsimp only [j]
    constructor <;> linarith [ht.1,ht.2]
  let Q := spectralScalarReflect a b q
  have hQ : ContinuousOn Q (Icc a b) :=
    ((hq.comp (continuous_const.sub continuous_id).continuousOn hj).fst).prodMk
      ((hq.comp (continuous_const.sub continuous_id).continuousOn hj).snd.neg)
  have hQD (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt Q (spectralScalarField (V (j t)) (Q t)) t :=
    spectralScalarReflect_hasDerivAt a b t q (V (j t)) (hD (j t) (hj t ht))
  have hh := spectralScalar_interval_norm_bound a b B hB (fun t => V (j t)) Q hQ hQD
    (fun t ht => hV (j t) (hj t ht)) b ⟨hab,le_rfl⟩
  simpa only [Q,spectralScalarReflect,add_sub_cancel_right,add_sub_cancel_left,
    Prod.norm_def,norm_neg] using hh

theorem spectralShellNorm_le_norm (a b k : ℝ) (ha : 0 < a) (hak : a ≤ k) (hkb : k ≤ b)
    (u : ℂ × ℂ) : spectralShellNorm k u ≤ (b+a⁻¹)*‖u‖ := by
  have hk : 0 < k := ha.trans_le hak
  dsimp only [spectralShellNorm]
  have h₁ := mul_le_mul hkb (norm_fst_le u) (norm_nonneg _) (hk.le.trans hkb)
  have h₂ := mul_le_mul (inv_anti₀ ha hak) (norm_snd_le u) (norm_nonneg _) (inv_nonneg.mpr ha.le)
  nlinarith


theorem spectralScalar_interval_shell_bound (a b B low up ka kb : ℝ)
    (hab : a ≤ b) (hB : 0 ≤ B) (hlow : 0 < low)
    (hka : low ≤ ka) (hka' : ka ≤ up) (hkb : low ≤ kb) (hkb' : kb ≤ up)
    (V : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc a b))
    (hD : ∀ t ∈ Icc a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ B) :
    let C := (up+low⁻¹)*max low⁻¹ up*Real.exp ((1+B)*(b-a))
    spectralShellNorm kb (q b) ≤ C*spectralShellNorm ka (q a) ∧
      spectralShellNorm ka (q a) ≤ C*spectralShellNorm kb (q b) := by
  have hup : 0 ≤ up := (hlow.le.trans hka).trans hka'
  have hc : 0 ≤ up+low⁻¹ := by positivity
  have hf := spectralScalar_interval_norm_bound a b B hB V q hq hD hV b ⟨hab,le_rfl⟩
  have hr := spectralScalar_interval_norm_reverse a b B hab hB V q hq hD hV
  constructor
  · calc
      _ ≤ (up+low⁻¹)*‖q b‖ := spectralShellNorm_le_norm low up kb hlow hkb hkb' _
      _ ≤ (up+low⁻¹)*(‖q a‖*Real.exp ((1+B)*(b-a))) := mul_le_mul_of_nonneg_left hf hc
      _ ≤ (up+low⁻¹)*((max low⁻¹ up*spectralShellNorm ka (q a))*Real.exp ((1+B)*(b-a))) := by
        gcongr
        exact spectralShellNorm_controls_norm low up ka hlow hka hka' _
      _ = _ := by ring
  · calc
      _ ≤ (up+low⁻¹)*‖q a‖ := spectralShellNorm_le_norm low up ka hlow hka hka' _
      _ ≤ (up+low⁻¹)*(‖q b‖*Real.exp ((1+B)*(b-a))) := mul_le_mul_of_nonneg_left hr hc
      _ ≤ (up+low⁻¹)*((max low⁻¹ up*spectralShellNorm kb (q b))*Real.exp ((1+B)*(b-a))) := by
        gcongr
        exact spectralShellNorm_controls_norm low up kb hlow hkb hkb' _
      _ = _ := by ring


theorem spectralScalar_interval_shell_subinterval (a b B low up : ℝ) (hab : a ≤ b)
    (hB : 0 ≤ B) (hlow : 0 < low) (V : ℝ → ℂ) (k : ℝ → ℝ) (q : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b))
    (hD : ∀ t ∈ Icc a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (hk : ∀ t ∈ Icc a b, low ≤ k t ∧ k t ≤ up)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    let C := (up+low⁻¹)*max low⁻¹ up*Real.exp ((1+B)*(b-a))
    spectralShellNorm (k t) (q t) ≤ C*spectralShellNorm (k r) (q r) ∧
      spectralShellNorm (k r) (q r) ≤ C*spectralShellNorm (k t) (q t) := by
  have hsub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1 ht.2
  have hb := spectralScalar_interval_shell_bound r t B low up (k r) (k t) hrt hB hlow
    (hk r hr).1 (hk r hr).2 (hk t ht).1 (hk t ht).2 V q (hq.mono hsub)
    (fun s hs => hD s (hsub hs)) (fun s hs => hV s (hsub hs))
  have hup : 0 ≤ up := hlow.le.trans ((hk a ⟨le_rfl,hab⟩).1.trans (hk a ⟨le_rfl,hab⟩).2)
  have hNr := spectralShellNorm_nonneg (k r) (hlow.le.trans (hk r hr).1) (q r)
  have hNt := spectralShellNorm_nonneg (k t) (hlow.le.trans (hk t ht).1) (q t)
  constructor
  · exact hb.1.trans (by gcongr <;> linarith [hr.1,ht.2])
  · exact hb.2.trans (by gcongr <;> linarith [hr.1,ht.2])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local uniqueness from two constructed comparison solutions and conserved
Wronskians. No global coefficient extension is required. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_unique_right (a b : ℝ) (hab : a≤b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Ioo a b, HasDerivAt p (spectralScalarField (V t) (p t)) t)
    (hinit : q a=p a) : q b=p b := by
  obtain ⟨D,hD,hDa,hDD⟩ := spectralScalar_local_exists a b hab V hV (1,0)
  obtain ⟨U,hU,hUa,hUD⟩ := spectralScalar_local_exists a b hab V hV (0,1)
  have hDD' (t : ℝ) (ht : t ∈ Ioo a b) := hDD t ⟨ht.1.le,ht.2.le⟩
  have hUD' (t : ℝ) (ht : t ∈ Ioo a b) := hUD t ⟨ht.1.le,ht.2.le⟩
  have hW := spectralScalarWronskian_eq a b hab V D U hD.continuousOn hU.continuousOn hDD' hUD'
  rw [hDa,hUa] at hW
  have hWb : spectralScalarWronskian (D b) (U b)=1 := by simpa only [spectralScalarWronskian,mul_one,mul_zero,sub_zero] using hW
  have hqU := spectralScalarWronskian_eq a b hab V q U hq hU.continuousOn hqD hUD'
  have hpU := spectralScalarWronskian_eq a b hab V p U hp hU.continuousOn hpD hUD'
  have hDq := spectralScalarWronskian_eq a b hab V D q hD.continuousOn hq hDD' hqD
  have hDp := spectralScalarWronskian_eq a b hab V D p hD.continuousOn hp hDD' hpD
  have he1 : spectralScalarWronskian (q b) (U b)=spectralScalarWronskian (p b) (U b) := by
    rw [hqU,hinit,hpU]
  have he2 : spectralScalarWronskian (D b) (q b)=spectralScalarWronskian (D b) (p b) := by
    rw [hDq,hinit,hDp]
  have hqd := spectralScalarWronskian_decomposition (D b) (U b) (q b) 1 one_ne_zero hWb
  have hpd := spectralScalarWronskian_decomposition (D b) (U b) (p b) 1 one_ne_zero hWb
  rw [he1,he2] at hqd
  exact hqd.symm.trans hpd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarNonzero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero scalar Cauchy solution cannot vanish at an earlier point. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_ne_zero_of_right (a b : ℝ) (hab : a ≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (q : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hb : q b ≠ 0) : q a ≠ 0 := by
  intro ha
  have he := spectralScalar_unique_right a b hab V hV q (fun _ => 0) hq continuousOn_const
    hD (fun t _ => by simpa only [spectralScalarField,Prod.fst_zero,Prod.snd_zero,mul_zero,neg_zero,
      Prod.mk_zero_zero] using hasDerivAt_const t (0 : ℂ × ℂ)) ha
  exact hb he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralThreeRegionBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Join estimates from the forbidden, central, and oscillatory regions
without comparing the actions of distinct scalar channels. -/

open Set
namespace DefocusingNLS

theorem spectralTruncatedAction_antitone (R a E : ℝ) (hRa : R ≤ a) (_haE : a ≤ E)
    (H : ℝ → ℝ) (hH : AntitoneOn H (Icc R a)) (ha : H a = 0) :
    AntitoneOn (spectralTruncatedAction a H) (Icc R E) := by
  intro r hr s hs hrs
  by_cases hsa : s ≤ a
  · have hra := hrs.trans hsa
    simp only [spectralTruncatedAction,ite_eq_left hsa,ite_eq_left hra]
    exact hH ⟨hr.1,hra⟩ ⟨hs.1,hsa⟩ hrs
  · by_cases hra : r ≤ a
    · simp only [spectralTruncatedAction,ite_eq_right hsa,ite_eq_left hra]
      exact ha ▸ hH ⟨hr.1,hra⟩ ⟨hRa,le_rfl⟩ hra
    · simp only [spectralTruncatedAction,ite_eq_right hsa,ite_eq_right hra,le_refl]

theorem spectralThreeRegion_bound (R a b E A C D B : ℝ)
    (_hRa : R ≤ a) (hab : a ≤ b) (_hbE : b ≤ E)
    (_hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (N H : ℝ → ℝ) (_ha : H a = 0)
    (hleft : ∀ r ∈ Icc R a, N r ≤ A*Real.exp (H r)*B)
    (hcentral : ∀ r ∈ Icc a b, N r ≤ C*B)
    (hright : ∀ r ∈ Icc b E, N r ≤ D*N b) :
    ∀ r ∈ Icc R E,
      N r ≤ max A (C*D)*Real.exp (spectralTruncatedAction a H r)*B := by
  intro r hr
  by_cases hra : r ≤ a
  · simp only [spectralTruncatedAction,ite_eq_left hra]
    exact (hleft r ⟨hr.1,hra⟩).trans (by gcongr; exact le_max_left _ _)
  · simp only [spectralTruncatedAction,ite_eq_right hra,Real.exp_zero,mul_one]
    by_cases hrb : r ≤ b
    · have hCD : C ≤ C*D := by nlinarith
      exact (hcentral r ⟨le_of_not_ge hra,hrb⟩).trans
        (mul_le_mul_of_nonneg_right (hCD.trans (le_max_right _ _)) hB)
    · calc
        N r ≤ D*N b := hright r ⟨le_of_not_ge hrb,hr.2⟩
        _ ≤ D*(C*B) := mul_le_mul_of_nonneg_left (hcentral b ⟨hab,le_rfl⟩) (by linarith)
        _ = (C*D)*B := by ring
        _ ≤ max A (C*D)*B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralThreeRegionTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Propagate an endpoint state and an outgoing state with separate constants,
retaining the action only on the forbidden part of the interval. -/

open Set
namespace DefocusingNLS

theorem spectralThreeRegion_forward (R a b E A C D : ℝ)
    (hRa : R ≤ a) (hab : a ≤ b) (hbE : b ≤ E)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (N H : ℝ → ℝ) (hNR : 0 ≤ N R) (ha : H a = 0)
    (hleft : ∀ r ∈ Icc R a, N r ≤ A*Real.exp (H R-H r)*N R)
    (hcentral : ∀ r ∈ Icc a b, N r ≤ C*N a)
    (hright : ∀ r ∈ Icc b E, N r ≤ D*N b) :
    ∀ r ∈ Icc R E, N r ≤ max A (C*A*D)*
      Real.exp (H R-spectralTruncatedAction a H r)*N R := by
  have haN : N a ≤ A*(Real.exp (H R)*N R) := by
    simpa only [ha,sub_zero,mul_assoc] using hleft a ⟨hRa,le_rfl⟩
  have hcN (r : ℝ) (hr : r ∈ Icc a b) : N r ≤ (C*A)*(Real.exp (H R)*N R) := by
    calc
      N r ≤ C*N a := hcentral r hr
      _ ≤ C*(A*(Real.exp (H R)*N R)) := mul_le_mul_of_nonneg_left haN hC
      _ = _ := by ring
  have hh := spectralThreeRegion_bound R a b E A (C*A) D (Real.exp (H R)*N R)
    hRa hab hbE hA (mul_nonneg hC hA) hD (mul_nonneg (Real.exp_pos _).le hNR)
    N (fun r => -H r) (by simp only [ha,neg_zero])
    (fun r hr => by
      convert hleft r hr using 1
      all_goals try with_reducible_and_instances rfl
      rw [Real.exp_sub,Real.exp_neg]
      field_simp
      ) hcN hright
  intro r hr
  have he : spectralTruncatedAction a (fun s => -H s) r = -spectralTruncatedAction a H r := by
    unfold spectralTruncatedAction
    split_ifs <;> simp only [neg_zero]
  have hb := hh r hr
  rw [he] at hb
  convert hb using 1
  all_goals try with_reducible_and_instances rfl
  rw [Real.exp_sub,Real.exp_neg]
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralThreeRegionGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend the Dirichlet/outgoing construction across a turning interval and
the oscillatory region. No exponential comparison between channels is needed. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_three_region_green_and_extension (R a b E A C D c : ℝ)
    (hRa : R ≤ a) (hab : a ≤ b) (hbE : b ≤ E)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 1 ≤ D) (hc : 0 < c)
    (V : ℝ → ℂ) (k H : ℝ → ℝ)
    (hV : ContinuousOn V (Icc R E)) (hk : ∀ r ∈ Icc R E, 0 < k r)
    (hH : AntitoneOn H (Icc R a)) (ha : H a = 0)
    (U : ℝ → ℂ × ℂ) (hUc : ContinuousOn U (Icc R E))
    (hUD : ∀ r ∈ Ioo R E, HasDerivAt U (spectralScalarField (V r) (U r)) r)
    (hN : 0 < spectralShellNorm (k a) (U a))
    (hvalue : c*Real.exp (H R)*spectralShellNorm (k a) (U a) ≤ k R*‖(U R).1‖)
    (hleft : ∀ q : ℝ → ℂ × ℂ, ContinuousOn q (Icc R E) →
      (∀ r ∈ Ioo R E, HasDerivAt q (spectralScalarField (V r) (q r)) r) →
      ∀ r ∈ Icc R a,
        spectralShellNorm (k r) (q r) ≤ A*Real.exp (H R-H r)*spectralShellNorm (k R) (q R) ∧
        spectralShellNorm (k r) (q r) ≤ A*Real.exp (H r)*spectralShellNorm (k a) (q a))
    (hcentral : ∀ q : ℝ → ℂ × ℂ, ContinuousOn q (Icc R E) →
      (∀ r ∈ Ioo R E, HasDerivAt q (spectralScalarField (V r) (q r)) r) →
      ∀ r ∈ Icc a b, spectralShellNorm (k r) (q r) ≤ C*spectralShellNorm (k a) (q a))
    (hright : ∀ q : ℝ → ℂ × ℂ, ContinuousOn q (Icc R E) →
      (∀ r ∈ Ioo R E, HasDerivAt q (spectralScalarField (V r) (q r)) r) →
      ∀ r ∈ Icc b E, spectralShellNorm (k r) (q r) ≤ D*spectralShellNorm (k b) (q b)) :
    ∃ (Y : ℝ → ℂ × ℂ) (W : ℂ), Continuous Y ∧ Y R = (0,(k R : ℂ)) ∧
      (∀ r ∈ Icc R E, HasDerivAt Y (spectralScalarField (V r) (Y r)) r) ∧
      W ≠ 0 ∧ (∀ r ∈ Icc R E, spectralScalarWronskian (Y r) (U r) = W) ∧
      (∀ r ∈ Icc R E, ∀ t ∈ Icc R E,
        spectralShellNorm (k r) (spectralScalarGreenState Y U W r t) ≤
          max A (C*A*D)*max A (C*D)/(c*k t)) ∧
      ∀ z : ℂ, ∀ r ∈ Icc R E,
        spectralShellNorm (k r) ((z/(U R).1) • U r) ≤ (max A (C*D)/c)*k R*‖z‖ := by
  let N := spectralShellNorm (k a) (U a)
  let G := spectralTruncatedAction a H
  have hRE : R ≤ E := hRa.trans (hab.trans hbE)
  have hGR : G R = H R := by simp only [G,spectralTruncatedAction,ite_eq_left hRa]
  have hUb : ∀ r ∈ Icc R E, spectralShellNorm (k r) (U r) ≤ max A (C*D)*N*Real.exp (G r) := by
    intro r hr
    have hh := spectralThreeRegion_bound R a b E A C D N hRa hab hbE hA hC hD hN.le
      (fun t => spectralShellNorm (k t) (U t)) H ha
      (fun t ht => (hleft U hUc hUD t ht).2) (hcentral U hUc hUD) (hright U hUc hUD) r hr
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    ring
  obtain ⟨Y,W,hYc,hYR,hYD,hW,hdet,hYb,hWb,hgreen⟩ :=
    spectralScalar_dirichlet_green_scaled_data R E (max A (C*A*D)) (max A (C*D)) c N
      hRE (hA.trans (le_max_left _ _)) (hA.trans (le_max_left _ _)) hc hN V k G hV hk
      (spectralTruncatedAction_antitone R a E hRa (hab.trans hbE) H hH ha) U hUc hUD hUb
      (by rw [hGR]; simpa only [N,mul_assoc,mul_left_comm,mul_comm] using hvalue)
      (by
        intro q hq hqD r hr
        rw [hGR]
        exact spectralThreeRegion_forward R a b E A C D hRa hab hbE hA hC hD
          (fun t => spectralShellNorm (k t) (q t)) H
          (spectralShellNorm_nonneg _ (hk R ⟨le_rfl,hRE⟩).le _) ha
          (fun t ht => (hleft q hq hqD t ht).1) (hcentral q hq hqD) (hright q hq hqD) r hr)
  refine ⟨Y,W,hYc,hYR,hYD,hW,hdet,hgreen,?_⟩
  intro z r hr
  apply spectralOutgoing_extension_bound (k r) (k R) (max A (C*D)) c N (G r) (G R)
    (U r) (U R) z (hA.trans (le_max_left _ _)) hc hN
  · exact spectralTruncatedAction_antitone R a E hRa (hab.trans hbE) H hH ha
      ⟨le_rfl,hRE⟩ hr hr.1
  · exact hUb r hr
  · rw [hGR]
    simpa only [N,mul_assoc,mul_left_comm,mul_comm] using hvalue

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningDerivativeBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Derivative bounds near and away from the unique Liouville turning point. -/

namespace DefocusingNLS

theorem spectralLiouvilleSlope_near (eta r₀ r : ℝ) (heta : 0≤eta)
    (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) (hr' : r≤2*r₀) :
    spectralLiouvilleSlope eta r₀/8≤ spectralLiouvilleSlope eta r ∧
      spectralLiouvilleSlope eta r≤8*spectralLiouvilleSlope eta r₀ := by
  have hrp : 0 < r := by linarith
  have hL : 0≤2*(eta+99/4) := by positivity
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ r₀/2) hr 3
  have hu := pow_le_pow_left₀ hrp.le hr' 3
  norm_num only [div_pow, mul_pow] at hl hu
  have h1 := div_le_div_of_nonneg_left hL (by positivity : 0 < r₀^3/8) hl
  have h2 := div_le_div_of_nonneg_left hL (by positivity : 0 < r^3) hu
  have he1 : 2*(eta+99/4)/(r₀^3/8)=8*(2*(eta+99/4)/r₀^3) := by ring
  have he2 : 2*(eta+99/4)/(8*r₀^3)=(2*(eta+99/4)/r₀^3)/8 := by ring
  rw [he1] at h1
  rw [he2] at h2
  dsimp only [spectralLiouvilleSlope]
  constructor <;> linarith

theorem spectralLiouvilleSecond_relative (eta r : ℝ) (heta : 0≤eta) (hr : 0 < r) :
    |spectralLiouvilleSecond eta r|≤(3/r)*spectralLiouvilleSlope eta r := by
  have hterm : 0≤6*(eta+99/4)/r^4 := by positivity
  have hnorm : |(1/8 : ℝ)-6*(eta+99/4)/r^4|≤|1/8|+|6*(eta+99/4)/r^4| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (1/8 : ℝ) (6*(eta+99/4)/r^4)
  simp only [abs_of_nonneg hterm,abs_of_nonneg (by norm_num : (0 : ℝ)≤1/8)] at hnorm
  have he : (3/r)*spectralLiouvilleSlope eta r=3/8+6*(eta+99/4)/r^4 := by
    dsimp only [spectralLiouvilleSlope]
    field_simp [hr.ne']
    ring
  dsimp only [spectralLiouvilleSecond]
  rw [he]
  linarith

theorem spectralLiouvilleSecond_near (eta r₀ r : ℝ) (heta : 0≤eta)
    (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) :
    |spectralLiouvilleSecond eta r|≤(6/r₀)*spectralLiouvilleSlope eta r := by
  have hrp : 0 < r := by linarith
  have hs : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hd : 3/r≤6/r₀ := (div_le_div_iff₀ hrp hr₀).mpr (by linarith)
  exact (spectralLiouvilleSecond_relative eta r heta hrp).trans (mul_le_mul_of_nonneg_right hd hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFrequencyGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Linear control of the actual frequency on the fixed-size turning annulus. -/

open Set
namespace DefocusingNLS

theorem spectralTurningFrequency_growth (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hr' : r≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (spectralLiouvilleSlope eta r₀/8)*(r-r₀)≤
      homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    homogeneousSpectralLocalizationFrequency h b eta omega r≤
      (8*spectralLiouvilleSlope eta r₀)*(r-r₀) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have hp (t : ℝ) (ht : t ∈ Icc r₀ r) : 0<t := hr₀.trans_le ht.1
  have hd (t : ℝ) (ht : t ∈ Icc r₀ r) :
      HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (hp t ht)
  have hc : ContinuousOn F (Icc r₀ r) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Icc r₀ r)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hbounds (t : ℝ) (ht : t ∈ Icc r₀ r) :=
    spectralLiouvilleSlope_near eta r₀ t heta hr₀ (by linarith [ht.1]) (ht.2.trans hr')
  have hl := (convex_Icc r₀ r).mul_sub_le_image_sub_of_le_deriv hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).1)
    r₀ ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩ hr
  have hu := (convex_Icc r₀ r).image_sub_le_mul_sub_of_deriv_le hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).2)
    r₀ ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩ hr
  dsimp only [F] at hl hu
  rw [hz,sub_zero] at hl hu
  exact ⟨hl,hu⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPositiveIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The near-turning oscillatory WKB error for the actual Liouville potential. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_positive_integral (h b eta omega r₀ a c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (ha : r₀<a) (hac : a ≤ c) (hc : c≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (∫ t in a..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
        (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t))^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t))^3))≤
      5*(8*spectralLiouvilleSlope eta r₀)/
        (24*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega a))^3)+
      (6/r₀)/(2*Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega a)) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := hr₀.trans (ha.trans_le ht.1)
  have hF0 (t : ℝ) (ht : t ∈ Icc a c) : 0<F t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀ (ht0 t ht) (ha.trans_le ht.1)
    simpa only [hz] using hh
  have hFD (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (ht0 t ht)
  have hFc : ContinuousOn F (Icc a c) := fun t ht => (hFD t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) :=
    fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hec : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hB : 0≤8*spectralLiouvilleSlope eta r₀ := by
    dsimp only [spectralLiouvilleSlope]
    positivity
  exact spectralWKB_residual_integral a c (6/r₀) (8*spectralLiouvilleSlope eta r₀) hac
    (by positivity) hB (fun t => Real.sqrt (F t)) (spectralLiouvilleSlope eta)
    (spectralLiouvilleSecond eta) (Real.continuous_sqrt.comp_continuousOn hFc) hgc hec
    (fun t ht => Real.sqrt_pos.2 (hF0 t ht))
    (fun t ht => by dsimp only [spectralLiouvilleSlope]; have := ht0 t ht; positivity)
    (fun t ht => (spectralLiouvilleSlope_near eta r₀ t heta hr₀
      (by linarith [ht.1]) (ht.2.trans hc)).2)
    (fun t ht => spectralLiouvilleSecond_near eta r₀ t heta hr₀ (by linarith [ht.1]))
    (fun t ht => (hFD t ⟨ht.1.le,ht.2.le⟩).sqrt (hF0 t ⟨ht.1.le,ht.2.le⟩).ne')

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPositiveScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A parameter-uniform near-turning error. The first term decays with the
fixed Airy cutoff and the second vanishes as the turning scale shrinks. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_positive_scaled_integral (h b eta omega r₀ d M c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (hac : r₀+M*d ≤ c) (hc : c≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in (r₀+M*d)..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
        (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t))^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t))^3))≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let a := r₀+M*d
  let p := Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega a)
  let s := Real.sqrt (M/8)
  let g := spectralLiouvilleSlope eta r₀
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have har : a≤2*r₀ := hac.trans hc
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hgs : g*d^3=1 := hscale
  have hlow := (spectralTurningFrequency_growth h b eta omega r₀ a heta hr₀ ha.le har hz).1
  have hF : 0<homogeneousSpectralLocalizationFrequency h b eta omega a :=
    lt_of_lt_of_le (mul_pos (div_pos hg (by norm_num)) (sub_pos.2 ha)) hlow
  have hp : 0<p := Real.sqrt_pos.2 hF
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hpsq : p^2=homogeneousSpectralLocalizationFrequency h b eta omega a := Real.sq_sqrt hF.le
  have hprod : s≤p*d := by
    apply Real.sqrt_le_iff.2
    refine ⟨mul_nonneg hp.le hd.le,?_⟩
    have hl := mul_le_mul_of_nonneg_right hlow (sq_nonneg d)
    have he : (g/8*(a-r₀))*d^2=M/8 := by
      dsimp only [a]
      calc
        _ = M/8*(g*d^3) := by ring
        _ = M/8 := by rw [hgs,mul_one]
    change (g/8*(a-r₀))*d^2≤_ at hl
    rw [he] at hl
    simpa only [mul_pow,hpsq] using hl
  have hcube := pow_le_pow_left₀ hs.le hprod 3
  have hgp : g*s^3≤p^3 := by
    calc
      _ ≤ g*(p*d)^3 := mul_le_mul_of_nonneg_left hcube hg.le
      _ = p^3*(g*d^3) := by ring
      _ = p^3 := by rw [hgs,mul_one]
  have h1 : g/p^3≤1/s^3 := (div_le_div_iff₀ (pow_pos hp 3) (pow_pos hs 3)).mpr (by simpa using hgp)
  have h2 : 1/p≤d/s := (div_le_div_iff₀ hp hs).mpr (by simpa only [one_mul,mul_comm d p] using hprod)
  have hb := spectralTurning_positive_integral h b eta omega r₀ a c heta hr₀ ha hac hc hz
  calc
    _ ≤ 5*(8*g)/(24*p^3)+(6/r₀)/(2*p) := hb
    _ = (5/3)*(g/p^3)+(3/r₀)*(1/p) := by ring
    _ ≤ (5/3)*(1/s^3)+(3/r₀)*(d/s) := add_le_add
      (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by dsimp only [s] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningComplexIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex residual has the same parameter-uniform near-turn bound. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_complex_scaled_integral (h b eta omega gamma r₀ d M c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (hac : r₀+M*d ≤ c) (hc : c≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in (r₀+M*d)..c,
      ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let a := r₀+M*d
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have ha0 : 0<a := hr₀.trans ha
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha0.trans_le ht.1
  have hF0 (t : ℝ) (ht : t ∈ Icc a c) : 0<F t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀ (ht0 t ht) (ha.trans_le ht.1)
    simpa only [hz] using hh
  have hFc : ContinuousOn F (Icc a c) := fun t ht =>
    (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (ht0 t ht)).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun t => Real.sqrt (F t)) (Icc a c) :=
    Real.continuous_sqrt.comp_continuousOn hFc
  have hpn (t : ℝ) (ht : t ∈ Icc a c) : Real.sqrt (F t)≠0 :=
    (Real.sqrt_pos.2 (hF0 t ht)).ne'
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have he : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hreal : ContinuousOn (fun t => (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt (F t))^5+|spectralLiouvilleSecond eta t|/(4*(Real.sqrt (F t))^3))
      (Icc a c) := ((continuousOn_const.mul (hg.pow 2)).div (hp.pow 5)
    (fun t ht => pow_ne_zero _ (hpn t ht))).add
    (he.abs.div (continuousOn_const.mul (hp.pow 3))
      (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
  have hcomplex := (spectralLiouvilleResidual_continuousOn 1 h b eta omega gamma a c
    (by norm_num) ha0 (fun t ht => by simpa only [one_mul] using hF0 t ht)).2
  have hle := intervalIntegral.integral_mono_on (μ := volume) hac
    (hcomplex.intervalIntegrable_of_Icc hac) (hreal.intervalIntegrable_of_Icc hac)
    (fun t ht => by
      have hh := spectralLiouville_weighted_residual_le 1 h b eta omega gamma t
        (by norm_num) (hF0 t ht).ne'
      have hFt : 0<homogeneousSpectralLocalizationFrequency h b eta omega t := hF0 t ht
      simpa only [abs_of_pos hFt] using hh)
  exact hle.trans (spectralTurning_positive_scaled_integral h b eta omega r₀ d M c
    heta hr₀ hd hM hac hc hz hscale)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningForbiddenGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative potential bounds on the forbidden side of the turning point. -/

open Set
namespace DefocusingNLS

theorem spectralTurning_forbidden_growth (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) (hr' : r ≤ r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (spectralLiouvilleSlope eta r₀/8)*(r₀-r)≤
      -homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    -homogeneousSpectralLocalizationFrequency h b eta omega r≤
      (8*spectralLiouvilleSlope eta r₀)*(r₀-r) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have hp (t : ℝ) (ht : t ∈ Icc r r₀) : 0<t := by linarith [ht.1]
  have hd (t : ℝ) (ht : t ∈ Icc r r₀) :
      HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (hp t ht)
  have hc : ContinuousOn F (Icc r r₀) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Icc r r₀)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hbounds (t : ℝ) (ht : t ∈ Icc r r₀) :=
    spectralLiouvilleSlope_near eta r₀ t heta hr₀ (hr.trans ht.1) (by linarith [ht.2])
  have hl := (convex_Icc r r₀).mul_sub_le_image_sub_of_le_deriv hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).1)
    r ⟨le_rfl,hr'⟩ r₀ ⟨hr',le_rfl⟩ hr'
  have hu := (convex_Icc r r₀).image_sub_le_mul_sub_of_deriv_le hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).2)
    r ⟨le_rfl,hr'⟩ r₀ ⟨hr',le_rfl⟩ hr'
  dsimp only [F] at hl hu
  rw [hz,zero_sub] at hl hu
  exact ⟨hl,hu⟩

theorem spectralTurning_forbidden_far (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 0 < r) (hrr : r ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    r₀^2/32≤-homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    spectralLiouvilleSlope eta r≤
      4*(-homogeneousSpectralLocalizationFrequency h b eta omega r)/r := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hr02 : 0 < r₀^2 := sq_pos_of_pos hr₀
  have hsq : 4*r^2 ≤ r₀^2 := by nlinarith
  let L := eta+99/4
  have hL : 0≤L := by dsimp only [L] <;> positivity
  have hdiv : 4*L/r₀^2≤L/r^2 := by
    apply (div_le_div_iff₀ hr02 hr2).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hL]
  have hdiv' : 4*(L/r₀^2)≤L/r^2 := by simpa only [mul_div_assoc] using hdiv
  have hterm : 0≤L/r₀^2 := div_nonneg hL hr02.le
  have he : homogeneousSpectralLocalizationFrequency h b eta omega r=
      r^2/16-r₀^2/16+L/r₀^2-L/r^2 := by
    rw [spectralTurningFrequency_identity h b eta omega r₀ r hr₀.ne' hr.ne' hz]
    dsimp only [L]
    field_simp
    ring
  constructor
  · rw [he]
    linarith only [hsq,hdiv',hterm,hr02]
  · apply (le_div_iff₀ hr).mpr
    have hg : spectralLiouvilleSlope eta r*r=r^2/8+2*L/r^2 := by
      dsimp only [spectralLiouvilleSlope,L]
      field_simp [hr.ne']
    rw [hg,he]
    simp only [mul_div_assoc]
    linarith only [hsq,hdiv',hterm,hr02]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBDecreasingIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reflection gives the endpoint form for decreasing momentum, as used on
 the forbidden side of a turning point. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_decreasing_residual_integral (a b A B : ℝ) (hab : a≤b)
    (hA : 0≤A) (hB : 0≤B) (p g e : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : ContinuousOn e (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hg0 : ∀ t ∈ Icc a b, 0≤g t) (hgB : ∀ t ∈ Icc a b, g t≤B)
    (heA : ∀ t ∈ Icc a b, |e t|≤A*g t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (-(g t/(2*p t))) t) :
    (∫ t in a..b, (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3))≤
      5*B/(24*(p b)^3)+A/(2*p b) := by
  let R := fun t : ℝ => a+b-t
  have hR : ContinuousOn R (Icc a b) := (continuous_const.sub continuous_id).continuousOn
  have hmaps : MapsTo R (Icc a b) (Icc a b) := by
    intro t ht
    dsimp only [R]
    constructor <;> linarith [ht.1,ht.2]
  have hmapsO (t : ℝ) (ht : t ∈ Ioo a b) : R t ∈ Ioo a b := by
    dsimp only [R]
    constructor <;> linarith [ht.1,ht.2]
  have hD' (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => p (R t)) (g (R t)/(2*p (R t))) t := by
    have hh := (hD (R t) (hmapsO t ht)).comp t ((hasDerivAt_id t).const_sub (a+b))
    apply hh.congr_deriv
    ring
  have hb := spectralWKB_residual_integral a b A B hab hA hB
    (fun t => p (R t)) (fun t => g (R t)) (fun t => e (R t))
    (hp.comp hR hmaps) (hg.comp hR hmaps) (he.comp hR hmaps)
    (fun t ht => hp0 (R t) (hmaps ht)) (fun t ht => hg0 (R t) (hmaps ht))
    (fun t ht => hgB (R t) (hmaps ht)) (fun t ht => heA (R t) (hmaps ht)) hD'
  dsimp only [R] at hb
  have hi := intervalIntegral.integral_comp_sub_left
    (fun t => (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3)) (a+b) (a := a) (b := b)
  rw [hi] at hb
  simpa only [add_sub_cancel_right,add_sub_cancel_left] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBScaledEndpoint
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Endpoint algebra for the turning scale, shared by the two outer intervals. -/

namespace DefocusingNLS

theorem spectralWKB_scaled_endpoint (r₀ d M p g : ℝ)
    (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M) (hp : 0<p) (hg : 0≤g)
    (hscale : g*d^3=1) (hlow : (g/8)*(M*d)≤p^2) :
    5*(8*g)/(24*p^3)+(6/r₀)/(2*p)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let s := Real.sqrt (M/8)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hprod : s≤p*d := by
    apply Real.sqrt_le_iff.2
    refine ⟨mul_nonneg hp.le hd.le,?_⟩
    have hl := mul_le_mul_of_nonneg_right hlow (sq_nonneg d)
    have he : (g/8*(M*d))*d^2=M/8 := by
      calc
        _ = M/8*(g*d^3) := by ring
        _ = M/8 := by rw [hscale,mul_one]
    rw [he] at hl
    simpa only [mul_pow] using hl
  have hcube := pow_le_pow_left₀ hs.le hprod 3
  have hgp : g*s^3≤p^3 := by
    calc
      _ ≤ g*(p*d)^3 := mul_le_mul_of_nonneg_left hcube hg
      _ = p^3*(g*d^3) := by ring
      _ = p^3 := by rw [hscale,mul_one]
  have h1 : g/p^3≤1/s^3 := (div_le_div_iff₀ (pow_pos hp 3) (pow_pos hs 3)).mpr (by simpa using hgp)
  have h2 : 1/p≤d/s := (div_le_div_iff₀ hp hs).mpr (by simpa only [one_mul,mul_comm d p] using hprod)
  calc
    _ = (5/3)*(g/p^3)+(3/r₀)*(1/p) := by ring
    _ ≤ (5/3)*(1/s^3)+(3/r₀)*(d/s) := add_le_add
      (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by dsimp only [s] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningNegativeIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The near-turning forbidden interval has the same uniform residual error. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_negative_scaled_integral (h b eta omega r₀ d M a : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (ha : r₀/2≤a) (hac : a ≤ r₀-M*d)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in a..(r₀-M*d), (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
        (Real.sqrt (-homogeneousSpectralLocalizationFrequency h b eta omega t))^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt (-homogeneousSpectralLocalizationFrequency h b eta omega t))^3))≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let c := r₀-M*d
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have hc : c < r₀ := by dsimp only [c] <;> nlinarith
  have ha0 : 0<a := by linarith
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha0.trans_le ht.1
  have hF0 (t : ℝ) (ht : t ∈ Icc a c) : F t<0 := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      (ht0 t ht) hr₀ (ht.2.trans_lt hc)
    simpa only [hz] using hh
  have hFD (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (ht0 t ht)
  have hFc : ContinuousOn F (Icc a c) := fun t ht => (hFD t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) :=
    fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hec : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hB : 0≤8*spectralLiouvilleSlope eta r₀ := by
    dsimp only [spectralLiouvilleSlope]
    positivity
  have hint := spectralWKB_decreasing_residual_integral a c (6/r₀)
    (8*spectralLiouvilleSlope eta r₀) hac (by positivity) hB
    (fun t => Real.sqrt (-F t)) (spectralLiouvilleSlope eta) (spectralLiouvilleSecond eta)
    (Real.continuous_sqrt.comp_continuousOn hFc.neg) hgc hec
    (fun t ht => Real.sqrt_pos.2 (neg_pos.2 (hF0 t ht)))
    (fun t ht => by dsimp only [spectralLiouvilleSlope]; have := ht0 t ht; positivity)
    (fun t ht => (spectralLiouvilleSlope_near eta r₀ t heta hr₀
      (ha.trans ht.1) (by linarith [ht.2])).2)
    (fun t ht => spectralLiouvilleSecond_near eta r₀ t heta hr₀ (ha.trans ht.1))
    (fun t ht => by
      have hh := (hFD t ⟨ht.1.le,ht.2.le⟩).neg.sqrt (neg_ne_zero.mpr (hF0 t ⟨ht.1.le,ht.2.le⟩).ne)
      simpa only [Pi.neg_apply,neg_div] using hh)
  have hcC : c ∈ Icc a c := ⟨hac,le_rfl⟩
  have hp : 0<Real.sqrt (-F c) := Real.sqrt_pos.2 (neg_pos.2 (hF0 c hcC))
  have hlow := (spectralTurning_forbidden_growth h b eta omega r₀ c heta hr₀
    (ha.trans hac) hc.le hz).1
  have hpoint : (spectralLiouvilleSlope eta r₀/8)*(M*d)≤(Real.sqrt (-F c))^2 := by
    rw [Real.sq_sqrt (neg_pos.2 (hF0 c hcC)).le]
    simpa only [c,sub_sub_cancel] using hlow
  exact hint.trans (spectralWKB_scaled_endpoint r₀ d M (Real.sqrt (-F c))
    (spectralLiouvilleSlope eta r₀) hr₀ hd hM hp
    (by dsimp only [spectralLiouvilleSlope] <;> positivity) hscale hpoint)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningComplexNegative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Transfer the forbidden-side near-turning estimate to the complex momentum. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_complex_negative_integral (h b eta omega gamma r₀ d M a : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (ha : r₀/2≤a) (hac : a ≤ r₀-M*d)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in a..(r₀-M*d),
      ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let c := r₀-M*d
  have hc : c < r₀ := by dsimp only [c] <;> nlinarith
  have ha0 : 0<a := by linarith
  have hF (t : ℝ) (ht : t ∈ Icc a c) :
      homogeneousSpectralLocalizationFrequency h b eta omega t<0 := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      (ha0.trans_le ht.1) hr₀ (ht.2.trans_lt hc)
    simpa only [hz] using hh
  have hb := spectralLiouville_residual_integral_le (-1) h b eta omega gamma a c
    (by norm_num) ha0 hac (fun t ht => by simpa only [neg_one_mul] using neg_pos.2 (hF t ht))
  have he : (∫ t in a..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega t|)^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega t|)^3))=
      ∫ t in a..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt (-homogeneousSpectralLocalizationFrequency h b eta omega t))^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt (-homogeneousSpectralLocalizationFrequency h b eta omega t))^3) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htc : t ∈ Icc a c := by simpa only [uIcc_of_le (show a ≤ c from hac)] using ht
    dsimp only
    rw [abs_of_neg (hF t htc)]
  rw [he] at hb
  exact hb.trans (spectralTurning_negative_scaled_integral h b eta omega r₀ d M a
    heta hr₀ hd hM ha hac hz hscale)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningDerivativeSmall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The cutoff M ≥ 32 makes the momentum derivative small on both near-turning
outer intervals. No solution estimate is assumed. -/

namespace DefocusingNLS

theorem spectralWKB_scaled_slope_small (d M p g : ℝ)
    (hd : 0<d) (hp : 0<p) (hg : 0≤g) (hM : 32≤M)
    (hscale : g*d^3=1) (hlow : (g/8)*(M*d)≤p^2) :
    8*g≤p^3 := by
  have hm := mul_le_mul_of_nonneg_left hM (show 0≤g*d/8 by positivity)
  have hl : 4*g*d≤p^2 := by nlinarith
  have hpd2 : 4≤(p*d)^2 := by
    have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg d)
    calc
      _ = 4*(g*d^3) := by rw [hscale]; norm_num
      _ ≤ p^2*d^2 := by nlinarith [hh]
      _ = (p*d)^2 := (mul_pow p d 2).symm
  have hpd : 2≤p*d := by nlinarith [mul_pos hp hd]
  have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) hpd 3
  calc
    _ ≤ g*(p*d)^3 := by nlinarith [mul_le_mul_of_nonneg_left hcube hg]
    _ = p^3*(g*d^3) := by ring
    _ = p^3 := by rw [hscale,mul_one]

theorem spectralTurning_near_derivative_small
    (sign h b eta omega gamma r₀ d M r : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 32≤M)
    (hr : r₀/2 ≤ r) (hr' : r≤2*r₀) (hdist : M*d≤|r-r₀|)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    |spectralLiouvilleSlope eta r|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma r‖^3 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let g := spectralLiouvilleSlope eta r₀
  let p := ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖
  have hrp : 0 < r := by linarith
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hMd : 0<M*d := mul_pos (by linarith) hd
  have hlowF : (g/8)*(M*d)≤|F| := by
    rcases le_total r₀ r with hrr | hrr
    · have hh := (spectralTurningFrequency_growth h b eta omega r₀ r heta hr₀ hrr hr' hz).1
      have hdist' : M*d ≤ r-r₀ := by simpa only [abs_of_nonneg (sub_nonneg.2 hrr)] using hdist
      exact (mul_le_mul_of_nonneg_left hdist' (by positivity)).trans (hh.trans (le_abs_self _))
    · have hh := (spectralTurning_forbidden_growth h b eta omega r₀ r heta hr₀ hr hrr hz).1
      have hdist' : M*d ≤ r₀-r := by
        have he : |r-r₀|=r₀-r := by rw [abs_of_nonpos (sub_nonpos.2 hrr)]; ring
        simpa only [he] using hdist
      exact (mul_le_mul_of_nonneg_left hdist' (by positivity)).trans (hh.trans (neg_le_abs _))
  have hn : p^2=‖spectralWKBSquaredMomentum sign F gamma‖ := spectralComplexSqrt_norm_sq _
  have hlow : (g/8)*(M*d)≤p^2 := hlowF.trans (by
    rw [hn]
    exact spectralWKBSquaredMomentum_norm_lower sign F gamma hs)
  have hp : 0<p := by
    have hpos : 0<(g/8)*(M*d) := mul_pos (div_pos hg (by norm_num)) hMd
    have hn0 : 0≤p := norm_nonneg _
    nlinarith
  have hsmall := spectralWKB_scaled_slope_small d M p g hd hp hg.le hM hscale hlow
  have hgr : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hnear := (spectralLiouvilleSlope_near eta r₀ r heta hr₀ hr hr').2
  rw [abs_of_nonneg hgr]
  exact hnear.trans (hsmall.trans (by nlinarith [pow_nonneg hp.le 3]))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningScaleLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Airy length tends to zero as the actual turning radius escapes.
This follows directly from its defining equation, without an assumed scale limit. -/

open Filter Set Topology
namespace DefocusingNLS

theorem spectralTurningScale_cubic (eta r₀ d : ℝ) (hr₀ : 0 < r₀)
    (hd : 0≤d) (heta : 0≤eta)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) : r₀*d^3≤8 := by
  have hn : 0≤(2*(eta+99/4)/r₀^3)*d^3 := by positivity
  nlinarith

theorem spectralTurningScale_lt (eta r₀ d eps : ℝ) (hr₀ : 0 < r₀)
    (hd : 0≤d) (heta : 0≤eta) (heps : 0<eps) (hlarge : 8/eps^3 < r₀)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) : d<eps := by
  have hc := spectralTurningScale_cubic eta r₀ d hr₀ hd heta hscale
  have hl : 8 < r₀*eps^3 := (div_lt_iff₀ (pow_pos heps 3)).mp hlarge
  by_contra hn
  have hp := pow_le_pow_left₀ heps.le (le_of_not_gt hn) 3
  have hm := mul_le_mul_of_nonneg_left hp hr₀.le
  linarith

theorem spectralTurningScale_tendsto (eta r₀ d : ℕ → ℝ)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0≤d n ∧ 0≤eta n ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3=1) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro eps heps
  filter_upwards [hdata,hr₀.eventually (eventually_gt_atTop (8/eps^3))] with n hn hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn.2.1]
  exact spectralTurningScale_lt (eta n) (r₀ n) (d n) eps hn.1 hn.2.1 hn.2.2.1 heps hl hn.2.2.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outer residual vanishes in the order of choices used at the turn:
first the fixed cutoff grows, then the physical turning radius escapes. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurningOuterError_tendsto (M : ℝ) (r₀ d : ℕ → ℝ)
    (hr₀ : Tendsto r₀ atTop atTop) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => spectralTurningOuterError M (r₀ n) (d n)) atTop
      (𝓝 (spectralTurningCutoffError M)) := by
  have hi := tendsto_inv_atTop_zero.comp hr₀
  have hnear := (hd.mul hi).const_mul (3/Real.sqrt (M/8))
  have hfar := (hi.pow 2).const_mul (8 : ℝ)
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => spectralTurningCutoffError M)
    atTop (𝓝 (spectralTurningCutoffError M))).add (hnear.add hfar)
  convert hlim using 1
  · funext n
    dsimp only [spectralTurningOuterError,Function.comp_def]
    ring
  · simp only [mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFarGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! On the far oscillatory side, the potential dominates its radial derivative. -/

namespace DefocusingNLS

theorem spectralTurning_far_geometry (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 2*r₀ ≤ r)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    r^2/32≤homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    spectralLiouvilleSlope eta r≤
      4*homogeneousSpectralLocalizationFrequency h b eta omega r/r := by
  have hrp : 0 < r := by linarith
  have hr2 : 0 < r^2 := sq_pos_of_pos hrp
  have hr02 : 0 < r₀^2 := sq_pos_of_pos hr₀
  have hsq : 4*r₀^2 ≤ r^2 := by nlinarith
  let L := eta+99/4
  have hL : 0≤L := by dsimp only [L] <;> positivity
  have hdiv : 4*L/r^2≤L/r₀^2 := by
    apply (div_le_div_iff₀ hr2 hr02).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hL]
  have hdiv' : 4*(L/r^2)≤L/r₀^2 := by simpa only [mul_div_assoc] using hdiv
  have hterm : 0≤L/r^2 := div_nonneg hL hr2.le
  have he : homogeneousSpectralLocalizationFrequency h b eta omega r=
      r^2/16-r₀^2/16+L/r₀^2-L/r^2 := by
    rw [spectralTurningFrequency_identity h b eta omega r₀ r hr₀.ne' hrp.ne' hz]
    dsimp only [L]
    field_simp
    ring
  constructor
  · rw [he]
    linarith only [hsq,hdiv',hterm,hr02]
  · apply (le_div_iff₀ hrp).mpr
    have hg : spectralLiouvilleSlope eta r*r=r^2/8+2*L/r^2 := by
      dsimp only [spectralLiouvilleSlope,L]
      field_simp [hrp.ne']
    rw [hg,he]
    simp only [mul_div_assoc]
    linarith only [hsq,hdiv',hterm,hr02]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFarBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Radial symbol bounds imply an integrable inverse-cubic residual. -/

namespace DefocusingNLS

theorem spectralWKB_radial_bound (r p g e : ℝ) (hr : 0 < r) (hp : 0<p)
    (hg : 0≤g) (hgp : g≤4*p^2/r) (he : |e|≤(3/r)*g) :
    (5/16 : ℝ)*g^2/p^5+|e|/(4*p^3)≤8/(r^2*p) := by
  have hge : |e|≤(3/r)*(4*p^2/r) :=
    he.trans (mul_le_mul_of_nonneg_left hgp (by positivity))
  have hsq := pow_le_pow_left₀ hg hgp 2
  calc
    _ ≤ (5/16 : ℝ)*(4*p^2/r)^2/p^5+((3/r)*(4*p^2/r))/(4*p^3) := by
      exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (by positivity))
        (div_le_div_of_nonneg_right hge (by positivity))
    _ = 8/(r^2*p) := by field_simp [hr.ne',hp.ne'] <;> ring

theorem spectralWKB_far_bound (r p g e : ℝ) (hr : 0 < r) (hp : 0<p)
    (hpr : r/8≤p) (hg : 0≤g) (hgp : g≤4*p^2/r) (he : |e|≤(3/r)*g) :
    (5/16 : ℝ)*g^2/p^5+|e|/(4*p^3)≤64/r^3 := by
  calc
    _ ≤ 8/(r^2*p) := spectralWKB_radial_bound r p g e hr hp hg hgp he
    _ ≤ 8/(r^2*(r/8)) := by gcongr
    _ = 64/r^3 := by field_simp [hr.ne',hp.ne'] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFarIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex WKB residual is integrable past twice the turning radius. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_far_residual (h b eta omega gamma r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 2*r₀ ≤ r)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    ‖spectralLiouvilleResidual 1 h b eta omega gamma r‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖≤64/r^3 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let p := Real.sqrt F
  have hrp : 0 < r := by linarith
  obtain ⟨hFlo,hFg⟩ := spectralTurning_far_geometry h b eta omega r₀ r heta hr₀ hr hz
  have hF : 0<F := lt_of_lt_of_le (by positivity : 0 < r^2/32) hFlo
  have hp : 0<p := Real.sqrt_pos.2 hF
  have hpsq : p^2=F := Real.sq_sqrt hF.le
  have hpr : r/8≤p := by nlinarith
  have hg : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hgp : spectralLiouvilleSlope eta r≤4*p^2/r := by simpa only [hpsq] using hFg
  have hbound := spectralLiouville_weighted_residual_le 1 h b eta omega gamma r
    (by norm_num) hF.ne'
  have hFt : 0<homogeneousSpectralLocalizationFrequency h b eta omega r := hF
  rw [abs_of_pos hFt] at hbound
  exact hbound.trans (spectralWKB_far_bound r p (spectralLiouvilleSlope eta r)
    (spectralLiouvilleSecond eta r) hrp hp hpr hg hgp
    (spectralLiouvilleSecond_relative eta r heta hrp))

theorem spectralTurning_far_integral (h b eta omega gamma r₀ a c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (ha : 2*r₀≤a) (hac : a ≤ c)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (∫ t in a..c, ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖)≤32/a^2 := by
  have ha0 : 0<a := by linarith
  have hF (t : ℝ) (ht : t ∈ Icc a c) :
      0<1*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hr : 2*r₀≤t := ha.trans ht.1
    have hFlo := (spectralTurning_far_geometry h b eta omega r₀ t heta hr₀ hr hz).1
    have ht0 : 0<t := ha0.trans_le ht.1
    have hh : 0<t^2/32 := by positivity
    simpa only [one_mul] using hh.trans_le hFlo
  exact spectral_inverse_cube_bound a c ha0 hac _
    (spectralLiouvilleResidual_continuousOn 1 h b eta omega gamma a c
      (by norm_num) ha0 hF).2
    (fun t ht => spectralTurning_far_residual h b eta omega gamma r₀ t heta hr₀
      (ha.trans ht.1) hz)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRemoteScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The frequency at twice the turning radius controls the remote scale chosen
in the paper, uniformly in angular degree and imaginary spectral parameter. -/

namespace DefocusingNLS

theorem spectralTurning_remote_scale (ell : ℕ) (h b omega r₀ : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 0 < r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b
      ((ell : ℝ)*(ell+10)) omega r₀=0) :
    max ((ell : ℝ)+1) omega≤
      4*homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega (2*r₀) := by
  let L : ℝ := (ell : ℝ)*(ell+10)+99/4
  let A := r₀^2/16
  let H := L/r₀^2
  let K := A+H
  have hell : 0≤(ell : ℝ) := Nat.cast_nonneg ell
  have hL : 99/4≤L := by dsimp only [L] <;> nlinarith
  have hA : 0≤A := by dsimp only [A] <;> positivity
  have hH : 0≤H := by dsimp only [H] <;> positivity
  have hK : 0≤K := add_nonneg hA hH
  have hprod : A*H=L/16 := by dsimp only [A,H]; field_simp [hr₀.ne']
  have hK2 : L≤4*K^2 := by
    dsimp only [K]
    nlinarith [sq_nonneg (A-H)]
  have hK1 : 1≤K := by nlinarith
  have hLell : ((ell : ℝ)+1)^2≤L := by dsimp only [L] <;> nlinarith
  have hellK : (ell : ℝ)+1≤2*K := by nlinarith
  have hroot : A-H=h*omega-b := by
    dsimp only [A,H,L,homogeneousSpectralLocalizationFrequency] at *
    linarith only [hz]
  have homega : omega≤K+1 := by
    rcases sq_eq_one_iff.mp hh with he | he
    · rw [he,one_mul] at hroot
      dsimp only [K]
      linarith
    · rw [he,neg_one_mul] at hroot
      dsimp only [K]
      linarith
  have hSK : max ((ell : ℝ)+1) omega≤2*K := max_le hellK (by linarith)
  have hF : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega (2*r₀)=
      3*A+(3/4)*H := by
    rw [spectralTurningFrequency_identity h b ((ell : ℝ)*(ell+10)) omega r₀ (2*r₀)
      hr₀.ne' (mul_ne_zero (by norm_num) hr₀.ne') hz]
    dsimp only [A,H,L]
    field_simp
    ring
  rw [hF]
  dsimp only [K] at hSK
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPhaseLowerBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A positive lower bound for momentum controls its phase integral. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_phase_of_lower (a b L : ℝ) (hab : a≤b) (hL : 0<L)
    (p : ℝ → ℝ) (hp : ContinuousOn p (Icc a b))
    (hbound : ∀ t ∈ Icc a b, L≤p t) :
    (∫ t in a..b, 1/p t)≤(b-a)/L := by
  have hp0 (t : ℝ) (ht : t ∈ Icc a b) : 0<p t := hL.trans_le (hbound t ht)
  have hi : IntervalIntegrable (fun t => 1/p t) volume a b :=
    (continuousOn_const.div hp (fun t ht => (hp0 t ht).ne')).intervalIntegrable_of_Icc hab
  calc
    _ ≤ ∫ _ in a..b, 1/L := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      (fun t ht => by gcongr; exact hbound t ht)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFarPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform phase integrals on both far intervals. The oscillatory bound uses
exactly the remote scale 16 sqrt(max(ell+1,omega)) chosen in the paper. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_positive_far_phase (ell : ℕ) (h b omega r₀ E : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 0 < r₀) (hE : 2*r₀≤E)
    (hscale : E^2=256*max ((ell : ℝ)+1) omega)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀=0) :
    (∫ t in (2*r₀)..E, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega t))≤32 := by
  let F := homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega
  let L := Real.sqrt (F (2*r₀))
  have heta : 0≤(ell : ℝ)*(ell+10) := by positivity
  have hFpos : 0<F (2*r₀) := by
    have hd := homogeneousSpectralLocalizationFrequency_strictMono h b _ omega heta
      hr₀ (show 0<2*r₀ by positivity) (show r₀<2*r₀ by linarith)
    simpa only [hz] using hd
  have hL : 0<L := Real.sqrt_pos.2 hFpos
  have hL2 : L^2=F (2*r₀) := Real.sq_sqrt hFpos.le
  have hS := spectralTurning_remote_scale ell h b omega r₀ hh hb hb1 hr₀ hz
  have hEr : E≤32*L := by
    have hE0 : 0≤E := by linarith
    nlinarith
  have hp : ContinuousOn (fun t => Real.sqrt (F t)) (Icc (2*r₀) E) := by
    apply Real.continuous_sqrt.comp_continuousOn
    intro t ht
    exact (homogeneousSpectralLocalizationFrequency_hasDerivAt h b _ omega t
      (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc (2*r₀) E) : L≤Real.sqrt (F t) := by
    apply Real.sqrt_le_sqrt
    exact (homogeneousSpectralLocalizationFrequency_strictMono h b _ omega heta).monotoneOn
      (by change 0<2*r₀; positivity) (by change 0<t; linarith [ht.1]) ht.1
  have hi := spectralWKB_phase_of_lower (2*r₀) E L hE hL _ hp hbound
  calc
    _ ≤ (E-2*r₀)/L := hi
    _ ≤ E/L := (div_le_div_iff_of_pos_right hL).2 (by linarith)
    _ ≤ 32 := (div_le_iff₀ hL).2 (by nlinarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningForbiddenFarIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The far forbidden residual is small uniformly down to a fixed positive radius. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_forbidden_far_residual (h b eta omega gamma r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 0 < r) (hrr : r ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    ‖spectralLiouvilleResidual (-1) h b eta omega gamma r‖/
      ‖spectralLiouvilleMomentum (-1) h b eta omega gamma r‖≤64/(r₀*r^2) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let p := Real.sqrt (-F)
  obtain ⟨hFlo,hFg⟩ := spectralTurning_forbidden_far h b eta omega r₀ r heta hr₀ hr hrr hz
  have hF : F<0 := by
    have hh : 0 < r₀^2/32 := by positivity
    change r₀^2/32≤-F at hFlo
    linarith
  have hp : 0<p := Real.sqrt_pos.2 (neg_pos.2 hF)
  have hpsq : p^2=-F := Real.sq_sqrt (neg_pos.2 hF).le
  have hpr : r₀/8≤p := by nlinarith
  have hg : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hgp : spectralLiouvilleSlope eta r≤4*p^2/r := by simpa only [hpsq] using hFg
  have hbound := spectralLiouville_weighted_residual_le (-1) h b eta omega gamma r
    (by norm_num) hF.ne
  have hFt : homogeneousSpectralLocalizationFrequency h b eta omega r<0 := hF
  rw [abs_of_neg hFt] at hbound
  calc
    _ ≤ (5/16 : ℝ)*(spectralLiouvilleSlope eta r)^2/p^5+
        |spectralLiouvilleSecond eta r|/(4*p^3) := hbound
    _ ≤ 8/(r^2*p) := spectralWKB_radial_bound r p (spectralLiouvilleSlope eta r)
      (spectralLiouvilleSecond eta r) hr hp hg hgp
      (spectralLiouvilleSecond_relative eta r heta hr)
    _ ≤ 8/(r^2*(r₀/8)) := by gcongr
    _ = 64/(r₀*r^2) := by field_simp <;> ring

theorem spectralTurning_forbidden_far_integral (h b eta omega gamma r₀ a c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (ha : 0<a) (hac : a ≤ c) (hc : c ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (∫ t in a..c, ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)≤64/(r₀*a) := by
  have hF (t : ℝ) (ht : t ∈ Icc a c) :
      0<(-1)*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hb := (spectralTurning_forbidden_far h b eta omega r₀ t heta hr₀
      (ha.trans_le ht.1) (ht.2.trans hc) hz).1
    have hh : 0 < r₀^2/32 := by positivity
    linarith
  have hcont := (spectralLiouvilleResidual_continuousOn (-1) h b eta omega gamma a c
    (by norm_num) ha hF).2
  have hpow : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Icc a c) :=
    (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')
  have hint : (∫ t in a..c, ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)≤
      ∫ t in a..c, (64/r₀)*(t^2)⁻¹ := by
    apply intervalIntegral.integral_mono_on hac (hcont.intervalIntegrable_of_Icc hac)
      ((continuousOn_const.mul hpow).intervalIntegrable_of_Icc hac)
    intro t ht
    have hb := spectralTurning_forbidden_far_residual h b eta omega gamma r₀ t heta hr₀
      (ha.trans_le ht.1) (ht.2.trans hc) hz
    convert hb using 1
    all_goals try with_reducible_and_instances rfl
    change (64/r₀)*(t^2)⁻¹=64/(r₀*t^2)
    ring
  rw [intervalIntegral.integral_const_mul] at hint
  calc
    _ ≤ (64/r₀)*(∫ t in a..c, (t^2)⁻¹) := hint
    _ ≤ (64/r₀)*a⁻¹ := mul_le_mul_of_nonneg_left
      (spectral_inverse_square_integral_le a c ha hac) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRegularizedWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous positive frequency weight agrees with the WKB weight away
from the turn and remains nondegenerate on the scaled central interval. -/

open Set
namespace DefocusingNLS

theorem spectralComplexSqrt_norm (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  have hs := spectralComplexSqrt_norm_sq z
  have hr := Real.sq_sqrt (norm_nonneg z)
  nlinarith [norm_nonneg (Complex.sqrt z),Real.sqrt_nonneg ‖z‖]

theorem spectralTurningRegularizedWeight_pos (h b eta omega gamma d r : ℝ) (hd : 0 < d) :
    0 < spectralTurningRegularizedWeight h b eta omega gamma d r :=
  lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr hd)) (le_max_left _ _)

theorem spectralTurningRegularizedWeight_continuousOn (h b eta omega gamma d : ℝ) :
    ContinuousOn (spectralTurningRegularizedWeight h b eta omega gamma d) (Ioi 0) := by
  have hF : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Ioi 0) :=
    fun r hr => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega r hr).continuousAt.continuousWithinAt
  exact continuousOn_const.sup (Real.continuous_sqrt.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hF).add continuousOn_const).norm))

theorem spectralTurningRegularizedWeight_eq_wkb (h b eta omega gamma d r : ℝ)
    (hweight : (Real.sqrt d)⁻¹ ≤
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖) :
    spectralTurningRegularizedWeight h b eta omega gamma d r =
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
  have he : Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ =
      Real.sqrt (Real.sqrt ‖(homogeneousSpectralLocalizationFrequency h b eta omega r : ℂ)+
        Complex.I*(gamma : ℂ)‖) := by
    simp only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
      one_mul,spectralComplexSqrt_norm]
  rw [he] at hweight ⊢
  exact max_eq_right hweight

theorem spectralTurningRegularizedWeight_scaled (h b eta omega gamma r₀ d xi : ℝ) (hd : 0 < d) :
    Real.sqrt d*spectralTurningRegularizedWeight h b eta omega gamma d (r₀+d*xi) =
      max 1 (Real.sqrt (Real.sqrt ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi‖)) := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rw [spectralTurningRegularizedWeight,mul_max_of_nonneg _ _ hs.le,mul_inv_cancel₀ hs.ne']
  congr 1
  simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
    one_mul,spectralComplexSqrt_norm] using
    spectralTurning_scaled_weight h b eta omega gamma r₀ d xi hd.le


theorem spectralTurningRegularizedWeight_eq_of_frequency
    (h b eta omega gamma d r : ℝ) (hd : 0 < d)
    (hlarge : 1 ≤ d^2*|homogeneousSpectralLocalizationFrequency h b eta omega r|) :
    spectralTurningRegularizedWeight h b eta omega gamma d r =
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
  let z : ℂ := (homogeneousSpectralLocalizationFrequency h b eta omega r : ℂ)+Complex.I*(gamma : ℂ)
  have hz : |homogeneousSpectralLocalizationFrequency h b eta omega r| ≤ ‖z‖ := by
    simpa only [z,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul] using
      spectralWKBSquaredMomentum_norm_lower 1 (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma (by norm_num)
  have hn : 1 ≤ ‖(d : ℂ)^2*z‖ := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact hlarge.trans (mul_le_mul_of_nonneg_left hz (sq_nonneg d))
  have hs : 1 ≤ Real.sqrt d*Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
    have he := spectralComplexSqrt_scaled_weight d hd.le z
    have hroot := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hn)
    simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,z,← he] using hroot
  apply spectralTurningRegularizedWeight_eq_wkb
  exact (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hd)).mpr (by simpa only [mul_comm] using hs)


theorem spectralTurningRegularizedWeight_scaled_bounds (h b eta omega gamma r₀ d xi M : ℝ)
    (hd : 0 < d) (hM : 0 ≤ M)
    (hcoef : ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi‖ ≤ M+1) :
    1 ≤ Real.sqrt d*spectralTurningRegularizedWeight h b eta omega gamma d (r₀+d*xi) ∧
      Real.sqrt d*spectralTurningRegularizedWeight h b eta omega gamma d (r₀+d*xi) ≤ M+3 := by
  rw [spectralTurningRegularizedWeight_scaled h b eta omega gamma r₀ d xi hd]
  refine ⟨le_max_left _ _,max_le (by linarith) ?_⟩
  have hsqrt (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ x+1 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg x]
  exact (hsqrt _ (Real.sqrt_nonneg _)).trans
    ((add_le_add (hsqrt _ (norm_nonneg _)) (le_refl (1 : ℝ))).trans (by linarith))


theorem spectralLiouville_weight_sign (sign h b eta omega gamma r : ℝ) (hs : sign^2 = 1) :
    Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖ =
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
  have habs : |sign| = 1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  simp only [spectralLiouvilleMomentum,spectralComplexSqrt_norm,spectralWKBSquaredMomentum,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,habs,Complex.ofReal_one,one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence to the Airy coefficient on each fixed rescaled interval.
The scale limit is derived from the turning-point normalization. -/

open Filter Set Topology
namespace DefocusingNLS

theorem spectralTurningCoefficient_uniform_limit
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (M G : ℝ) (hM : 0≤M)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0≤d n ∧ 0≤eta n ∧ |gamma n|≤G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n)=0 ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3=1) :
    TendstoUniformlyOn
      (fun n xi => spectralTurningCoefficient h (b n) (eta n) (omega n) (gamma n) (r₀ n) (d n) xi)
      (fun xi => (xi : ℂ)) atTop (Icc (-M) M) := by
  have hd : Tendsto d atTop (𝓝 0) := spectralTurningScale_tendsto eta r₀ d hr₀
    (hdata.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.2⟩))
  have hrate : Tendsto (fun n => (17/2 : ℝ)*M^2*d n+G*(d n)^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : 2≠0),add_zero] using
      (hd.const_mul ((17/2 : ℝ)*M^2)).add ((hd.pow 2).const_mul G)
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  filter_upwards [hdata,hr₀.eventually (eventually_ge_atTop (max 1 (2*M))),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    hrate.eventually (gt_mem_nhds heps)] with n hn hr hd1 hsmall xi hxi
  have hr1 : 1 ≤ r₀ n := (le_max_left _ _).trans hr
  have hrM : 2*M ≤ r₀ n := (le_max_right _ _).trans hr
  have hxiM : |xi|≤M := abs_le.mpr hxi
  have hdM : d n*M ≤ r₀ n/2 := by nlinarith
  have hb := spectralTurningCoefficient_bound h (b n) (eta n) (omega n) (gamma n) (r₀ n) (d n) M xi
    hn.1 hn.2.1 hn.2.2.1 hM hxiM hdM hn.2.2.2.2.1 hn.2.2.2.2.2
  have hA : 0≤(17/2 : ℝ)*M^2*d n :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M)) hn.2.1
  have hdiv : (17/2 : ℝ)*M^2*d n/r₀ n≤(17/2 : ℝ)*M^2*d n :=
    (div_le_iff₀ hn.1).mpr (by nlinarith)
  have hg := mul_le_mul_of_nonneg_right hn.2.2.2.1 (sq_nonneg (d n))
  rw [dist_comm,dist_eq_norm]
  exact (hb.trans (add_le_add hdiv hg)).trans_lt hsmall

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRegularizedTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual Cauchy equation has a uniform transfer estimate between any
two central points in the same continuous regularized frequency norm. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_regularized_central_transfer
    (h b eta omega gamma r₀ d M : ℝ) (hd : 0 < d) (hM : 0 ≤ M)
    (hcoef : ∀ xi ∈ Icc (-M) M,
      ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi‖ ≤ M+1)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc (r₀-d*M) (r₀+d*M)))
    (hD : ∀ t ∈ Icc (r₀-d*M) (r₀+d*M), HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t)
    (xi zeta : ℝ) (hxi : xi ∈ Icc (-M) M) (hzeta : zeta ∈ Icc (-M) M) (hxz : xi ≤ zeta) :
    let k := spectralTurningRegularizedWeight h b eta omega gamma d
    let C := (M+3+(1 : ℝ)⁻¹)*max (1 : ℝ)⁻¹ (M+3)*Real.exp ((1+(M+1))*(M-(-M)))
    spectralShellNorm (k (r₀+d*zeta)) (q (r₀+d*zeta)) ≤
      C*spectralShellNorm (k (r₀+d*xi)) (q (r₀+d*xi)) ∧
    spectralShellNorm (k (r₀+d*xi)) (q (r₀+d*xi)) ≤
      C*spectralShellNorm (k (r₀+d*zeta)) (q (r₀+d*zeta)) := by
  let s := Real.sqrt d
  let k := spectralTurningRegularizedWeight h b eta omega gamma d
  let K := fun t => s*k (r₀+d*t)
  let Q := spectralTurningState r₀ d s q
  let V := spectralTurningCoefficient h b eta omega gamma r₀ d
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hs2 : s^2 = d := Real.sq_sqrt hd.le
  have hmem (t : ℝ) (ht : t ∈ Icc (-M) M) : r₀+d*t ∈ Icc (r₀-d*M) (r₀+d*M) := by
    constructor <;> nlinarith [ht.1,ht.2]
  have hQc : ContinuousOn Q (Icc (-M) M) :=
    ((hq.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmem).fst.div_const _).prodMk
      (continuousOn_const.mul (hq.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmem).snd)
  have hQD (t : ℝ) (ht : t ∈ Icc (-M) M) : HasDerivAt Q (spectralScalarField (V t) (Q t)) t := by
    simpa only [Q,V,spectralTurningCoefficient,Complex.ofReal_pow] using
      spectralTurningState_hasDerivAt r₀ d s t hs.ne' hs2 q _ (hD _ (hmem t ht))
  have hK (t : ℝ) (ht : t ∈ Icc (-M) M) : 1 ≤ K t ∧ K t ≤ M+3 :=
    spectralTurningRegularizedWeight_scaled_bounds h b eta omega gamma r₀ d t M hd hM (hcoef t ht)
  have hb := spectralScalar_interval_shell_subinterval (-M) M (M+1) 1 (M+3)
    (by linarith) (by positivity) (by norm_num) V K Q hQc hQD hcoef hK xi zeta hxi hzeta hxz
  have hnorm (t : ℝ) : spectralShellNorm (K t) (Q t) = spectralShellNorm (k (r₀+d*t)) (q (r₀+d*t)) :=
    spectralTurningState_shell_norm r₀ d s t (k (r₀+d*t)) hs
      (spectralTurningRegularizedWeight_pos h b eta omega gamma d _ hd) q
  simpa only [hnorm] using hb


theorem spectralTurning_regularized_physical_transfer
    (h b eta omega gamma r₀ d M : ℝ) (hd : 0 < d) (hM : 0 ≤ M)
    (hcoef : ∀ xi ∈ Icc (-M) M,
      ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi‖ ≤ M+1)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc (r₀-d*M) (r₀+d*M)))
    (hD : ∀ t ∈ Icc (r₀-d*M) (r₀+d*M), HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t)
    (r t : ℝ) (hr : r ∈ Icc (r₀-d*M) (r₀+d*M))
    (ht : t ∈ Icc (r₀-d*M) (r₀+d*M)) (hrt : r ≤ t) :
    let k := spectralTurningRegularizedWeight h b eta omega gamma d
    let C := (M+3+(1 : ℝ)⁻¹)*max (1 : ℝ)⁻¹ (M+3)*Real.exp ((1+(M+1))*(M-(-M)))
    spectralShellNorm (k t) (q t) ≤ C*spectralShellNorm (k r) (q r) ∧
    spectralShellNorm (k r) (q r) ≤ C*spectralShellNorm (k t) (q t) := by
  let xi := (r-r₀)/d
  let zeta := (t-r₀)/d
  have hxi : xi ∈ Icc (-M) M := by
    constructor
    · apply (le_div_iff₀ hd).mpr
      linarith [hr.1]
    · apply (div_le_iff₀ hd).mpr
      linarith [hr.2]
  have hzeta : zeta ∈ Icc (-M) M := by
    constructor
    · apply (le_div_iff₀ hd).mpr
      linarith [ht.1]
    · apply (div_le_iff₀ hd).mpr
      linarith [ht.2]
  have hxz : xi ≤ zeta := div_le_div_of_nonneg_right (sub_le_sub_right hrt r₀) hd.le
  have heR : r₀+d*xi = r := by dsimp only [xi]; field_simp <;> ring
  have heT : r₀+d*zeta = t := by dsimp only [zeta]; field_simp <;> ring
  simpa only [heR,heT] using spectralTurning_regularized_central_transfer
    h b eta omega gamma r₀ d M hd hM hcoef q hq hD xi zeta hxi hzeta hxz


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend the actual outgoing scalar Green kernel to both sides of the
turn, in the continuous regularized frequency norm. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_regularized_green_and_extension
    (h b eta omega gamma r₀ d M R E C P : ℝ)
    (hR : 0 < R) (hd : 0 < d) (hM : 0 ≤ M) (hC : 0 ≤ C) (hP : 1 ≤ P)
    (hRa : R < r₀-d*M) (hbE : r₀+d*M < E)
    (hcoef : ∀ xi ∈ Icc (-M) M,
      ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi‖ ≤ M+1)
    (hCbound : (M+3+(1 : ℝ)⁻¹)*max (1 : ℝ)⁻¹ (M+3)*
      Real.exp ((1+(M+1))*(M-(-M))) ≤ C)
    (hF : ∀ t ∈ Icc R (r₀-d*M),
      0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R (r₀-d*M), |spectralLiouvilleSlope eta t| ≤
      2*‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖^3)
    (hJ : (∫ t in R..(r₀-d*M), (25/4 : ℝ)*
      ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖) ≤ 2)
    (hweight : ∀ t ∈ Icc R (r₀-d*M),
      spectralTurningRegularizedWeight h b eta omega gamma d t =
        Real.sqrt ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)
    (hpos : ∀ q : ℝ → ℂ × ℂ, ContinuousOn q (Icc (r₀+d*M) E) →
      (∀ t ∈ Ioo (r₀+d*M) E, HasDerivAt q (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
          Complex.I*(gamma : ℂ)) (q t)) t) →
      ∀ t ∈ Icc (r₀+d*M) E,
        spectralShellNorm (spectralTurningRegularizedWeight h b eta omega gamma d t) (q t) ≤
          P*spectralShellNorm (spectralTurningRegularizedWeight h b eta omega gamma d (r₀+d*M))
            (q (r₀+d*M)))
    (U : ℝ → ℂ × ℂ) (hUc : ContinuousOn U (Icc R E))
    (hUD : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField
      ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (U t)) t)
    (hN : 0 < spectralShellNorm (spectralTurningRegularizedWeight h b eta omega gamma d (r₀-d*M))
      (U (r₀-d*M)))
    (hvalue : (1/16 : ℝ)*Real.exp ((∫ t in R..(r₀-d*M),
      spectralLiouvilleMomentum (-1) h b eta omega gamma t).re)*
        spectralShellNorm (spectralTurningRegularizedWeight h b eta omega gamma d (r₀-d*M))
          (U (r₀-d*M)) ≤ spectralTurningRegularizedWeight h b eta omega gamma d R*‖(U R).1‖) :
    let k := spectralTurningRegularizedWeight h b eta omega gamma d
    let A := (25/2 : ℝ)*Real.exp 2
    ∃ (Y : ℝ → ℂ × ℂ) (W : ℂ), Continuous Y ∧ Y R = (0,(k R : ℂ)) ∧
      (∀ t ∈ Icc R E, HasDerivAt Y (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
          Complex.I*(gamma : ℂ)) (Y t)) t) ∧
      W ≠ 0 ∧ (∀ t ∈ Icc R E, spectralScalarWronskian (Y t) (U t) = W) ∧
      (∀ r ∈ Icc R E, ∀ t ∈ Icc R E,
        spectralShellNorm (k r) (spectralScalarGreenState Y U W r t) ≤
          max A (C*A*P)*max A (C*P)/((1/16)*k t)) ∧
      ∀ z : ℂ, ∀ r ∈ Icc R E,
        spectralShellNorm (k r) ((z/(U R).1) • U r) ≤ (max A (C*P)/(1/16))*k R*‖z‖ := by
  let a := r₀-d*M
  let z := r₀+d*M
  let k := spectralTurningRegularizedWeight h b eta omega gamma d
  let V := fun t => (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)
  let H := fun r => (∫ t in r..a, spectralLiouvilleMomentum (-1) h b eta omega gamma t).re
  let A := (25/2 : ℝ)*Real.exp 2
  have haz : a ≤ z := by dsimp only [a,z] <;> nlinarith
  have hRE : R ≤ E := hRa.le.trans (haz.trans hbE.le)
  have hV : ContinuousOn V (Icc R E) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun t ht =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
        (hR.trans_le ht.1)).continuousAt.continuousWithinAt)).add continuousOn_const
  have hk (t : ℝ) (_ht : t ∈ Icc R E) : 0 < k t :=
    spectralTurningRegularizedWeight_pos h b eta omega gamma d t hd
  apply spectralScalar_three_region_green_and_extension R a z E A C P (1/16) hRa.le haz hbE.le
    (by dsimp only [A] <;> positivity) hC hP (by norm_num) V k H hV hk
    (spectralLiouville_action_antitone h b eta omega gamma R a hR hF)
    (by dsimp only [H]; simp only [intervalIntegral.integral_same,Complex.zero_re]) U hUc hUD hN hvalue
  · intro q hq hqD t ht
    have hsub : Icc R a ⊆ Icc R E := Icc_subset_Icc le_rfl (haz.trans hbE.le)
    have hb := spectralLiouville_forbidden_bounds h b eta omega gamma R a hR hRa.le hF hsmall
      q (hq.mono hsub) (fun s hs => hqD s ⟨hs.1,hs.2.trans_le (haz.trans hbE.le)⟩) t ht
    have he : Real.exp (∫ s in R..a, (25/4 : ℝ)*
        ‖spectralLiouvilleResidual (-1) h b eta omega gamma s‖/
          ‖spectralLiouvilleMomentum (-1) h b eta omega gamma s‖) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr hJ
    have hkt := hweight t ht
    have hkR := hweight R ⟨le_rfl,hRa.le⟩
    have hka := hweight a ⟨hRa.le,le_rfl⟩
    change k t = _ at hkt
    change k R = _ at hkR
    change k a = _ at hka
    dsimp only at hb
    rw [← hkt,← hkR,← hka] at hb
    have hNR := spectralShellNorm_nonneg (k R) (hk R ⟨le_rfl,hRE⟩).le (q R)
    have hNa := spectralShellNorm_nonneg (k a) (hk a ⟨hRa.le,haz.trans hbE.le⟩).le (q a)
    have he1 : (25/4 : ℝ)*Real.exp (∫ s in R..a, (25/4 : ℝ)*
        ‖spectralLiouvilleResidual (-1) h b eta omega gamma s‖/
          ‖spectralLiouvilleMomentum (-1) h b eta omega gamma s‖) ≤ A := by
      calc
        _ ≤ (25/4 : ℝ)*Real.exp 2 := mul_le_mul_of_nonneg_left he (by norm_num)
        _ ≤ A := by dsimp only [A] <;> nlinarith [Real.exp_pos (2 : ℝ)]
    have he2 : (25/2 : ℝ)*Real.exp (∫ s in R..a, (25/4 : ℝ)*
        ‖spectralLiouvilleResidual (-1) h b eta omega gamma s‖/
          ‖spectralLiouvilleMomentum (-1) h b eta omega gamma s‖) ≤ A :=
      mul_le_mul_of_nonneg_left he (by norm_num)
    constructor
    · exact hb.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he1 (Real.exp_pos (H R-H t)).le) hNR)
    · exact hb.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he2 (Real.exp_pos (H t)).le) hNa)
  · intro q hq hqD t ht
    have hsub : Icc a z ⊆ Icc R E := Icc_subset_Icc hRa.le hbE.le
    have hb := (spectralTurning_regularized_physical_transfer h b eta omega gamma r₀ d M
      hd hM hcoef q (hq.mono hsub)
      (fun s hs => hqD s ⟨hRa.trans_le hs.1,hs.2.trans_lt hbE⟩)
      a t ⟨le_rfl,haz⟩ ht ht.1).1
    exact hb.trans (mul_le_mul_of_nonneg_right hCbound (spectralShellNorm_nonneg _ (hk a ⟨hRa.le,haz.trans hbE.le⟩).le _))
  · intro q hq hqD t ht
    exact hpos q (hq.mono (Icc_subset_Icc (hRa.le.trans haz) le_rfl))
      (fun s hs => hqD s ⟨(hRa.le.trans haz).trans_lt hs.1,hs.2⟩) t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPotentialBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The frequency height on the fixed turning annulus is controlled by its
slope at the turning point. This bounds the near-turning phase integral. -/

namespace DefocusingNLS

theorem spectralTurning_potential_slope_bound (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) (hr' : r≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    |homogeneousSpectralLocalizationFrequency h b eta omega r|≤
      64*(spectralLiouvilleSlope eta r₀)^2 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let g := spectralLiouvilleSlope eta r₀
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hrp : 0 < r := by linarith
  have hbound : |F|≤8*g*r₀ := by
    rcases le_total r₀ r with hh | hh
    · obtain ⟨hl,hu⟩ := spectralTurningFrequency_growth h b eta omega r₀ r heta hr₀ hh hr' hz
      have hF : 0≤F := (mul_nonneg (div_nonneg hg.le (by norm_num)) (sub_nonneg.2 hh)).trans hl
      rw [abs_of_nonneg hF]
      exact hu.trans (mul_le_mul_of_nonneg_left (by linarith : r-r₀ ≤ r₀) (by positivity))
    · obtain ⟨hl,hu⟩ := spectralTurning_forbidden_growth h b eta omega r₀ r heta hr₀ hr hh hz
      have hF : F≤0 := by
        have hx : 0≤(g/8)*(r₀-r) := mul_nonneg (by positivity) (sub_nonneg.2 hh)
        linarith
      rw [abs_of_nonpos hF]
      exact hu.trans (mul_le_mul_of_nonneg_left (by linarith : r₀-r ≤ r₀) (by positivity))
  have hrg : r₀≤8*g := by
    have ht : 0≤2*(eta+99/4)/r₀^3 := by positivity
    dsimp only [g,spectralLiouvilleSlope]
    linarith
  exact hbound.trans (by nlinarith [mul_le_mul_of_nonneg_left hrg (show 0≤8*g by positivity)])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningNearPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform phase integral over either near-turning outer interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_near_phase (sign h b eta omega r₀ a c : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 0 < r₀)
    (ha : r₀/2≤a) (hac : a ≤ c) (hc : c≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hF : ∀ t ∈ Icc a c, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    (∫ t in a..c, 1/Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))≤256 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  let g := spectralLiouvilleSlope eta r₀
  let p := fun t => Real.sqrt (sign*F t)
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := by linarith [ht.1]
  have hD (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (ht0 t ht)
  have hFc : ContinuousOn F (Icc a c) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hp : ContinuousOn p (Icc a c) := Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hFc)
  have hp0 (t : ℝ) (ht : t ∈ Icc a c) : 0<p t := Real.sqrt_pos.2 (hF t ht)
  have hgc : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc a c) : p t≤8*g := by
    have hpot := spectralTurning_potential_slope_bound h b eta omega r₀ t heta hr₀
      (ha.trans ht.1) (ht.2.trans hc) hz
    have hsign : sign*F t≤|F t| := by
      rcases sq_eq_one_iff.mp hs with h | h
      · rw [h,one_mul]; exact le_abs_self _
      · rw [h,neg_one_mul]; exact neg_le_abs _
    have hp2 : (p t)^2=sign*F t := Real.sq_sqrt (hF t ht).le
    have hpn := (hp0 t ht).le
    nlinarith
  have hh := spectralWKB_phase_integral a c (g/8) (8*g) sign hac
    (div_pos hg (by norm_num)) hs p (spectralLiouvilleSlope eta) hp hgc hp0
    (fun t ht => (spectralLiouvilleSlope_near eta r₀ t heta hr₀
      (ha.trans ht.1) (ht.2.trans hc)).1)
    (hbound a ⟨le_rfl,hac⟩) (hbound c ⟨hac,le_rfl⟩)
    (fun t ht => ((hD t ⟨ht.1.le,ht.2.le⟩).const_mul sign).sqrt (hF t ⟨ht.1.le,ht.2.le⟩).ne')
  calc
    _ ≤ 4*(8*g)/(g/8) := hh
    _ = 256 := by field_simp [hg.ne'] <;> norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningNegativeErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Limit of the explicit forbidden-side residual bound, with the inner
radius fixed and the Airy cutoff chosen before the escaping sequence. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurningNegativeError_tendsto (M R : ℝ) (r₀ d : ℕ → ℝ)
    (hr₀ : Tendsto r₀ atTop atTop) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => spectralTurningNegativeError M R (r₀ n) (d n)) atTop
      (𝓝 (spectralTurningCutoffError M)) := by
  have hi := tendsto_inv_atTop_zero.comp hr₀
  have hnear := (hd.mul hi).const_mul (3/Real.sqrt (M/8))
  have hfar := hi.const_mul (64/R)
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => spectralTurningCutoffError M)
    atTop (𝓝 (spectralTurningCutoffError M))).add (hnear.add hfar)
  convert hlim using 1
  · funext n
    dsimp only [spectralTurningNegativeError,Function.comp_def]
    ring
  · simp only [mul_zero,add_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual momentum satisfies the WKB small-derivative condition throughout
both outer intervals, with explicit cutoffs on the radius and Airy scale. -/

namespace DefocusingNLS

theorem spectralWKB_radial_slope_small (r p g : ℝ) (hr : 0 < r)
    (hprod : 2 ≤ r*p) (hbound : g≤4*p^2/r) : g≤2*p^3 := by
  apply hbound.trans
  apply (div_le_iff₀ hr).mpr
  have hh := mul_le_mul_of_nonneg_left hprod (show 0≤2*p^2 by positivity)
  nlinarith

theorem spectralTurning_positive_derivative_small
    (sign h b eta omega gamma r₀ d M r : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 2 ≤ r₀) (hd : 0<d) (hM : 32≤M)
    (hr : r₀+M*d ≤ r)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    |spectralLiouvilleSlope eta r|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma r‖^3 := by
  have hr₀p : 0 < r₀ := by linarith
  have hMd : 0<M*d := mul_pos (by linarith) hd
  have hrr : r₀ < r := by linarith
  by_cases hnear : r≤2*r₀
  · apply spectralTurning_near_derivative_small sign h b eta omega gamma r₀ d M r
      hs heta hr₀p hd hM (by linarith) hnear _ hz hscale
    rw [abs_of_pos (sub_pos.2 hrr)]
    linarith
  · let F := homogeneousSpectralLocalizationFrequency h b eta omega r
    let p := ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖
    have hfar : 2*r₀ ≤ r := le_of_not_ge hnear
    have hrp : 0 < r := hr₀p.trans hrr
    obtain ⟨hFlo,hFg⟩ := spectralTurning_far_geometry h b eta omega r₀ r heta hr₀p hfar hz
    have hn : p^2=‖spectralWKBSquaredMomentum sign F gamma‖ := spectralComplexSqrt_norm_sq _
    have habs : |F|≤p^2 := by rw [hn]; exact spectralWKBSquaredMomentum_norm_lower sign F gamma hs
    have hFp : F≤p^2 := (le_abs_self F).trans habs
    have hp0 : 0≤p := norm_nonneg _
    have hpr : r/8≤p := by nlinarith
    have hprod : 2 ≤ r*p := by
      have hh := mul_le_mul_of_nonneg_left hpr hrp.le
      nlinarith
    have hgr : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
    rw [abs_of_nonneg hgr]
    exact spectralWKB_radial_slope_small r p _ hrp hprod
      (hFg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFp (by norm_num)) hrp.le))

theorem spectralTurning_negative_derivative_small
    (sign h b eta omega gamma r₀ d M R r : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 32≤M)
    (hR : 0<R) (hlarge : 16 ≤ r₀*R) (hRr : R ≤ r) (hr : r ≤ r₀-M*d)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    |spectralLiouvilleSlope eta r|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma r‖^3 := by
  have hMd : 0<M*d := mul_pos (by linarith) hd
  have hrr : r < r₀ := by linarith
  by_cases hnear : r₀/2 ≤ r
  · apply spectralTurning_near_derivative_small sign h b eta omega gamma r₀ d M r
      hs heta hr₀ hd hM hnear (by linarith) _ hz hscale
    rw [abs_of_neg (sub_neg.2 hrr)]
    linarith
  · let F := homogeneousSpectralLocalizationFrequency h b eta omega r
    let p := ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖
    have hfar : r ≤ r₀/2 := le_of_not_ge hnear
    have hrp : 0 < r := hR.trans_le hRr
    obtain ⟨hFlo,hFg⟩ := spectralTurning_forbidden_far h b eta omega r₀ r heta hr₀ hrp hfar hz
    have hn : p^2=‖spectralWKBSquaredMomentum sign F gamma‖ := spectralComplexSqrt_norm_sq _
    have habs : |F|≤p^2 := by rw [hn]; exact spectralWKBSquaredMomentum_norm_lower sign F gamma hs
    have hFp : -F≤p^2 := (neg_le_abs F).trans habs
    have hp0 : 0≤p := norm_nonneg _
    have hpr : r₀/8≤p := by nlinarith
    have hprod : 2 ≤ r*p := by
      have hh := mul_le_mul_of_nonneg_left hpr hrp.le
      have hhR := mul_le_mul_of_nonneg_left hRr hr₀.le
      nlinarith
    have hgr : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
    rw [abs_of_nonneg hgr]
    exact spectralWKB_radial_slope_small r p _ hrp hprod
      (hFg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFp (by norm_num)) hrp.le))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform real phase integrals on the complete outer intervals. -/

open Set MeasureTheory
namespace DefocusingNLS

private theorem phase_continuous (sign h b eta omega a c : ℝ) (ha : 0<a)
    (hF : ∀ t ∈ Icc a c, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ContinuousOn (fun t => 1/Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))
      (Icc a c) := by
  have hFc : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc a c) :=
    fun t ht => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  exact continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hFc))
    (fun t ht => (Real.sqrt_pos.2 (hF t ht)).ne')

theorem spectralTurning_positive_outer_phase (ell : ℕ) (h b omega r₀ d M E : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (hMd : M*d ≤ r₀) (hE : 2*r₀≤E) (hscale : E^2=256*max ((ell : ℝ)+1) omega)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀=0) :
    (∫ t in (r₀+M*d)..E, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega t))≤288 := by
  let eta : ℝ := (ell : ℝ)*(ell+10)
  let a := r₀+M*d
  let f := fun t => 1/Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t)
  have heta : 0≤eta := by dsimp only [eta] <;> positivity
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have ha0 : 0<a := hr₀.trans ha
  have hac : a≤2*r₀ := by dsimp only [a] <;> linarith
  have hF (t : ℝ) (ht : t ∈ Icc a E) :
      0<homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hp := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀ (ha0.trans_le ht.1) (ha.trans_le ht.1)
    simpa only [eta,hz] using hp
  have hf : ContinuousOn f (Icc a E) := by
    simpa only [one_mul] using phase_continuous 1 h b eta omega a E ha0
      (fun t ht => by simpa only [one_mul] using hF t ht)
  have hiL : IntervalIntegrable f volume a (2*r₀) := (hf.mono (Icc_subset_Icc le_rfl hE)).intervalIntegrable_of_Icc hac
  have hiR : IntervalIntegrable f volume (2*r₀) E := (hf.mono (Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc hE
  have hnear := spectralTurning_near_phase 1 h b eta omega r₀ a (2*r₀)
    (by norm_num) heta hr₀ (by linarith) hac le_rfl hz
    (fun t ht => by simpa only [one_mul] using hF t ⟨ht.1,ht.2.trans hE⟩)
  simp only [one_mul] at hnear
  have hfar := spectralTurning_positive_far_phase ell h b omega r₀ E hh hb hb1 hr₀ hE hscale hz
  calc
    _ = (∫ t in a..(2*r₀), f t)+(∫ t in (2*r₀)..E, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm
    _ ≤ 256+32 := add_le_add hnear hfar
    _ = 288 := by norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrated residual on the entire oscillatory side of a turning point. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_outer_positive_error (h b eta omega gamma r₀ d M E : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (hMd : M*d ≤ r₀) (hE : 2*r₀≤E)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in (r₀+M*d)..E,
      ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+8/r₀^2 := by
  let a := r₀+M*d
  let f := fun t => ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
    ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have ha0 : 0<a := hr₀.trans ha
  have hac : a≤2*r₀ := by dsimp only [a] <;> linarith
  have hFE (t : ℝ) (ht : t ∈ Icc a E) :
      0<1*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀ (ha0.trans_le ht.1) (ha.trans_le ht.1)
    simpa only [hz,one_mul] using hh
  have hf : ContinuousOn f (Icc a E) :=
    (spectralLiouvilleResidual_continuousOn 1 h b eta omega gamma a E
      (by norm_num) ha0 hFE).2
  have hiL : IntervalIntegrable f volume a (2*r₀) :=
    (hf.mono (Icc_subset_Icc le_rfl hE)).intervalIntegrable_of_Icc hac
  have hiR : IntervalIntegrable f volume (2*r₀) E :=
    (hf.mono (Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc hE
  have hnear := spectralTurning_complex_scaled_integral h b eta omega gamma r₀ d M (2*r₀)
    heta hr₀ hd hM hac le_rfl hz hscale
  have hfar := spectralTurning_far_integral h b eta omega gamma r₀ (2*r₀) E
    heta hr₀ le_rfl hE hz
  calc
    _ = (∫ t in a..(2*r₀), f t)+(∫ t in (2*r₀)..E, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm
    _ ≤ (5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)))+32/(2*r₀)^2 :=
      add_le_add hnear hfar
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterNegative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrated residual on the entire forbidden side of a turning point. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_outer_negative_error (h b eta omega gamma r₀ d M a : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M) (ha : 0<a)
    (hahalf : a ≤ r₀/2) (hMd : M*d ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in a..(r₀-M*d),
      ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+64/(r₀*a) := by
  let c := r₀-M*d
  let f := fun t => ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
    ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖
  have hhalf : r₀/2 ≤ c := by dsimp only [c] <;> linarith
  have hc : c < r₀ := by dsimp only [c] <;> nlinarith
  have hFE (t : ℝ) (ht : t ∈ Icc a c) :
      0<(-1)*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      (ha.trans_le ht.1) hr₀ (ht.2.trans_lt hc)
    rw [hz] at hh
    linarith
  have hf : ContinuousOn f (Icc a c) :=
    (spectralLiouvilleResidual_continuousOn (-1) h b eta omega gamma a c
      (by norm_num) ha hFE).2
  have hiL : IntervalIntegrable f volume a (r₀/2) :=
    (hf.mono (Icc_subset_Icc le_rfl hhalf)).intervalIntegrable_of_Icc hahalf
  have hiR : IntervalIntegrable f volume (r₀/2) c :=
    (hf.mono (Icc_subset_Icc hahalf le_rfl)).intervalIntegrable_of_Icc hhalf
  have hnear := spectralTurning_complex_negative_integral h b eta omega gamma r₀ d M (r₀/2)
    heta hr₀ hd hM le_rfl hhalf hz hscale
  have hfar := spectralTurning_forbidden_far_integral h b eta omega gamma r₀ a (r₀/2)
    heta hr₀ ha hahalf le_rfl hz
  calc
    _ = (∫ t in a..(r₀/2), f t)+(∫ t in (r₀/2)..c, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm
    _ ≤ 64/(r₀*a)+(5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))) :=
      add_le_add hfar hnear
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningResidualUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every fixed cutoff at least 32 gives a uniform bound for the forbidden
residual. This bounds the Green constant along an escaping parameter sequence. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem spectralTurningCutoffError_le (M : ℝ) (hM : 32 ≤ M) :
    spectralTurningCutoffError M ≤ 5/24 := by
  have hs : 2 ≤ Real.sqrt (M/8) := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
    linarith
  change 5/(3*(Real.sqrt (M/8))^3) ≤ 5/24
  apply (div_le_iff₀ (by positivity : 0 < 3*(Real.sqrt (M/8))^3)).mpr
  have hp : (8 : ℝ) ≤ (Real.sqrt (M/8))^3 := by
    calc
      _ = (2 : ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hs 3
  nlinarith

theorem spectralTurning_eventual_residual_bound
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (R M : ℝ) (hR : 0 < R) (hM : 32 ≤ M)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope (eta n) (r₀ n)*(d n)^3 = 1) :
    ∀ᶠ n in atTop,
      (∫ t in R..(r₀ n-M*d n), (25/4 : ℝ)*
        ‖spectralLiouvilleResidual (-1) h (b n) (eta n) (omega n) (gamma n) t‖/
          ‖spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t‖) ≤ 2 := by
  have hd := spectralTurningScale_tendsto eta r₀ d hr₀
    (hdata.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2⟩))
  have hbound := (spectralTurningNegativeError_tendsto M R r₀ d hr₀ hd).const_mul (25/4 : ℝ)
  have hlim : (25/4 : ℝ)*spectralTurningCutoffError M < 2 := by
    linarith [spectralTurningCutoffError_le M hM]
  filter_upwards [hdata,hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hr₀.eventually (eventually_ge_atTop (max (2*R) (2*M))),
    hbound.eventually (gt_mem_nhds hlim)] with n hn hdn hrn hbn
  rcases hn with ⟨hrp,hd0,heta,hz,hsc⟩
  have hdp : 0 < d n := by
    apply lt_of_le_of_ne hd0
    intro he
    rw [← he] at hsc
    norm_num at hsc
  have hMp : 0 < M := by linarith
  have hRh : R ≤ r₀ n/2 := by linarith [le_trans (le_max_left (2*R) (2*M)) hrn]
  have hMd : M*d n ≤ r₀ n/2 := by nlinarith [le_trans (le_max_right (2*R) (2*M)) hrn]
  have he : (∫ t in R..(r₀ n-M*d n), (25/4 : ℝ)*
      ‖spectralLiouvilleResidual (-1) h (b n) (eta n) (omega n) (gamma n) t‖/
        ‖spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t‖) =
      (25/4 : ℝ)*(∫ t in R..(r₀ n-M*d n),
        ‖spectralLiouvilleResidual (-1) h (b n) (eta n) (omega n) (gamma n) t‖/
          ‖spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t‖) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (spectralTurning_outer_negative_error h (b n) (eta n)
    (omega n) (gamma n) (r₀ n) (d n) M R heta hrp hdp hMp hR hRh hMd hz hsc)
      (by norm_num : (0 : ℝ) ≤ 25/4)).trans hbn.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOscillatoryUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed constant controls every oscillatory subinterval in the actual
escaping family. The fixed cutoff is chosen before the sequence index. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_oscillatory_uniform
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (M : ℝ)
    (hh : h^2 = 1) (hM : 32 ≤ M) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∀ᶠ n in atTop, ∀ q : ℝ → ℂ × ℂ, ContinuousOn q (Icc (r₀ n+M*d n) (E n)) →
      (∀ t ∈ Ioo (r₀ n+M*d n) (E n), HasDerivAt q (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b n) ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+
          Complex.I*(gamma n : ℂ)) (q t)) t) →
      ∀ r ∈ Icc (r₀ n+M*d n) (E n), ∀ t ∈ Icc (r₀ n+M*d n) (E n), r ≤ t →
        let k := fun s => Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n)
          ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) s‖
        spectralShellNorm (k t) (q t) ≤ (25*Real.exp (2304+25/4))*spectralShellNorm (k r) (q r) ∧
        spectralShellNorm (k r) (q r) ≤ (25*Real.exp (2304+25/4))*spectralShellNorm (k t) (q t) := by
  let eta := fun n => (ell n : ℝ)*(ell n+10)
  have hsample : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧
      spectralLiouvilleSlope (eta n) (r₀ n)*(d n)^3 = 1 := by
    filter_upwards [hdata] with n hn
    exact ⟨hn.1,hn.2.1,by dsimp only [eta] <;> positivity,hn.2.2.2.2.2.2.2.2⟩
  have hd := spectralTurningScale_tendsto eta r₀ d hr₀ hsample
  have he := spectralTurningOuterError_tendsto M r₀ d hr₀ hd
  have hsmallLimit : spectralTurningCutoffError M < 1 := by linarith [spectralTurningCutoffError_le M hM]
  filter_upwards [hdata,he.eventually (gt_mem_nhds hsmallLimit),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hr₀.eventually (eventually_ge_atTop (max 2 M))] with n hn hen hdn hrn
  have hr2 : 2 ≤ r₀ n := (le_max_left 2 M).trans hrn
  have hMr : M ≤ r₀ n := (le_max_right 2 M).trans hrn
  have hMp : 0 < M := by linarith
  have hdp : 0 < d n := by
    apply lt_of_le_of_ne hn.2.1
    intro heq
    have hs := hn.2.2.2.2.2.2.2.2
    rw [← heq] at hs
    norm_num at hs
  have hMd : M*d n ≤ r₀ n := by nlinarith
  let a := r₀ n+M*d n
  have ha : 0 < a := by dsimp only [a] <;> positivity
  have haE : a ≤ E n := by dsimp only [a] <;> linarith [hn.2.2.2.2.2.1]
  have hz : homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 := hn.2.2.2.2.2.2.2.1
  have hsc : spectralLiouvilleSlope (eta n) (r₀ n)*(d n)^3 = 1 := hn.2.2.2.2.2.2.2.2
  have heta : 0 ≤ eta n := by dsimp only [eta] <;> positivity
  have hF (t : ℝ) (ht : t ∈ Icc a (E n)) : 0 < homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) t := by
    have hlt : r₀ n < t := by dsimp only [a] at ht <;> nlinarith [ht.1]
    have hm := homogeneousSpectralLocalizationFrequency_strictMono h (b n) (eta n) (omega n)
      heta hn.1 (ha.trans_le ht.1) hlt
    rwa [hz] at hm
  have hA : (∫ t in a..E n, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) t)) ≤ 288 := by
    simpa only [one_mul] using spectralTurning_positive_outer_phase (ell n) h (b n) (omega n)
      (r₀ n) (d n) M (E n) hh hn.2.2.1 hn.2.2.2.1 hn.1 hdp hMp hMd
      hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hz
  have hB : (∫ t in a..E n, ‖spectralLiouvilleResidual 1 h (b n) (eta n) (omega n) (gamma n) t‖/
      ‖spectralLiouvilleMomentum 1 h (b n) (eta n) (omega n) (gamma n) t‖) ≤ 1 :=
    (spectralTurning_outer_positive_error h (b n) (eta n) (omega n) (gamma n) (r₀ n) (d n)
      M (E n) heta hn.1 hdp hMp hMd hn.2.2.2.2.2.1 hz hsc).trans hen.le
  intro q hq hODE r hr t ht hrt
  have hb := spectralLiouville_oscillatory_subinterval h (b n) (eta n) (omega n) (gamma n)
    a (E n) 288 1 ha haE hF
    (fun s hs => spectralTurning_positive_derivative_small 1 h (b n) (eta n) (omega n) (gamma n)
      (r₀ n) (d n) M s (by norm_num) heta hr2 hdp hM hs.1 hz hsc)
    hA hB r t hr ht hrt q hq hODE
  have hNr : 0 ≤ spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) (eta n)
      (omega n) (gamma n) r‖) (q r) := spectralShellNorm_nonneg _ (Real.sqrt_nonneg _) _
  have hNt : 0 ≤ spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) (eta n)
      (omega n) (gamma n) t‖) (q t) := spectralShellNorm_nonneg _ (Real.sqrt_nonneg _) _
  have hexp : Real.exp (|gamma n| *288+(25/4)*1) ≤ Real.exp (2304+25/4) := by
    apply Real.exp_le_exp.mpr
    linarith [hn.2.2.2.2.1]
  have hc : 2*((25/4 : ℝ)*Real.exp (|gamma n| *288+(25/4)*1)) ≤ 25*Real.exp (2304+25/4) := by
    nlinarith [Real.exp_pos (2304+25/4)]
  have hc' : (25/4 : ℝ)*Real.exp (|gamma n| *288+(25/4)*1) ≤ 25*Real.exp (2304+25/4) := by
    nlinarith [Real.exp_pos (|gamma n| *288+(25/4)*1)]
  constructor
  · exact hb.1.trans (mul_le_mul_of_nonneg_right hc' hNr)
  · exact hb.2.trans (mul_le_mul_of_nonneg_right hc hNt)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Monotonicity of the actual frequency identifies the regularized norm
with the WKB norm on each outer interval. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurningRegularizedWeight_left (h b eta omega gamma d a r : ℝ)
    (hd : 0 < d) (heta : 0 ≤ eta) (hr : 0 < r) (ha : 0 < a) (hra : r ≤ a)
    (hFa : homogeneousSpectralLocalizationFrequency h b eta omega a ≤ 0)
    (hlarge : 1 ≤ d^2*|homogeneousSpectralLocalizationFrequency h b eta omega a|) :
    spectralTurningRegularizedWeight h b eta omega gamma d r =
      Real.sqrt ‖spectralLiouvilleMomentum (-1) h b eta omega gamma r‖ := by
  have hm := (homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta).monotoneOn hr ha hra
  have hFr := hm.trans hFa
  have habs : |homogeneousSpectralLocalizationFrequency h b eta omega a| ≤
      |homogeneousSpectralLocalizationFrequency h b eta omega r| := by
    rw [abs_of_nonpos hFa,abs_of_nonpos hFr]
    linarith
  have he := spectralTurningRegularizedWeight_eq_of_frequency h b eta omega gamma d r hd
    (hlarge.trans (mul_le_mul_of_nonneg_left habs (sq_nonneg d)))
  exact he.trans (spectralLiouville_weight_sign (-1) h b eta omega gamma r (by norm_num)).symm

theorem spectralTurningRegularizedWeight_right (h b eta omega gamma d a r : ℝ)
    (hd : 0 < d) (heta : 0 ≤ eta) (hr : 0 < r) (ha : 0 < a) (har : a ≤ r)
    (hFa : 0 ≤ homogeneousSpectralLocalizationFrequency h b eta omega a)
    (hlarge : 1 ≤ d^2*|homogeneousSpectralLocalizationFrequency h b eta omega a|) :
    spectralTurningRegularizedWeight h b eta omega gamma d r =
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
  have hm := (homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta).monotoneOn ha hr har
  have hFr := hFa.trans hm
  have habs : |homogeneousSpectralLocalizationFrequency h b eta omega a| ≤
      |homogeneousSpectralLocalizationFrequency h b eta omega r| := by
    rwa [abs_of_nonneg hFa,abs_of_nonneg hFr]
  exact spectralTurningRegularizedWeight_eq_of_frequency h b eta omega gamma d r hd
    (hlarge.trans (mul_le_mul_of_nonneg_left habs (sq_nonneg d)))

theorem spectralTurningCoefficient_real_error (h b eta omega gamma r₀ d xi : ℝ)
    (herr : ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi-(xi : ℂ)‖ ≤ 1) :
    |d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi| ≤ 1 := by
  have hh := (Complex.abs_re_le_norm (spectralTurningCoefficient h b eta omega gamma r₀ d xi-(xi : ℂ))).trans herr
  simpa only [spectralTurningCoefficient,Complex.sub_re,Complex.mul_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    sub_zero,add_zero] using hh


theorem spectralTurning_regularized_outer_weights
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (M G : ℝ) (hM : 2 ≤ M)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1) :
    ∀ᶠ n in atTop,
      (∀ r : ℝ, 0 < r → r ≤ r₀ n-d n*M →
        spectralTurningRegularizedWeight h (b n) (eta n) (omega n) (gamma n) (d n) r =
          Real.sqrt ‖spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) r‖) ∧
      (∀ r : ℝ, r₀ n+d n*M ≤ r →
        spectralTurningRegularizedWeight h (b n) (eta n) (omega n) (gamma n) (d n) r =
          Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) (eta n) (omega n) (gamma n) r‖) := by
  have hM0 : 0 ≤ M := by linarith
  have hu := spectralTurningCoefficient_uniform_limit h b eta omega gamma r₀ d M G hM0 hr₀ hdata
  filter_upwards [hdata,(Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)] with n hn hc
  have hd : 0 < d n := by
    apply lt_of_le_of_ne hn.2.1
    intro he
    have hh := hn.2.2.2.2.2
    rw [← he] at hh
    norm_num at hh
  have hleft := spectralTurningCoefficient_real_error h (b n) (eta n) (omega n) (gamma n)
    (r₀ n) (d n) (-M) (by
      simpa only [dist_eq_norm,norm_sub_rev] using (hc (-M) ⟨le_rfl,by linarith⟩).le)
  have hright := spectralTurningCoefficient_real_error h (b n) (eta n) (omega n) (gamma n)
    (r₀ n) (d n) M (by
      simpa only [dist_eq_norm,norm_sub_rev] using (hc M ⟨by linarith,le_rfl⟩).le)
  have heq : r₀ n+d n*(-M) = r₀ n-d n*M := by ring
  rw [heq] at hleft
  have hFl : homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n-d n*M) ≤ 0 := by
    nlinarith [abs_le.mp hleft,sq_nonneg (d n)]
  have hFr : 0 ≤ homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n+d n*M) := by
    nlinarith [abs_le.mp hright,sq_nonneg (d n)]
  have hLargeL : 1 ≤ (d n)^2*|homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n-d n*M)| := by
    rw [abs_of_nonpos hFl]
    nlinarith [abs_le.mp hleft]
  have hLargeR : 1 ≤ (d n)^2*|homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n+d n*M)| := by
    rw [abs_of_nonneg hFr]
    nlinarith [abs_le.mp hright]
  refine ⟨?_,?_⟩
  · intro r hr hra
    exact spectralTurningRegularizedWeight_left h (b n) (eta n) (omega n) (gamma n)
      (d n) (r₀ n-d n*M) r hd hn.2.2.1 hr (hr.trans_le hra) hra hFl hLargeL
  · intro r har
    have ha : 0 < r₀ n+d n*M := by nlinarith [hn.1]
    exact spectralTurningRegularizedWeight_right h (b n) (eta n) (omega n) (gamma n)
      (d n) (r₀ n+d n*M) r hd hn.2.2.1 (ha.trans_le har) ha har hFr hLargeR

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform scalar Green kernels as the inner endpoint varies through a fixed shell. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_outgoing_green_extension_uniform_inner
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R B : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hRB : R ≤ B) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ (q : ℕ → ℝ → ℂ × ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ᶠ n in atTop, Continuous (q n) ∧
        q n (E n) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
        spectralScalarFlux (q n (E n)) = h ∧
        ∀ t ∈ Icc R (E n), HasDerivAt (q n) (spectralScalarField
          ((homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+Complex.I*(gamma n : ℂ))
          (q n t)) t) ∧
      ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
        let k := spectralTurningRegularizedWeight h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) (d (φ n))
        ∃ (Y : ℝ → ℂ × ℂ) (W : ℂ), Continuous Y ∧ Y L = (0,(k L : ℂ)) ∧
          (∀ t ∈ Icc L (E (φ n)), HasDerivAt Y (spectralScalarField
            ((homogeneousSpectralLocalizationFrequency h (b (φ n))
              ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) t : ℂ)+
                Complex.I*(gamma (φ n) : ℂ)) (Y t)) t) ∧
          W ≠ 0 ∧ (∀ t ∈ Icc L (E (φ n)), spectralScalarWronskian (Y t) (q (φ n) t) = W) ∧
          (∀ r ∈ Icc L (E (φ n)), ∀ t ∈ Icc L (E (φ n)),
            spectralShellNorm (k r) (spectralScalarGreenState Y (q (φ n)) W r t) ≤ K/(k t)) ∧
          ∀ z : ℂ, ∀ r ∈ Icc L (E (φ n)),
            spectralShellNorm (k r) ((z/(q (φ n) L).1) • q (φ n) r) ≤ J*k L*‖z‖ := by
  obtain ⟨q,φ,hφ,hq,hbounds⟩ := spectralTurning_outgoing_uniform_relative_bounds
    ell h b omega gamma r₀ d E R B hh hR hRB hr₀ hdata
  obtain ⟨M,hM,hvalue⟩ := hbounds 1 (by norm_num)
  let eta := fun n => (ell (φ n) : ℝ)*(ell (φ n)+10)
  let bs := fun n => b (φ n)
  let os := fun n => omega (φ n)
  let gs := fun n => gamma (φ n)
  let rs := fun n => r₀ (φ n)
  let ds := fun n => d (φ n)
  let es := fun n => E (φ n)
  have hrt : Tendsto rs atTop atTop := hr₀.comp hφ.tendsto_atTop
  have hs : ∀ᶠ n in atTop, 0 < rs n ∧ 0 ≤ ds n ∧ 0 ≤ eta n ∧ |gs n| ≤ 8 ∧
      homogeneousSpectralLocalizationFrequency h (bs n) (eta n) (os n) (rs n) = 0 ∧
      spectralLiouvilleSlope (eta n) (rs n)*(ds n)^3 = 1 := by
    filter_upwards [hφ.tendsto_atTop.eventually hdata] with n hn
    exact ⟨hn.1,hn.2.1,by dsimp only [eta] <;> positivity,hn.2.2.2.2.1,
      hn.2.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.2⟩
  have hs' : ∀ᶠ n in atTop, 0 < rs n ∧ 0 ≤ ds n ∧ 0 ≤ eta n ∧
      homogeneousSpectralLocalizationFrequency h (bs n) (eta n) (os n) (rs n) = 0 ∧
      spectralLiouvilleSlope (eta n) (rs n)*(ds n)^3 = 1 := hs.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.1,hn.2.2.2.2.2⟩)
  have hd := spectralTurningScale_tendsto eta rs ds hrt
    (hs.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.2⟩))
  have hu := spectralTurningCoefficient_uniform_limit h bs eta os gs rs ds M 8 (by linarith) hrt hs
  have hw := spectralTurning_regularized_outer_weights h bs eta os gs rs ds M 8 (by linarith) hrt hs
  have hres := spectralTurning_eventual_residual_bound h bs eta os gs rs ds R M hR hM hrt hs'
  have hpos := spectralTurning_oscillatory_uniform (fun n => ell (φ n)) h bs os gs rs ds es M hh hM hrt
    (hφ.tendsto_atTop.eventually hdata)
  let A : ℝ := (25/2)*Real.exp 2
  let C : ℝ := (M+3+(1 : ℝ)⁻¹)*max (1 : ℝ)⁻¹ (M+3)*Real.exp ((1+(M+1))*(M-(-M)))
  let P : ℝ := 25*Real.exp (2304+25/4)
  let K : ℝ := max A (C*A*P)*max A (C*P)/(1/16)
  let J : ℝ := max A (C*P)/(1/16)
  have hC : 0 ≤ C := by dsimp only [C] <;> positivity
  have hP : 1 ≤ P := by
    have he : 1 ≤ Real.exp (2304+(25/4 : ℝ)) := Real.one_le_exp_iff.mpr (by norm_num)
    dsimp only [P]
    linarith
  refine ⟨q,φ,hφ,hq,K,J,by dsimp only [K,A] <;> positivity,
    by dsimp only [J,A] <;> positivity,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hq,hφ.tendsto_atTop.eventually hdata,hs,
    hvalue,hw,hres,hpos,(Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hrt.eventually (eventually_ge_atTop (max (16/R) (max (2*B+2) (2*M+2))))]
    with n hqn hdn hsn hvn hwn hrn hpn hun hsmall hlarge
  have hdp : 0 < ds n := by
    apply lt_of_le_of_ne hsn.2.1
    intro he
    have hc := hsn.2.2.2.2.2
    rw [← he] at hc
    norm_num at hc
  have hlargeR := (le_max_left (16/R) (max (2*B+2) (2*M+2))).trans hlarge
  have hlargeRM := (le_max_right (16/R) (max (2*B+2) (2*M+2))).trans hlarge
  have hbigR := (le_max_left (2*B+2) (2*M+2)).trans hlargeRM
  have hbigM := (le_max_right (2*B+2) (2*M+2)).trans hlargeRM
  have hMp : 0 < M := by linarith
  have hMd : ds n*M < rs n/2 := by nlinarith
  let a := rs n-ds n*M
  let z := rs n+ds n*M
  have hBa : B < a := by dsimp only [a] <;> linarith
  have hRa : R < a := hRB.trans_lt hBa
  have hzE : z < es n := by dsimp only [z,es,rs] at * <;> linarith [hdn.2.2.2.2.2.1]
  have ha0 : 0 < a := hR.trans hRa
  have haE : a ≤ es n := by dsimp only [a,z] at * <;> nlinarith
  have hprod : 16 ≤ rs n*R := by
    have ht := mul_le_mul_of_nonneg_right hlargeR hR.le
    have he : (16/R)*R = 16 := by field_simp
    rwa [he] at ht
  have hF (t : ℝ) (ht : t ∈ Icc R a) :
      0 < (-1)*homogeneousSpectralLocalizationFrequency h (bs n) (eta n) (os n) t := by
    have ht0 := hR.trans_le ht.1
    have htr : t < rs n := by dsimp only [a] at ht <;> nlinarith [ht.2]
    have he := homogeneousSpectralLocalizationFrequency_strictMono h (bs n) (eta n) (os n)
      hsn.2.2.1 ht0 hsn.1 htr
    rw [hsn.2.2.2.2.1] at he
    linarith
  have hcoef (xi : ℝ) (hxi : xi ∈ Icc (-M) M) :
      ‖spectralTurningCoefficient h (bs n) (eta n) (os n) (gs n) (rs n) (ds n) xi‖ ≤ M+1 := by
    have he : ‖spectralTurningCoefficient h (bs n) (eta n) (os n) (gs n) (rs n) (ds n) xi-(xi : ℂ)‖ ≤ 1 := by
      simpa only [dist_eq_norm,norm_sub_rev] using (hun xi hxi).le
    have hx : ‖(xi : ℂ)‖ ≤ M := by simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_le.mpr hxi
    have hb := norm_add_le (spectralTurningCoefficient h (bs n) (eta n) (os n) (gs n) (rs n) (ds n) xi-(xi : ℂ)) (xi : ℂ)
    rw [sub_add_cancel] at hb
    linarith
  let k := spectralTurningRegularizedWeight h (bs n) (eta n) (os n) (gs n) (ds n)
  have hwl (t : ℝ) (ht : t ∈ Icc R a) : k t =
      Real.sqrt ‖spectralLiouvilleMomentum (-1) h (bs n) (eta n) (os n) (gs n) t‖ :=
    hwn.1 t (hR.trans_le ht.1) ht.2
  have hVp : ContinuousOn (fun t =>
      (homogeneousSpectralLocalizationFrequency h (bs n) (eta n) (os n) t : ℂ)+Complex.I*(gs n : ℂ)) (Icc a (es n)) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun t ht =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt h (bs n) (eta n) (os n) t
        (ha0.trans_le ht.1)).continuousAt.continuousWithinAt)).add continuousOn_const
  have hqE : q (φ n) (es n) ≠ 0 := by
    intro he
    have hf := hqn.2.2.1
    change spectralScalarFlux (q (φ n) (es n)) = h at hf
    rw [he] at hf
    norm_num [spectralScalarFlux] at hf
    nlinarith [hh]
  have hqa : q (φ n) a ≠ 0 := spectralScalar_ne_zero_of_right a (es n) haE _ hVp _
    hqn.1.continuousOn (fun t ht => hqn.2.2.2 t ⟨hRa.le.trans ht.1.le,ht.2.le⟩) hqE
  have hN : 0 < spectralShellNorm (k a) (q (φ n) a) := by
    have hkp := spectralTurningRegularizedWeight_pos h (bs n) (eta n) (os n) (gs n) (ds n) a hdp
    exact lt_of_le_of_ne (spectralShellNorm_nonneg _ hkp.le _) (fun he =>
      hqa ((spectralShellNorm_eq_zero _ hkp _).mp he.symm))
  intro L hL
  have hLa : L < a := hL.2.trans_lt hBa
  have hL0 : 0 < L := hR.trans_le hL.1
  have hFL (t : ℝ) (ht : t ∈ Icc L a) := hF t ⟨hL.1.trans ht.1,ht.2⟩
  have hwlL (t : ℝ) (ht : t ∈ Icc L a) := hwl t ⟨hL.1.trans ht.1,ht.2⟩
  have hresL : (∫ t in L..a, (25/4 : ℝ)*
      ‖spectralLiouvilleResidual (-1) h (bs n) (eta n) (os n) (gs n) t‖/
      ‖spectralLiouvilleMomentum (-1) h (bs n) (eta n) (os n) (gs n) t‖) ≤ 2 := by
    apply (spectralLiouvilleResidual_integral_mono h (bs n) (eta n) (os n) (gs n) R L a
      hR hL.1 hLa.le hF).trans
    simpa only [mul_comm M] using hrn
  have hval : (1/16 : ℝ)*Real.exp ((∫ t in L..a,
      spectralLiouvilleMomentum (-1) h (bs n) (eta n) (os n) (gs n) t).re)*
        spectralShellNorm (k a) (q (φ n) a) ≤ k L*‖(q (φ n) L).1‖ := by
    rw [hwl a ⟨hRa.le,le_rfl⟩,hwl L ⟨hL.1,hLa.le⟩]
    simpa only [a,bs,eta,os,gs,rs,ds,mul_comm M] using (hvn L hL).2
  obtain ⟨Y,W,hYc,hYR,hYD,hW,hdet,hgreen,hext⟩ := spectralTurning_regularized_green_and_extension
    h (bs n) (eta n) (os n) (gs n) (rs n) (ds n) M L (es n) C P hL0 hdp
    (by linarith) hC hP hLa hzE hcoef le_rfl hFL
    (fun t ht => spectralTurning_negative_derivative_small (-1) h (bs n) (eta n) (os n) (gs n)
      (rs n) (ds n) M R t (by norm_num) hsn.2.2.1 hsn.1 hdp hM hR hprod (hL.1.trans ht.1)
      (by simpa only [mul_comm M] using ht.2) hsn.2.2.2.2.1 hsn.2.2.2.2.2)
    hresL hwlL
    (by
      intro v hvc hvD t ht
      have he : rs n+M*ds n = z := by dsimp only [z] <;> ring
      rw [he] at hpn
      have hz := hwn.2 z le_rfl
      have ht' := hwn.2 t ht.1
      have hp := (hpn v hvc hvD z ⟨le_rfl,hzE.le⟩ t ht ht.1).1
      dsimp only at hp
      rw [← hz,← ht'] at hp
      exact hp)
    (q (φ n)) hqn.1.continuousOn (fun t ht => hqn.2.2.2 t ⟨hL.1.trans ht.1.le,ht.2.le⟩) hN hval
  refine ⟨Y,W,hYc,hYR,hYD,hW,hdet,?_,?_⟩
  · intro r hr t ht
    apply (hgreen r hr t ht).trans_eq
    dsimp only [K,A]
    ring
  · intro z r hr
    exact hext z r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The constructed turning comparison supplies a scalar boundary system
and a uniform extension bound, ready for coupled absorption. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_uniform_boundary_systems_oai
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R B : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hRB : R ≤ B) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ (φ : ℕ → ℕ) (K J : ℝ), StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      ∃ S : SpectralScalarBoundarySystem L (E (φ n)) K,
        S.k = spectralTurningRegularizedWeight h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) (d (φ n)) ∧
        S.V = (fun r => (homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ)) ∧
        S.beta = (h : ℂ)*Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency h
          (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))) : ℂ) ∧
        S.U (E (φ n)) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))))) ∧
        ∀ z : ℂ, ∀ r ∈ Icc L (E (φ n)),
          spectralShellNorm (S.k r) (S.extension z r) ≤ J*S.k L*‖z‖ := by
  obtain ⟨q,φ,hφ,hq,K,J,hK,hJ,hall⟩ := spectralTurning_outgoing_green_extension_uniform_inner
    ell h b omega gamma r₀ d E R B hh hR hRB hr₀ hdata
  refine ⟨φ,K,J,hφ,hK,hJ,?_⟩
  filter_upwards [hall,hφ.tendsto_atTop.eventually hq,hφ.tendsto_atTop.eventually hdata,
    (hr₀.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop B)] with n hn hqn hdn hlarge
  intro L hL
  obtain ⟨Y,W,hYc,hYR,hYD,hW,hdet,hgreen,hext⟩ := hn L hL
  obtain ⟨hrp,hd,hb,hb1,hg,hRE',hscale,hroot,hdscale⟩ := hdn
  change B ≤ r₀ (φ n) at hlarge
  have hL0 : 0 < L := hR.trans_le hL.1
  have hRE : L ≤ E (φ n) := by linarith [hL.2]
  have hdp : 0 < d (φ n) := by
    apply lt_of_le_of_ne hd
    intro he
    rw [← he] at hdscale
    norm_num at hdscale
  let k := spectralTurningRegularizedWeight h (b (φ n))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) (d (φ n))
  let V := fun r => (homogeneousSpectralLocalizationFrequency h (b (φ n))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ)
  have hk : ContinuousOn k (Icc L (E (φ n))) :=
    (spectralTurningRegularizedWeight_continuousOn h (b (φ n))
      ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) (d (φ n))).mono
      (fun r hr => hL0.trans_le hr.1)
  have hkp : ∀ r ∈ Icc L (E (φ n)), 0 < k r := fun r _ =>
    spectralTurningRegularizedWeight_pos h (b (φ n))
      ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) (d (φ n)) r hdp
  let S := spectralNormalizedBoundarySystem L (E (φ n)) K h
    (homogeneousSpectralLocalizationFrequency h (b (φ n))
      ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))) hRE
    k V Y (q (φ n)) W hk hkp hYc.continuousOn hqn.1.continuousOn hYD (fun t ht => hqn.2.2.2 t ⟨hL.1.trans ht.1,ht.2⟩)
    hYR hqn.2.1 hW hdet hgreen
  exact ⟨S,rfl,rfl,rfl,hqn.2.1,hext⟩

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralTurning_uniform_boundary_systems_oai := @OAI.DefocusingNLS.spectralTurning_uniform_boundary_systems_oai
