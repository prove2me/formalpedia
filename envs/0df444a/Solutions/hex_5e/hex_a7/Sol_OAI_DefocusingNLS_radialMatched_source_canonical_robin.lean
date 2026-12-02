-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatched_source_canonical_robin
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:42:36.76853+00:00
-- url     : https://prove2.me/submissions/743e37d9-973f-48c7-b047-62283804e071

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
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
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
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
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
import Definitions.hex_d6.hex_66.Def_OAIQ533NLSB011

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ContinuousHalfLineBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded extensions of continuous functions with a bounded tail. -/

open Filter Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E]

theorem continuous_halfLine_bound (f : ℝ → E) (hf : Continuous f)
    (h : ∃ C : ℝ, ∀ᶠ t in atTop, ‖f t‖ ≤ C) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → ‖f t‖ ≤ M := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp hC
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (max T 0))).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C D,?_⟩
  intro t ht
  by_cases hTt : T ≤ t
  · exact (hT t hTt).trans (le_max_left _ _)
  · exact (hD t ⟨ht,(le_of_lt (lt_of_not_ge hTt)).trans (le_max_left _ _)⟩).trans
      (le_max_right _ _)

theorem exists_bounded_extension_nonneg (f : ℝ → E) (hf : Continuous f)
    (h : ∃ C : ℝ, ∀ᶠ t in atTop, ‖f t‖ ≤ C) :
    ∃ F : ℝ →ᵇ E, ∀ t, 0 ≤ t → F t=f t := by
  obtain ⟨M,hM⟩ := continuous_halfLine_bound f hf h
  let F : ℝ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => f (max t 0)) (hf.comp (continuous_id.max continuous_const)) M
      (fun t => hM _ (le_max_right t 0))
  refine ⟨F,?_⟩
  intro t ht
  change f (max t 0)=f t
  rw [max_eq_left ht]

theorem continuous_tendsto_halfLine_bounded (f : ℝ → E) (hf : Continuous f)
    (a : E) (ha : Tendsto f atTop (nhds a)) :
    ∃ F : ℝ →ᵇ E, ∀ t, 0 ≤ t → F t=f t := by
  apply exists_bounded_extension_nonneg f hf
  refine ⟨‖a‖+1,?_⟩
  filter_upwards [ha.norm.eventually (gt_mem_nhds (show ‖a‖<‖a‖+1 by linarith))] with t ht
  exact ht.le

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded polynomial residual data and decay after removing the exterior weight. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialResidual_apply (P : ℂ[X]) (t : ℝ) :
    boundedRadialResidual P t=(0,-boundedRadialPolynomial P t) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward weighted integral for the two circular spectral channels. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularTail_hasDerivAt (κ : ℝ) (hκ : 0 < κ) (g : CircularTailSpace) (t : ℝ) :
    let v := circularTail κ hκ g
    HasDerivAt (circularTailEvaluation v)
      ((κ • (v.1 t)+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.1 t).2)+g.1 t),
       (κ • (v.2 t)+(0,Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.2 t).2)+g.2 t)) t := by
  intro v
  have hp := radialExteriorTailIntegral_hasDerivAt κ ‖g.1‖ t hκ g.1
    g.1.continuous g.1.norm_coe_le_norm
  have hm := (radialExteriorTailIntegral_hasDerivAt κ ‖star g.2‖ t hκ (star g.2)
    (star g.2).continuous (star g.2).norm_coe_le_norm).star
  change HasDerivAt (fun s => v.1 s) _ t at hp
  change HasDerivAt (fun s => v.2 s) _ t at hm
  have hs (w y : ℂ × ℂ) (c : ℝ) :
      star (κ • w+(0,-Complex.I*(c : ℂ)*w.2)+star y)=
        κ • star w+(0,Complex.I*(c : ℂ)*(star w).2)+y := by
    simp only [star_add,star_smul,star_trivial,star_star]
    congr 1
    apply Prod.ext <;> simp [Prod.star_def]
  have hm' : HasDerivAt (fun s => v.2 s)
      (κ • (v.2 t)+(0,Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.2 t).2)+g.2 t) t :=
    hm.congr_deriv (hs _ _ _)
  exact hp.prodMk hm'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialResidual
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Triangular polynomial residuals for the two circular spectral channels. -/

open Polynomial
namespace DefocusingNLS

theorem spectralPolynomialResidual_low_difference (h ν η : ℂ) (A B U V U' V' : ℂ[X])
    (k : ℕ) (hU : X^(k+1) ∣ U'-U) (hV : X^(k+1) ∣ V'-V) :
    (spectralPolynomialResidual h ν η A B U' V').coeff k-
      (spectralPolynomialResidual h ν η A B U V).coeff k=
        -h*Complex.I*((U'-U).coeff (k+1)*(k+1 : ℕ)) := by
  have he : U'.coeff k=U.coeff k := by
    have he := (X_pow_dvd_iff.mp hU) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  have hAU : (A*U').coeff k=(A*U).coeff k := by
    have hd : X^(k+1) ∣ A*U'-A*U := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hU A
    have he := (X_pow_dvd_iff.mp hd) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  have hBV : (B*V').coeff k=(B*V).coeff k := by
    have hd : X^(k+1) ∣ B*V'-B*V := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hV B
    have he := (X_pow_dvd_iff.mp hd) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,he,hAU,hBV]
  push_cast
  ring

theorem spectralPolynomialResidual_update (h ν η : ℂ) (A B U V : ℂ[X])
    (j k : ℕ) (c d : ℂ) (hk : k ≤ j) :
    (spectralPolynomialResidual h ν η A B (U+monomial (j+1) c) (V+monomial (j+1) d)).coeff k=
      (spectralPolynomialResidual h ν η A B U V).coeff k-
        if k=j then h*Complex.I*((j+1 : ℕ)*c) else 0 := by
  have hU : X^(k+1) ∣ U+monomial (j+1) c-U := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hne : j+1 ≠ i := by omega
    simp [coeff_monomial,hne]
  have hV : X^(k+1) ∣ V+monomial (j+1) d-V := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hne : j+1 ≠ i := by omega
    simp [coeff_monomial,hne]
  have he := spectralPolynomialResidual_low_difference h ν η A B U V
    (U+monomial (j+1) c) (V+monomial (j+1) d) k hU hV
  by_cases hkj : k=j
  · subst k
    simp only [coeff_monomial,ite_true, if_true,add_sub_cancel_left] at he ⊢
    linear_combination he
  · have hne : j+1 ≠ k+1 := by omega
    simp only [coeff_monomial,hne,ite_false, if_false,add_sub_cancel_left,zero_mul,mul_zero] at he
    simp only [hkj,ite_false, if_false,sub_zero]
    exact sub_eq_zero.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two normalized slow polynomial columns for the actual odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

theorem spectralOutgoingPolynomial_constant (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    (spectralOutgoingPolynomial νp νm η m P c j).1.coeff 0=c.1 ∧
      (spectralOutgoingPolynomial νp νm η m P c j).2.coeff 0=c.2 := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial]
  | succ j ih => simpa [spectralOutgoingPolynomial] using ih

theorem spectralOutgoingPolynomial_degree (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    (spectralOutgoingPolynomial νp νm η m P c j).1.natDegree ≤ j ∧
      (spectralOutgoingPolynomial νp νm η m P c j).2.natDegree ≤ j := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial]
  | succ j ih =>
    constructor
    · exact (natDegree_add_le _ _).trans
        (max_le (ih.1.trans (Nat.le_succ j)) (natDegree_monomial_le _))
    · exact (natDegree_add_le _ _).trans
        (max_le (ih.2.trans (Nat.le_succ j)) (natDegree_monomial_le _))

theorem spectralOutgoingPolynomial_residual (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    X^j ∣ (spectralPolynomialResidualPair νp νm η m P
      (spectralOutgoingPolynomial νp νm η m P c j)).1 ∧
    X^j ∣ (spectralPolynomialResidualPair νp νm η m P
      (spectralOutgoingPolynomial νp νm η m P c j)).2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : (j+1 : ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero j
    constructor
    · apply X_pow_dvd_iff.mpr
      intro k hk
      have hkj : k ≤ j := by omega
      change (spectralPolynomialResidual 1 νp η _ _ _ _).coeff k=0
      rw [spectralOutgoingPolynomial]
      rw [spectralPolynomialResidual_update _ _ _ _ _ _ _ j k _ _ hkj]
      by_cases he : k=j
      · subst k
        simp only [ite_true, if_true,one_mul]
        change (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).1.coeff j-
          Complex.I*((j+1 : ℕ)*((spectralPolynomialResidualPair νp νm η m P
            (spectralOutgoingPolynomial νp νm η m P c j)).1.coeff j/(Complex.I*(j+1 : ℕ))))=0
        field_simp [Complex.I_ne_zero,hj]
        ring
      · simp only [he,ite_false, if_false,sub_zero]
        exact X_pow_dvd_iff.mp ih.1 k (by omega)
    · apply X_pow_dvd_iff.mpr
      intro k hk
      have hkj : k ≤ j := by omega
      change (spectralPolynomialResidual (-1) νm η _ _ _ _).coeff k=0
      rw [spectralOutgoingPolynomial]
      rw [spectralPolynomialResidual_update _ _ _ _ _ _ _ j k _ _ hkj]
      by_cases he : k=j
      · subst k
        simp only [ite_true, if_true,neg_one_mul]
        change (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).2.coeff j-
          -Complex.I*((j+1 : ℕ)*((spectralPolynomialResidualPair νp νm η m P
            (spectralOutgoingPolynomial νp νm η m P c j)).2.coeff j/(-Complex.I*(j+1 : ℕ))))=0
        field_simp [Complex.I_ne_zero,hj]
        ring
      · simp only [he,ite_false, if_false,sub_zero]
        exact X_pow_dvd_iff.mp ih.2 k (by omega)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact evaluation of the circular polynomial residual and odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

theorem spectralDiagonalPolynomial_eval (m : ℕ) (P : ℂ[X]) (x : ℝ) :
    (spectralDiagonalPolynomial m P).eval (x : ℂ)=
      spectralDiagonalCoefficient m (P.eval (x : ℂ)) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval (x : ℂ)=star (P.eval (x : ℂ)) := by
    simpa only [Polynomial.coe_mapRingHom,Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (x : ℂ))
  simp only [spectralDiagonalPolynomial,spectralDiagonalCoefficient,eval_mul,eval_C,eval_pow,hc]

theorem spectralCrossPolynomial_eval (m : ℕ) (P : ℂ[X]) (x : ℝ) :
    (spectralCrossPolynomial m P).eval (x : ℂ)=
      spectralCrossCoefficient m (P.eval (x : ℂ)) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval (x : ℂ)=star (P.eval (x : ℂ)) := by
    simpa only [Polynomial.coe_mapRingHom,Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (x : ℂ))
  simp only [spectralCrossPolynomial,spectralCrossCoefficient,eval_mul,eval_C,eval_pow,hc]

theorem spectralPolynomialResidual_equation (h ν η : ℂ) (A B U V : ℂ[X]) (t : ℝ) :
    radialExteriorPolynomialFunction (radialPolynomialEuler (radialPolynomialEuler U)) t+
      (2*ν+10)*radialExteriorPolynomialFunction (radialPolynomialEuler U) t+
      (ν*(ν+10)-η)*radialExteriorPolynomialFunction U t+
      h*Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPolynomialFunction (radialPolynomialEuler U) t-
      radialExteriorPolynomialFunction A t*radialExteriorPolynomialFunction U t-
      radialExteriorPolynomialFunction B t*radialExteriorPolynomialFunction V t=
      radialExteriorPolynomialFunction (spectralPolynomialResidual h ν η A B U V) t := by
  have he : Real.exp (2*t)*Real.exp (-2*t)=1 := by
    rw [← Real.exp_add]
    simp
  have hei : (Real.exp (2*t) : ℂ)*(Real.exp (-2*t) : ℂ)=1 := by exact_mod_cast he
  simp only [radialExteriorPolynomialFunction,spectralPolynomialResidual,eval_add,eval_sub,
    eval_mul,eval_C]
  simp only [radialPolynomialEuler,eval_mul,eval_C,eval_X]
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination -h*Complex.I*U.derivative.eval (Real.exp (-2*t) : ℂ)*hei

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientScaling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact amplitude scaling of the two circular odd-power coefficients. -/

namespace DefocusingNLS

theorem spectralDiagonalCoefficient_scale (m : ℕ) (A q : ℂ) :
    spectralDiagonalCoefficient m (A*q)=(A*star A)^m*spectralDiagonalCoefficient m q := by
  simp only [spectralDiagonalCoefficient,star_mul,mul_pow]
  ring

theorem spectralCrossCoefficient_scale (m : ℕ) (hm : 1 ≤ m) (A q : ℂ) :
    spectralCrossCoefficient m (A*q)*star A=
      (A*star A)^m*A*spectralCrossCoefficient m q := by
  have hs : (star A)^(m-1)*star A=(star A)^m := by
    rw [← pow_succ]
    congr 1
    omega
  calc
    _ = A^m*((star A)^(m-1)*star A)*A*
        ((m : ℂ)*q^(m+1)*(star q)^(m-1)) := by
      simp only [spectralCrossCoefficient,star_mul,mul_pow,pow_succ]
      ring
    _ = (A*star A)^m*A*spectralCrossCoefficient m q := by
      rw [hs,mul_pow]
      unfold spectralCrossCoefficient
      ring

theorem spectralCircularCoefficient_scale (m : ℕ) (hm : 1 ≤ m)
    (A L q v w s : ℂ) (hA : (A*star A)^m=s) :
    spectralDiagonalCoefficient m (A*q)*(A*L*v)+
      spectralCrossCoefficient m (A*q)*(star A*L*w)=
        A*L*s*(spectralDiagonalCoefficient m q*v+spectralCrossCoefficient m q*w) := by
  have hd := spectralDiagonalCoefficient_scale m A q
  have hc := spectralCrossCoefficient_scale m hm A q
  rw [hA] at hd hc
  calc
    _ = (s*spectralDiagonalCoefficient m q)*(A*L*v)+
        (spectralCrossCoefficient m (A*q)*star A)*(L*w) := by rw [hd]; ring
    _ = _ := by rw [hc]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Returning a normalized circular spectral solution to the physical radial variable. -/

namespace DefocusingNLS

theorem spectralPhysicalJet_hasDerivAt (h ν η : ℂ) (Y : ℝ → ℂ × ℂ)
    (r : ℝ) (hr : 0 < r) (F : ℂ)
    (hY : HasDerivAt Y ((Y (Real.log r)).2,
      -(2*ν+10)*(Y (Real.log r)).2-(ν*(ν+10)-η)*(Y (Real.log r)).1-
        h*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2+F) (Real.log r)) :
    HasDerivAt (spectralPhysicalJet ν Y)
      ((spectralPhysicalJet ν Y r).2,
        -(11/(r : ℂ)+h*Complex.I*(r : ℂ)/2)*(spectralPhysicalJet ν Y r).2-
          (-h*Complex.I*ν/2-η/(r : ℂ)^2)*(spectralPhysicalJet ν Y r).1+
          Complex.exp (ν*(Real.log r : ℂ))/(r : ℂ)^2*F) r := by
  let A := Complex.exp (ν*(Real.log r : ℂ))
  let f := (Y (Real.log r)).1
  let g := (Y (Real.log r)).2
  let g' := -(2*ν+10)*g-(ν*(ν+10)-η)*f-
    h*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*g+F
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog := Real.hasDerivAt_log hr.ne'
  have hA := (hlog.ofReal_comp.const_mul ν).cexp
  have hf := hY.fst
  have hg := hY.snd
  change HasDerivAt (fun t => (Y t).1) g (Real.log r) at hf
  change HasDerivAt (fun t => (Y t).2) g' (Real.log r) at hg
  have hfr : HasDerivAt (fun t => (Y (Real.log t)).1) (g/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using
      hf.scomp r hlog
  have hgr : HasDerivAt (fun t => (Y (Real.log t)).2) (g'/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using
      hg.scomp r hlog
  have hfac : HasDerivAt (fun t : ℝ => Complex.exp (ν*(Real.log t : ℂ))/(t : ℂ))
      (A*(ν-1)/(r : ℂ)^2) r := by
    refine (hA.div (hasDerivAt_id r).ofReal_comp hrC).congr_deriv (Eq.symm ?_)
    · dsimp only [A,id_eq]
      push_cast
      field_simp
  have hvalue : HasDerivAt (fun t => Complex.exp (ν*(Real.log t : ℂ))*(Y (Real.log t)).1)
      (A/(r : ℂ)*(ν*f+g)) r := by
    apply (hA.mul hfr).congr_deriv
    change A*(ν*(r⁻¹ : ℝ))*f+A*(g/(r : ℂ)) = _
    push_cast
    field_simp
  have hh := hvalue.prodMk (hfac.mul ((hfr.const_mul ν).add hgr))
  apply hh.congr_deriv
  apply Prod.ext
  · rfl
  · have hexp : Real.exp (2*Real.log r)=r^2 := by
      rw [two_mul,Real.exp_add,Real.exp_log hr]
      ring
    change A*(ν-1)/(r : ℂ)^2*(ν*f+g)+(A/(r : ℂ))*(ν*(g/(r : ℂ))+g'/(r : ℂ)) = _
    dsimp only [spectralPhysicalJet]
    change _=-(11/(r : ℂ)+h*Complex.I*(r : ℂ)/2)*(A/(r : ℂ)*(ν*f+g))-
      (-h*Complex.I*ν/2-η/(r : ℂ)^2)*(A*f)+A/(r : ℂ)^2*F
    dsimp only [g']
    rw [hexp]
    push_cast
    field_simp
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalCoupling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact recovery of the coupled physical spectral equation from its normalized system. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalPair_hasDerivAt (μ lam η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ → ℂ) (Y : ℝ → E₄) (r : ℝ) (hr : 0 < r)
    (hscale : (Complex.exp (μ*(Real.log r : ℂ))*
      star (Complex.exp (μ*(Real.log r : ℂ))))^m=1/(r : ℂ)^2)
    (hY : HasDerivAt Y (circularLeadingField (Real.log r) (Y (Real.log r))+
      circularBoundedField (μ-2*lam) (star μ-2*lam) η m (q (Real.log r))
        (Y (Real.log r))) (Real.log r)) :
    HasDerivAt (spectralPhysicalPair (μ-2*lam) (star μ-2*lam) Y)
      (spectralPhysicalCircularField (μ-2*lam) (star μ-2*lam) η m
        (Complex.exp (μ*(Real.log r : ℂ))*q (Real.log r)) r
        (spectralPhysicalPair (μ-2*lam) (star μ-2*lam) Y r)) r := by
  let A := Complex.exp (μ*(Real.log r : ℂ))
  let L := Complex.exp ((-2*lam)*(Real.log r : ℂ))
  have hp : Complex.exp ((μ-2*lam)*(Real.log r : ℂ))=A*L := by
    dsimp only [A,L]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hmexp : Complex.exp ((star μ-2*lam)*(Real.log r : ℂ))=star A*L := by
    dsimp only [A,L]
    rw [Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_ofReal]
    ring
  let Fp := spectralDiagonalCoefficient m (q (Real.log r))*(Y (Real.log r)).1.1+
    spectralCrossCoefficient m (q (Real.log r))*(Y (Real.log r)).2.1
  let Fm := star (spectralDiagonalCoefficient m (q (Real.log r)))*(Y (Real.log r)).2.1+
    star (spectralCrossCoefficient m (q (Real.log r)))*(Y (Real.log r)).1.1
  have hdP : HasDerivAt (fun t => (Y t).1)
      ((Y (Real.log r)).1.2,-(2*(μ-2*lam)+10)*(Y (Real.log r)).1.2-
      ((μ-2*lam)*((μ-2*lam)+10)-η)*(Y (Real.log r)).1.1-
      (1 : ℂ)*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).1.2+Fp)
      (Real.log r) := by
    apply ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt
      (Real.log r) hY).congr_deriv
    rw [ContinuousLinearMap.coe_fst']
    apply Prod.ext
    · exact zero_add _
    · change -Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).1.2+
        (-(2*(μ-2*lam)+10)*(Y (Real.log r)).1.2-
          ((μ-2*lam)*((μ-2*lam)+10)-η)*(Y (Real.log r)).1.1+
          spectralDiagonalCoefficient m (q (Real.log r))*(Y (Real.log r)).1.1+
          spectralCrossCoefficient m (q (Real.log r))*(Y (Real.log r)).2.1)=_
      dsimp only [Fp]
      ring
  have hdM : HasDerivAt (fun t => (Y t).2)
      ((Y (Real.log r)).2.2,-(2*(star μ-2*lam)+10)*(Y (Real.log r)).2.2-
      ((star μ-2*lam)*((star μ-2*lam)+10)-η)*(Y (Real.log r)).2.1-
      (-1 : ℂ)*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2.2+Fm)
      (Real.log r) := by
    apply ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt
      (Real.log r) hY).congr_deriv
    rw [ContinuousLinearMap.coe_snd']
    apply Prod.ext
    · exact zero_add _
    · change Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2.2+
        (-(2*(star μ-2*lam)+10)*(Y (Real.log r)).2.2-
          ((star μ-2*lam)*((star μ-2*lam)+10)-η)*(Y (Real.log r)).2.1+
          star (spectralDiagonalCoefficient m (q (Real.log r)))*(Y (Real.log r)).2.1+
          star (spectralCrossCoefficient m (q (Real.log r)))*(Y (Real.log r)).1.1)=_
      dsimp only [Fm]
      ring
  have hsp := spectralCircularCoefficient_scale m hm A L (q (Real.log r))
    (Y (Real.log r)).1.1 (Y (Real.log r)).2.1 (1/(r : ℂ)^2) hscale
  have hsm := congrArg star (spectralCircularCoefficient_scale m hm A (star L)
    (q (Real.log r)) (star (Y (Real.log r)).2.1) (star (Y (Real.log r)).1.1)
    (1/(r : ℂ)^2) hscale)
  have hrs : star (1/(r : ℂ)^2)=1/(r : ℂ)^2 := by simp
  simp only [star_add,star_mul,star_star,hrs] at hsm
  apply ((spectralPhysicalJet_hasDerivAt 1 (μ-2*lam) η _ r hr Fp hdP).prodMk
    (spectralPhysicalJet_hasDerivAt (-1) (star μ-2*lam) η _ r hr Fm hdM)).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · dsimp only [spectralPhysicalPair,spectralPhysicalCircularField,spectralPhysicalJet,Fp]
    rw [hp,hmexp]
    dsimp only [A] at hsp ⊢
    simp only [one_mul]
    linear_combination -hsp
  · rfl
  · dsimp only [spectralPhysicalPair,spectralPhysicalCircularField,spectralPhysicalJet,Fm]
    rw [hp,hmexp]
    dsimp only [A] at hsm ⊢
    linear_combination -hsm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth exterior regularity of projected eigenfunctions

The C² angular coefficients satisfy a smooth first-order system away from
zero. The ODE regularity theorem supplies all higher derivatives.
-/

open Set
open scoped ContDiff

namespace DefocusingNLS

local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem harmonicRadialState_hasDerivAt (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (eta lam : ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (heq : IsHarmonicRadialEigenpair a b m Q eta lam f g) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (harmonicRadialState f g)
      (spectralPhysicalCircularField (-2 * (a : ℂ) + 2 * Complex.I * (b : ℂ) - 2 * lam)
        (-2 * (a : ℂ) - 2 * Complex.I * (b : ℂ) - 2 * lam) eta m (Q r) r
        (harmonicRadialState f g r)) r := by
  have hfd := ((hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable one_ne_zero r).hasDerivAt
  have hgd := ((hg.deriv' : ContDiff ℝ 1 (deriv g)).differentiable one_ne_zero r).hasDerivAt
  have hd := (((hf.differentiable (by norm_num) r).hasDerivAt.prodMk hfd).prodMk
    ((hg.differentiable (by norm_num) r).hasDerivAt.prodMk hgd))
  apply hd.congr_deriv
  obtain ⟨hp, hm⟩ := heq r hr
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · dsimp only [harmonicRadialState, spectralPhysicalCircularField,
      spectralDiagonalCoefficient, spectralCrossCoefficient]
    push_cast at hp ⊢
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) Complex.I * hp
  · rfl
  · dsimp only [harmonicRadialState, spectralPhysicalCircularField,
      spectralDiagonalCoefficient, spectralCrossCoefficient]
    push_cast at hm ⊢
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) -Complex.I * hm

theorem spectralPhysicalCircularField_contDiffOn (νp νm eta : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (s : Set ℝ) (hQ : ContDiffOn ℝ ∞ Q s)
    (hs : ∀ r ∈ s, r ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E₄ =>
      spectralPhysicalCircularField νp νm eta m (Q p.1) p.1 p.2) (s ×ˢ univ) := by
  have hr : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => (p.1 : ℂ)) (s ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn contDiff_fst.contDiffOn
  have hq : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => Q p.1) (s ×ˢ univ) :=
    hQ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hr0 (p : ℝ × E₄) (hp : p ∈ s ×ˢ univ) : (p.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hs p.1 hp.1)
  have h11 : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => 11 / (p.1 : ℂ)) (s ×ˢ univ) := by
    simpa only [div_eq_mul_inv] using
      (contDiffOn_const.mul (hr.inv hr0) : ContDiffOn ℝ ∞
        (fun p : ℝ × E₄ => 11 * (p.1 : ℂ)⁻¹) (s ×ˢ univ))
  have hη : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => eta / (p.1 : ℂ) ^ 2) (s ×ˢ univ) := by
    simpa only [div_eq_mul_inv] using
      (contDiffOn_const.mul ((hr.pow 2).inv (fun p hp => pow_ne_zero 2 (hr0 p hp))) :
        ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => eta * ((p.1 : ℂ) ^ 2)⁻¹) (s ×ˢ univ))
  have hI : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => Complex.I * (p.1 : ℂ) / 2)
      (s ×ˢ univ) := (contDiffOn_const.mul hr).div_const (2 : ℂ)
  have hqs : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => star (Q p.1)) (s ×ˢ univ) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hq
  have hD := ((contDiffOn_const.mul (hq.pow m)).mul (hqs.pow m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E₄ =>
      ((m + 1 : ℕ) : ℂ) * Q p.1 ^ m * star (Q p.1) ^ m) (s ×ˢ univ))
  have hC := ((contDiffOn_const.mul (hq.pow (m + 1))).mul (hqs.pow (m - 1)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E₄ =>
      (m : ℂ) * Q p.1 ^ (m + 1) * star (Q p.1) ^ (m - 1)) (s ×ˢ univ))
  have hDs := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hD
  have hCs := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hC
  have hf₀ : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.1.1) (s ×ˢ univ) := by fun_prop
  have hf₁ : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.1.2) (s ×ˢ univ) := by fun_prop
  have hg₀ : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.2.1) (s ×ˢ univ) := by fun_prop
  have hg₁ : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.2.2) (s ×ˢ univ) := by fun_prop
  exact (hf₁.prodMk ((((h11.add hI).neg.mul hf₁).sub
    ((contDiffOn_const.sub hη).mul hf₀)).add (hD.mul hf₀) |>.add (hC.mul hg₀))).prodMk
    (hg₁.prodMk ((((h11.sub hI).neg.mul hg₁).sub
    ((contDiffOn_const.sub hη).mul hg₀)).add (hDs.mul hg₀) |>.add (hCs.mul hf₀)))

theorem harmonicRadialEigenpair_contDiffOn (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (eta lam : ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (heq : IsHarmonicRadialEigenpair a b m Q eta lam f g)
    (R : ℝ) (hR : 0 ≤ R) (hQ : ContDiffOn ℝ ∞ Q (Ioi R)) :
    ContDiffOn ℝ ∞ f (Ioi R) ∧ ContDiffOn ℝ ∞ g (Ioi R) := by
  have hstate : ContDiffOn ℝ ∞ (harmonicRadialState f g) (Ioi R) := by
    intro r hr
    simp only [mem_Ioi] at hr
    let α := (R + r) / 2
    let β := r + 1
    have hα : R < α := by dsimp only [α] <;> linarith
    have hαr : α < r := by dsimp only [α] <;> linarith
    have hrβ : r < β := by dsimp only [β] <;> linarith
    have hsub : Icc α β ⊆ Ioi R := fun t ht => hα.trans_le ht.1
    have hv : ContDiffOn ℝ ∞ (harmonicRadialState f g) (Icc α β) := by
      apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
        (f := fun t U => spectralPhysicalCircularField
          (-2 * (a : ℂ) + 2 * Complex.I * (b : ℂ) - 2 * lam)
          (-2 * (a : ℂ) - 2 * Complex.I * (b : ℂ) - 2 * lam) eta m (Q t) t U)
        (u := (univ : Set E₄))
      · exact spectralPhysicalCircularField_contDiffOn _ _ eta m Q _ (hQ.mono hsub)
          (fun t ht => (hR.trans_lt (hsub ht)).ne')
      · intro t ht
        exact (harmonicRadialState_hasDerivAt a b m Q f g eta lam hf hg heq t
          (hR.trans_lt (hsub ht))).hasDerivWithinAt
      · exact fun _ _ => mem_univ _
    exact (hv.contDiffAt (Icc_mem_nhds hαr hrβ)).contDiffWithinAt
  exact ⟨hstate.fst.fst, hstate.snd.fst⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFiniteUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward uniqueness on a finite radial annulus, used for regular spectral columns. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectral_zero_on_annulus (Z Z' : ℝ → E₄) (L R B : ℝ)
    (hZ : ContinuousOn Z (Icc L R))
    (hD : ∀ r ∈ Icc L R, HasDerivAt Z (Z' r) r)
    (hB : ∀ r ∈ Icc L R, ‖Z' r‖ ≤ B*‖Z r‖)
    (hz : Z R=0) (r : ℝ) (hr : r ∈ Icc L R) : Z r=0 := by
  let V : ℝ → E₄ := fun t => Z (R-t)
  let V' : ℝ → E₄ := fun t => -Z' (R-t)
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (R-r)) : R-t ∈ Icc L R := by
    constructor <;> linarith [hr.1,ht.1,ht.2]
  have hc : ContinuousOn V (Icc 0 (R-r)) := hZ.comp
    (continuous_const.sub continuous_id).continuousOn hmem
  have hd : ∀ t ∈ Ico 0 (R-r), HasDerivWithinAt V (V' t) (Ici t) t := by
    intro t ht
    have hh := (hD (R-t) (hmem t ⟨ht.1,ht.2.le⟩)).scomp t ((hasDerivAt_id t).const_sub R)
    simpa only [V,V',Function.comp_def,neg_one_smul] using! hh.hasDerivWithinAt
  have hb : ∀ t ∈ Ico 0 (R-r), ‖V' t‖ ≤ B*‖V t‖+0 := by
    intro t ht
    simpa only [V,V',norm_neg,add_zero] using hB (R-t) (hmem t ⟨ht.1,ht.2.le⟩)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (show ‖V 0‖ ≤ 0 by simp [V,hz]) hb (R-r) ⟨by linarith [hr.2],le_rfl⟩
  have he : gronwallBound 0 B 0 (R-r)=0 := by
    by_cases hB0 : B=0 <;> simp [gronwallBound,hB0]
  rw [sub_zero,he] at h
  apply norm_le_zero_iff.mp
  simpa only [V,sub_sub_cancel] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRegularUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniqueness of the regular four-component equation on an annulus away from zero. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem fourTerm_bound (k A B c u v w : ℂ) (M : ℝ)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖-k*u+A*v+B*w-c*v‖ ≤ (‖k‖+‖A‖+‖B‖+‖c‖)*M := by
  calc
    _ ≤ (‖-k*u‖+‖A*v‖+‖B*w‖)+‖c*v‖ :=
      (norm_sub_le _ _).trans (add_le_add norm_add₃_le le_rfl)
    _ = ‖k‖*‖u‖+‖A‖*‖v‖+‖B‖*‖w‖+‖c‖*‖v‖ := by simp only [norm_mul,norm_neg]
    _ ≤ ‖k‖*M+‖A‖*M+‖B‖*M+‖c‖*M := by gcongr
    _ = _ := by ring

theorem spectralRegularField_norm (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (Z : E₄) :
    ‖spectralRegularField d A B cp cm r Z‖ ≤ spectralRegularFieldBound d A B cp cm r*‖Z‖ := by
  have hpv := (norm_fst_le Z.1).trans (norm_fst_le Z)
  have hpd := (norm_snd_le Z.1).trans (norm_fst_le Z)
  have hmv := (norm_fst_le Z.2).trans (norm_snd_le Z)
  have hmd := (norm_snd_le Z.2).trans (norm_snd_le Z)
  have hp := fourTerm_bound ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2)
    A B cp Z.1.2 Z.1.1 Z.2.1 ‖Z‖ hpd hpv hmv
  have hm := fourTerm_bound ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)
    (star A) (star B) cm Z.2.2 Z.2.1 Z.1.1 ‖Z‖ hmd hmv hpv
  simp only [norm_star] at hm
  have hb : 1 ≤ spectralRegularFieldBound d A B cp cm r := by
    unfold spectralRegularFieldBound
    linarith [norm_nonneg ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2),
      norm_nonneg ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2),
      norm_nonneg A,norm_nonneg B,norm_nonneg cp,norm_nonneg cm]
  apply max_le <;> apply max_le
  · exact hpd.trans (le_mul_of_one_le_left (norm_nonneg Z) hb)
  · exact hp.trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
      unfold spectralRegularFieldBound
      linarith [norm_nonneg ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2),norm_nonneg cm])
  · exact hmd.trans (le_mul_of_one_le_left (norm_nonneg Z) hb)
  · have he : -((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star B*Z.1.1+star A*Z.2.1-cm*Z.2.1=
      -((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star A*Z.2.1+star B*Z.1.1-cm*Z.2.1 := by ring
    change ‖-((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star B*Z.1.1+star A*Z.2.1-cm*Z.2.1‖ ≤ _
    rw [he]
    exact hm.trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
      unfold spectralRegularFieldBound
      linarith [norm_nonneg ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2),norm_nonneg cp])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HarmonicRadialNonvanishing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero classical harmonic eigenmode cannot vanish on an origin interval. -/

open Set Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalCircularField_regular (νp νm η : ℂ) (m : ℕ)
    (Q : ℂ) (r : ℝ) (Z : E₄) :
    spectralPhysicalCircularField νp νm η m Q r Z=
      spectralRegularField 11 (spectralDiagonalCoefficient m Q) (spectralCrossCoefficient m Q)
        (-Complex.I*νp/2-η/(r : ℂ)^2) (Complex.I*νm/2-η/(r : ℂ)^2) r Z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralPhysicalCircularField,spectralRegularField] <;> ring

theorem spectralPhysicalCircularField_bounded_on (νp νm η : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (L R : ℝ) (hL : 0 < L) (hQ : ContinuousOn Q (Icc L R)) :
    ∃ C : ℝ, ∀ r ∈ Icc L R, ∀ Z : E₄,
      ‖spectralPhysicalCircularField νp νm η m (Q r) r Z‖ ≤ C*‖Z‖ := by
  have hr : ContinuousOn (fun r : ℝ => (r : ℂ)) (Icc L R) := Complex.continuous_ofReal.continuousOn
  have hn (r : ℝ) (hr : r ∈ Icc L R) : (r : ℂ) ≠ 0 := by exact_mod_cast (hL.trans_le hr.1).ne'
  have hk : ContinuousOn (fun r : ℝ => 11/(r : ℂ)) (Icc L R) := continuousOn_const.div hr hn
  have hi : ContinuousOn (fun r : ℝ => Complex.I*(r : ℂ)/2) (Icc L R) := by fun_prop
  have he : ContinuousOn (fun r : ℝ => η/(r : ℂ)^2) (Icc L R) :=
    continuousOn_const.div (hr.pow 2) (fun r hr => pow_ne_zero _ (hn r hr))
  have hD : ContinuousOn (fun r => spectralDiagonalCoefficient m (Q r)) (Icc L R) := by
    unfold spectralDiagonalCoefficient
    fun_prop
  have hC : ContinuousOn (fun r => spectralCrossCoefficient m (Q r)) (Icc L R) := by
    unfold spectralCrossCoefficient
    fun_prop
  have hb : ContinuousOn (fun r => spectralRegularFieldBound 11
      (spectralDiagonalCoefficient m (Q r)) (spectralCrossCoefficient m (Q r))
      (-Complex.I*νp/2-η/(r : ℂ)^2) (Complex.I*νm/2-η/(r : ℂ)^2) r) (Icc L R) := by
    unfold spectralRegularFieldBound
    exact ((((((continuousOn_const.add (hk.add hi).norm).add (hk.sub hi).norm).add
      hD.norm).add hC.norm).add (continuousOn_const.sub he).norm).add
      (continuousOn_const.sub he).norm)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine ⟨C,fun r hr Z => ?_⟩
  rw [spectralPhysicalCircularField_regular]
  apply (spectralRegularField_norm 11 _ _ _ _ r Z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinMatrix
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing Robin operator obtained from two value/derivative columns.
Only the nonzero value determinant is needed for the local construction. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTwoColumns_apply (u v z : ℂ × ℂ) :
    spectralTwoColumns u v z=z.1 • u+z.2 • v := rfl

theorem spectralValueInverse_apply_columns (u v z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralValueInverse u v (spectralTwoColumns u v z)=z := by
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rcases z with ⟨x,y⟩
  change a*d-c*b ≠ 0 at h
  apply Prod.ext
  · change (a*d-c*b)⁻¹*((x*a+y*b)*d+(x*c+y*d)*(-b))=x
    field_simp [h]
    ring
  · change (a*d-c*b)⁻¹*((x*a+y*b)*(-c)+(x*c+y*d)*a)=y
    field_simp [h]
    ring

theorem spectralRobinOperator_columns (u v du dv z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralRobinOperator u v du dv (spectralTwoColumns u v z)=spectralTwoColumns du dv z := by
  rw [spectralRobinOperator,ContinuousLinearMap.comp_apply,spectralValueInverse_apply_columns u v z h]

theorem spectralTwoColumns_analyticAt (u v : ℂ → ℂ × ℂ) (z : ℂ)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => spectralTwoColumns (u w) (v w)) z := by
  exact (((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
    (ContinuousLinearMap.fst ℂ ℂ ℂ)).analyticAt (u z)).comp hu).add
    (((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
      (ContinuousLinearMap.snd ℂ ℂ ℂ)).analyticAt (v z)).comp hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialDefect
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact transverse defect of the outgoing value plane

The two-channel second-order equation gives a closed first-order equation
for `U' - A U` whenever `A` satisfies its Riccati identity. This is the
starting point for excluding a transverse component using the actual
top-derivative L² bound.
-/

open Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousPair_fst_hasDerivAt {u : ℝ → V} {v : V} {r : ℝ}
    (h : HasDerivAt u v r) : HasDerivAt (fun t => (u t).1) v.1 r :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r h

theorem homogeneousPair_snd_hasDerivAt {u : ℝ → V} {v : V} {r : ℝ}
    (h : HasDerivAt u v r) : HasDerivAt (fun t => (u t).2) v.2 r :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r h

theorem homogeneousRadial_acceleration (νp νm eta : ℂ) (m : ℕ) (Q : ℂ)
    (r : ℝ) (z : (ℂ × ℂ) × (ℂ × ℂ)) :
    ((spectralPhysicalCircularField νp νm eta m Q r z).1.2,
      (spectralPhysicalCircularField νp νm eta m Q r z).2.2) =
      -homogeneousRadialDamping r (z.1.2, z.2.2) -
        homogeneousRadialStiffness νp νm eta m Q r (z.1.1, z.2.1) := by
  apply Prod.ext <;>
    simp only [homogeneousRadialDamping, homogeneousRadialStiffness,
      spectralTwoColumns_apply, spectralPhysicalCircularField, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals ring

theorem homogeneousComplexOperator_hasDerivAt_apply
    (A : ℝ → End) (A' : End) (u : ℝ → V) (u' : V) (r : ℝ)
    (hA : HasDerivAt A A' r) (hu : HasDerivAt u u' r) :
    HasDerivAt (fun t => A t (u t)) (A' (u r) + A r u') r := by
  have hAr := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hA
  simpa only [ContinuousLinearMap.coe_restrict_scalarsL',
    Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using hAr.clm_apply hu

theorem homogeneousRadialDefect_hasDerivAt
    (B C : End) (A : ℝ → End) (u v : ℝ → V) (r : ℝ)
    (hu : HasDerivAt u (v r) r)
    (hv : HasDerivAt v (-B (v r) - C (u r)) r)
    (hA : HasDerivAt A (-B * A r - C - A r * A r) r) :
    HasDerivAt (homogeneousRadialDefect A u v)
      (-(B + A r) (homogeneousRadialDefect A u v r)) r := by
  apply (hv.sub (homogeneousComplexOperator_hasDerivAt_apply A _ u _ r hA hu)).congr_deriv
  simp only [homogeneousRadialDefect, sub_apply, neg_apply, add_apply,
    mul_apply_eq_comp, map_sub]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEulerRecurrence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact finite recurrence for high physical radial derivatives

In logarithmic radius the falling Euler derivatives are represented by two
operator rows. This is an identity for the original second-order equation,
not an asymptotic ansatz for a fast solution.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousEulerRows_smooth (B C : ℝ → End) (L : ℝ)
    (hB : ContDiffOn ℝ ∞ B (Ioi L)) (hC : ContDiffOn ℝ ∞ C (Ioi L)) (n : ℕ) :
    ContDiffOn ℝ ∞ (homogeneousEulerRows B C n).1 (Ioi L) ∧
      ContDiffOn ℝ ∞ (homogeneousEulerRows B C n).2 (Ioi L) := by
  induction n with
  | zero => exact ⟨contDiffOn_const, contDiffOn_const⟩
  | succ n ih =>
      exact ⟨((ih.1.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).sub (ih.1.const_smul _)).sub
          (ih.2.mul hC),
        ((ih.1.add (ih.2.deriv_of_isOpen isOpen_Ioi (by simp))).sub
          (ih.2.const_smul _)).sub (ih.2.mul hB)⟩

theorem homogeneousEulerRows_identity (B C : ℝ → End) (F G : ℝ → V) (L : ℝ)
    (hB : ContDiffOn ℝ ∞ B (Ioi L)) (hC : ContDiffOn ℝ ∞ C (Ioi L))
    (hF : ∀ t, L < t → HasDerivAt F (G t) t)
    (hG : ∀ t, L < t → HasDerivAt G (-B t (G t) - C t (F t)) t) (n : ℕ) :
    ∀ t, L < t → homogeneousEulerDeriv F n t =
      (homogeneousEulerRows B C n).1 t (F t) +
        (homogeneousEulerRows B C n).2 t (G t) := by
  induction n with
  | zero => intro t ht; simp [homogeneousEulerDeriv, homogeneousEulerRows]
  | succ n ih =>
      intro t ht
      let S := (homogeneousEulerRows B C n).1
      let T := (homogeneousEulerRows B C n).2
      obtain ⟨hS, hT⟩ := homogeneousEulerRows_smooth B C L hB hC n
      have hSd : HasDerivAt S (deriv S t) t :=
        ((hS t ht).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hTd : HasDerivAt T (deriv T t) t :=
        ((hT t ht).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hEq : homogeneousEulerDeriv F n =ᶠ[𝓝 t]
          (fun s => S s (F s) + T s (G s)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih s hs
      have hd := ((homogeneousComplexOperator_hasDerivAt_apply S _ F _ t hSd (hF t ht)).add
        (homogeneousComplexOperator_hasDerivAt_apply T _ G _ t hTd (hG t ht))).congr_of_eventuallyEq
          hEq
      change deriv (homogeneousEulerDeriv F n) t - (n : ℝ) •
        homogeneousEulerDeriv F n t = _
      rw [hd.deriv, ih t ht]
      change _ = (deriv S t - (n : ℝ) • S t - T t * C t) (F t) +
        (S t + deriv T t - (n : ℝ) • T t - T t * B t) (G t)
      simp only [sub_apply, add_apply, smul_apply, mul_apply_eq_comp,
        map_sub, map_neg, smul_add, S, T]
      abel

/-- At each derivative order the value-row remainder is exactly the
corresponding derivative of the two outgoing columns. -/
theorem homogeneousEulerRows_outgoing_remainder
    (B C : ℝ → End) (u v du dv : ℝ → V) (L : ℝ)
    (hB : ContDiffOn ℝ ∞ B (Ioi L)) (hC : ContDiffOn ℝ ∞ C (Ioi L))
    (hu : ∀ t, L < t → HasDerivAt u (du t) t)
    (hv : ∀ t, L < t → HasDerivAt v (dv t) t)
    (hdu : ∀ t, L < t → HasDerivAt du (-B t (du t) - C t (u t)) t)
    (hdv : ∀ t, L < t → HasDerivAt dv (-B t (dv t) - C t (v t)) t)
    (n : ℕ) (t : ℝ) (ht : L < t) (hdet : spectralValueDet (u t) (v t) ≠ 0) :
    (homogeneousEulerRows B C n).1 t +
        (homogeneousEulerRows B C n).2 t * spectralRobinOperator (u t) (v t) (du t) (dv t) =
      spectralTwoColumns (homogeneousEulerDeriv u n t) (homogeneousEulerDeriv v n t) *
        spectralValueInverse (u t) (v t) := by
  let S := (homogeneousEulerRows B C n).1 t
  let T := (homogeneousEulerRows B C n).2 t
  let A := spectralRobinOperator (u t) (v t) (du t) (dv t)
  have hArF : A * spectralTwoColumns (u t) (v t) = spectralTwoColumns (du t) (dv t) := by
    apply ContinuousLinearMap.ext
    intro z
    exact spectralRobinOperator_columns (u t) (v t) (du t) (dv t) z hdet
  have hleft : (S + T * A) * spectralTwoColumns (u t) (v t) =
      spectralTwoColumns (homogeneousEulerDeriv u n t) (homogeneousEulerDeriv v n t) := by
    rw [add_mul, mul_assoc, hArF]
    apply ContinuousLinearMap.ext
    intro z
    simp only [add_apply, mul_apply_eq_comp, spectralTwoColumns_apply, map_add, map_smul]
    rw [homogeneousEulerRows_identity B C u du L hB hC hu hdu n t ht,
      homogeneousEulerRows_identity B C v dv L hB hC hv hdv n t ht]
    simp only [S, T, smul_add]
    abel
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := LinearMap.surjective_of_injective
    (f := (spectralTwoColumns (u t) (v t)).toLinearMap)
    (show Function.Injective (spectralTwoColumns (u t) (v t)) from
      (show Function.LeftInverse (spectralValueInverse (u t) (v t))
        (spectralTwoColumns (u t) (v t)) from
        fun z => spectralValueInverse_apply_columns (u t) (v t) z hdet).injective) x
  change ((S + T * A) * spectralTwoColumns (u t) (v t)) z = _
  rw [hleft]
  exact congrArg (spectralTwoColumns (homogeneousEulerDeriv u n t)
    (homogeneousEulerDeriv v n t)) (spectralValueInverse_apply_columns (u t) (v t) z hdet).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogJetBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Logarithmic bounds for the actual radial ODE coefficient recurrence

Differentiation in logarithmic radius preserves an exponential order. This
small calculus is used for the finite recurrence of high radial derivatives.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

namespace HasLogJetBound

variable {σ τ : ℝ} {f g : ℝ → A}

theorem mono (hf : HasLogJetBound σ f) (hστ : σ ≤ τ) : HasLogJetBound τ f := by
  refine ⟨hf.smooth, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hστ ht0)) hC)

theorem const (c : A) : HasLogJetBound 0 (fun _ : ℝ => c) := by
  refine ⟨⟨0, contDiffOn_const⟩, ?_⟩
  intro k
  refine ⟨‖c‖, norm_nonneg _, Filter.Eventually.of_forall ?_⟩
  intro t
  by_cases hk : k = 0
  · subst k
    simp
  · simp [iteratedDeriv_const, hk]

theorem zero (σ : ℝ) : HasLogJetBound σ (fun _ : ℝ => (0 : A)) := by
  refine ⟨⟨0, contDiffOn_const⟩, ?_⟩
  intro k
  exact ⟨0, le_rfl, Filter.Eventually.of_forall (fun t => by simp)⟩

theorem exponential (σ : ℝ) (c : A) :
    HasLogJetBound σ (fun t : ℝ => Real.exp (σ * t) • c) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (σ * t) • c) :=
    (contDiff_const.mul contDiff_id).exp.smul contDiff_const
  have hd (k : ℕ) : iteratedDeriv k (fun t : ℝ => Real.exp (σ * t) • c) =
      fun t => σ ^ k • (Real.exp (σ * t) • c) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [iteratedDeriv_succ, ih]
        funext t
        have hh := ((((hasDerivAt_id t).const_mul σ).exp).smul_const c).const_smul (σ ^ k)
        change HasDerivAt (fun s : ℝ => σ ^ k • (Real.exp (σ * s) • c)) _ t at hh
        rw [hh.deriv]
        simp only [id_eq, mul_one, smul_smul, pow_succ]
        congr 1
        ring
  refine ⟨⟨0, hs.contDiffOn⟩, ?_⟩
  intro k
  refine ⟨‖σ‖ ^ k * ‖c‖, mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _),
    Filter.Eventually.of_forall ?_⟩
  intro t
  rw [hd]
  simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (by ring)

theorem neg (hf : HasLogJetBound σ f) : HasLogJetBound σ (fun t => -f t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  refine ⟨⟨L, hL.neg⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  exact ⟨C, hC, by simpa only [iteratedDeriv_fun_neg, norm_neg] using hb⟩

theorem add (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => f t + g t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  obtain ⟨M, hM⟩ := hg.smooth
  have hLf : ContDiffOn ℝ ∞ f (Ioi (max L M)) :=
    hL.mono (Ioi_subset_Ioi (le_max_left _ _))
  have hMg : ContDiffOn ℝ ∞ g (Ioi (max L M)) :=
    hM.mono (Ioi_subset_Ioi (le_max_right _ _))
  refine ⟨⟨max L M, hLf.add hMg⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  obtain ⟨D, hD, hd⟩ := hg.bound k
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hb, hd, eventually_gt_atTop (max L M)] with t ht hu htm
  rw [iteratedDeriv_fun_add
    (((hLf t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (((hMg t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans ((add_le_add ht hu).trans_eq (by ring))

theorem sub (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem deriv (hf : HasLogJetBound σ f) : HasLogJetBound σ (deriv f) := by
  obtain ⟨L, hL⟩ := hf.smooth
  refine ⟨⟨L, hL.deriv_of_isOpen isOpen_Ioi (by simp)⟩, ?_⟩
  intro k
  simpa only [← iteratedDeriv_succ'] using hf.bound (k + 1)

theorem smul (hf : HasLogJetBound σ f) (c : ℝ) :
    HasLogJetBound σ (fun t => c • f t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  refine ⟨⟨L, hL.const_smul c⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hb] with t ht
  simpa only [iteratedDeriv_fun_const_smul_field, norm_smul, mul_assoc] using
    mul_le_mul_of_nonneg_left ht (norm_nonneg c)

end HasLogJetBound

namespace HasLogJetBound

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
variable {σ τ : ℝ} {f g : ℝ → R}

theorem mul (hf : HasLogJetBound σ f) (hg : HasLogJetBound τ g) :
    HasLogJetBound (σ + τ) (fun t => f t * g t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  obtain ⟨M, hM⟩ := hg.smooth
  have hLf : ContDiffOn ℝ ∞ f (Ioi (max L M)) :=
    hL.mono (Ioi_subset_Ioi (le_max_left _ _))
  have hMg : ContDiffOn ℝ ∞ g (Ioi (max L M)) :=
    hM.mono (Ioi_subset_Ioi (le_max_right _ _))
  refine ⟨⟨max L M, hLf.mul hMg⟩, ?_⟩
  intro k
  choose C hC hb using hf.bound
  choose D hD hd using hg.bound
  let K := ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : R)‖ * C i * D (k - i)
  refine ⟨K, Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (hC i)) (hD _)), ?_⟩
  have hfb : ∀ᶠ t in atTop, ∀ i ∈ Finset.range (k + 1),
      ‖iteratedDeriv i f t‖ ≤ C i * Real.exp (σ * t) :=
    (eventually_all_finset _).mpr (fun i _ => hb i)
  have hgb : ∀ᶠ t in atTop, ∀ i ∈ Finset.range (k + 1),
      ‖iteratedDeriv (k - i) g t‖ ≤ D (k - i) * Real.exp (τ * t) :=
    (eventually_all_finset _).mpr (fun i _ => hd (k - i))
  filter_upwards [hfb, hgb, eventually_gt_atTop (max L M)] with t ht hu htm
  rw [iteratedDeriv_fun_mul
    (((hLf t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (((hMg t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        (‖(k.choose i : R)‖ * C i * D (k - i)) * Real.exp ((σ + τ) * t) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul (ht i hi) (hu i hi) (norm_nonneg _)
        (mul_nonneg (hC _) (Real.exp_pos _).le)
      have hh := mul_le_mul_of_nonneg_left h (norm_nonneg (k.choose i : R))
      apply ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      convert hh using 1
      · ring
      · rw [add_mul, Real.exp_add]
        ring
    _ = K * Real.exp ((σ + τ) * t) := by rw [← Finset.sum_mul]

end HasLogJetBound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEulerBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Leading high-derivative row of the radial spectral equation

The original logarithmic damping is an exponential diagonal plus a bounded
matrix. Repeated falling-Euler differentiation produces its powers as the
leading velocity coefficient. The remaining coefficient is two powers of
radius smaller; this is an operator statement for both channels together.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

private theorem eulerRows_one (B C : ℝ → End) :
    homogeneousEulerRows B C 1 = (fun _ => 0, fun _ => 1) := by
  apply Prod.ext <;> funext t <;> apply ContinuousLinearMap.ext <;> intro w
  all_goals simp [homogeneousEulerRows, sub_apply, smul_apply]

theorem homogeneousEulerRows_bound (B C : ℝ → End)
    (hB : HasLogJetBound 2 B) (hC : HasLogJetBound 2 C) (n : ℕ) :
    HasLogJetBound (2 * (n : ℝ)) (homogeneousEulerRows B C (n + 1)).1 ∧
      HasLogJetBound (2 * (n : ℝ)) (homogeneousEulerRows B C (n + 1)).2 := by
  induction n with
  | zero =>
      rw [show (0 : ℕ) + 1 = 1 by rfl, eulerRows_one]
      exact ⟨by simpa using (HasLogJetBound.zero 0 :
        HasLogJetBound 0 (fun _ : ℝ => (0 : End))),
        by simpa using (HasLogJetBound.const (1 : End))⟩
  | succ n ih =>
      let S := (homogeneousEulerRows B C (n + 1)).1
      let T := (homogeneousEulerRows B C (n + 1)).2
      have hm : 2 * (n : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast <;> linarith
      have hSC : HasLogJetBound (2 * ((n + 1 : ℕ) : ℝ)) (fun t => T t * C t) := by
        convert ih.2.mul hC using 1
        all_goals try with_reducible_and_instances rfl
        push_cast
        ring
      have hTB : HasLogJetBound (2 * ((n + 1 : ℕ) : ℝ)) (fun t => T t * B t) := by
        convert ih.2.mul hB using 1
        all_goals try with_reducible_and_instances rfl
        push_cast
        ring
      have hS : HasLogJetBound (2 * (n : ℝ)) S := ih.1
      have hT : HasLogJetBound (2 * (n : ℝ)) T := ih.2
      have hs := ((hS.deriv.sub (hS.smul (n + 1))).mono hm).sub hSC
      have ht := (((hS.add hT.deriv).sub (hT.smul (n + 1))).mono hm).sub hTB
      change HasLogJetBound (2 * ((n + 1 : ℕ) : ℝ))
          (fun t => deriv S t - ((n + 1 : ℕ) : ℝ) • S t - T t * C t) ∧
        HasLogJetBound (2 * ((n + 1 : ℕ) : ℝ))
          (fun t => S t + deriv T t - ((n + 1 : ℕ) : ℝ) • T t - T t * B t)
      constructor
      · simpa only [Nat.cast_add, Nat.cast_one] using hs
      · simpa only [Nat.cast_add, Nat.cast_one] using ht

theorem homogeneousEulerLeading_step (D : End) (n : ℕ) (t : ℝ) :
    -(homogeneousEulerLeading D n t * (Real.exp (2 * t) • D)) =
      homogeneousEulerLeading D (n + 1) t := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [homogeneousEulerLeading, neg_apply, smul_apply, mul_apply_eq_comp,
    ContinuousLinearMap.map_smul_of_tower, smul_smul, pow_succ, map_neg]
  rw [← Real.exp_add]
  have he : 2 * (n : ℝ) * t + 2 * t = 2 * ((n + 1 : ℕ) : ℝ) * t := by
    push_cast
    ring
  rw [he]
  simp only [smul_neg]

theorem homogeneousEulerRows_leading (B C : ℝ → End) (D : End) (B₀ : ℝ → End)
    (hB₀ : HasLogJetBound 0 B₀) (hC : HasLogJetBound 2 C)
    (hB : ∀ t, B t = B₀ t + Real.exp (2 * t) • D) (n : ℕ) :
    HasLogJetBound (2 * ((n : ℝ) - 1))
      (fun t => (homogeneousEulerRows B C (n + 1)).2 t - homogeneousEulerLeading D n t) := by
  have hBbound : HasLogJetBound 2 B := by
    have hb := (hB₀.mono (by norm_num : (0 : ℝ) ≤ 2)).add
      (HasLogJetBound.exponential 2 D)
    simpa only [show (fun t => B₀ t + Real.exp (2 * t) • D) = B from funext (fun t => (hB t).symm)] using hb
  induction n with
  | zero =>
      rw [show (0 : ℕ) + 1 = 1 by rfl, eulerRows_one]
      simpa [homogeneousEulerLeading] using
        (HasLogJetBound.zero (-2) : HasLogJetBound (-2) (fun _ : ℝ => (0 : End)))
  | succ n ih =>
      let S := (homogeneousEulerRows B C (n + 1)).1
      let T := (homogeneousEulerRows B C (n + 1)).2
      obtain ⟨hS, hT⟩ := homogeneousEulerRows_bound B C hBbound hC n
      have hrem : HasLogJetBound (2 * (n : ℝ))
          (fun t => (T t - homogeneousEulerLeading D n t) * (Real.exp (2 * t) • D)) := by
        convert ih.mul (HasLogJetBound.exponential 2 D) using 1
        all_goals try with_reducible_and_instances rfl
        ring
      have hlow : HasLogJetBound (2 * (n : ℝ))
          (fun t => S t + deriv T t - (n + 1 : ℝ) • T t - T t * B₀ t) := by
        have hm : HasLogJetBound (2 * (n : ℝ)) (fun t => T t * B₀ t) := by
          simpa only [add_zero] using hT.mul hB₀
        exact ((hS.add hT.deriv).sub (hT.smul (n + 1))).sub hm
      have heq : (fun t => (homogeneousEulerRows B C (n + 1 + 1)).2 t -
          homogeneousEulerLeading D (n + 1) t) =
          (fun t => (S t + deriv T t - (n + 1 : ℝ) • T t - T t * B₀ t) -
            (T t - homogeneousEulerLeading D n t) * (Real.exp (2 * t) • D)) := by
        funext t
        change S t + deriv T t - ((n + 1 : ℕ) : ℝ) • T t - T t * B t -
          homogeneousEulerLeading D (n + 1) t = _
        rw [hB t, ← homogeneousEulerLeading_step D n t]
        push_cast
        rw [mul_add, sub_mul]
        abel
      rw [heq]
      convert hlow.sub hrem using 1
      all_goals try with_reducible_and_instances rfl
      push_cast
      ring

/-- The actual leading diagonal has a positive lower stretch. The operator
error is uniformly smaller, simultaneously for all vectors in both channels. -/
theorem homogeneousEulerRows_norm_lower (B C : ℝ → End) (D : End) (B₀ : ℝ → End)
    (hB₀ : HasLogJetBound 0 B₀) (hC : HasLogJetBound 2 C)
    (hB : ∀ t, B t = B₀ t + Real.exp (2 * t) • D)
    (c : ℝ) (hc : 0 < c) (hD : ∀ w : V, ‖D w‖ = c * ‖w‖) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ w : V,
      (c ^ n / 2) * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤
        ‖(homogeneousEulerRows B C (n + 1)).2 t w‖ := by
  have hp (k : ℕ) (w : V) : ‖((-D) ^ k) w‖ = c ^ k * ‖w‖ := by
    induction k generalizing w with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, ih]
        simp only [neg_apply, norm_neg, hD, pow_succ]
        ring
  have hlead (t : ℝ) (w : V) :
      ‖homogeneousEulerLeading D n t w‖ = c ^ n * Real.exp (2 * (n : ℝ) * t) * ‖w‖ := by
    simp only [homogeneousEulerLeading, smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hp]
    ring
  obtain ⟨E, hE, hb⟩ := (homogeneousEulerRows_leading B C D B₀ hB₀ hC hB n).bound 0
  have hsmall : ∀ᶠ t : ℝ in atTop, E * Real.exp (-2 * t) ≤ c ^ n / 2 := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)).const_mul E
    have hpos : E * 0 < c ^ n / 2 := by
      rw [mul_zero]
      exact div_pos (pow_pos hc _) (by norm_num)
    have hh' := hh.eventually (gt_mem_nhds hpos)
    simpa only [Function.comp_def, id_eq, neg_mul] using hh'.mono (fun _ h => h.le)
  filter_upwards [hb, hsmall] with t ht hs
  intro w
  simp only [iteratedDeriv_zero] at ht
  let T := (homogeneousEulerRows B C (n + 1)).2 t
  let A := homogeneousEulerLeading D n t
  have herr : ‖(T - A) w‖ ≤ (c ^ n / 2) * Real.exp (2 * (n : ℝ) * t) * ‖w‖ := by
    have he := (ContinuousLinearMap.le_opNorm (T - A) w).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg w))
    apply he.trans
    have heq : Real.exp (2 * ((n : ℝ) - 1) * t) =
        Real.exp (-2 * t) * Real.exp (2 * (n : ℝ) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    have hh := mul_le_mul_of_nonneg_right hs
      (mul_nonneg (Real.exp_pos (2 * (n : ℝ) * t)).le (norm_nonneg w))
    first | (convert hh using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))
  have htri : ‖A w‖ ≤ ‖T w‖ + ‖(T - A) w‖ := by
    calc
      ‖A w‖ = ‖T w - (T - A) w‖ := by simp only [sub_apply, sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  change ‖homogeneousEulerLeading D n t w‖ ≤ _ at htri
  rw [hlead] at htri
  change _ ≤ ‖T w‖
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogJetOperations
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linear maps and polynomial operations on logarithmic jet bounds

These operations apply the checked scalar jet bounds to the two-channel
coefficient matrices of the original radial equation.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

namespace HasLogJetBound

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {σ : ℝ} {f : ℝ → A}

theorem map (hf : HasLogJetBound σ f) (L : A →L[ℝ] B) :
    HasLogJetBound σ (fun t => L (f t)) := by
  obtain ⟨T, hT⟩ := hf.smooth
  refine ⟨⟨T, L.contDiff.comp_contDiffOn hT⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hb, eventually_gt_atTop T] with t ht hTt
  have hs := (hT t hTt).contDiffAt (Ioi_mem_nhds hTt)
  have hh := L.norm_iteratedFDeriv_comp_left hs (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Function.comp_def] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring))

theorem pair {g : ℝ → B} (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => (f t, g t)) := by
  have hp := (hf.map (ContinuousLinearMap.inl ℝ A B)).add
    (hg.map (ContinuousLinearMap.inr ℝ A B))
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using hp

theorem conj {g : ℝ → ℂ} (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => star (g t)) := by
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply] using
    hg.map Complex.conjCLE.toContinuousLinearMap

theorem const_mul {g : ℝ → ℂ} (hg : HasLogJetBound σ g) (c : ℂ) :
    HasLogJetBound σ (fun t => c * g t) := by
  simpa only [zero_add] using (HasLogJetBound.const c).mul hg

theorem pow {g : ℝ → ℂ} (hg : HasLogJetBound σ g) (m : ℕ) :
    HasLogJetBound ((m : ℝ) * σ) (fun t => (g t) ^ m) := by
  induction m with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using HasLogJetBound.const (1 : ℂ)
  | succ m ih =>
      have he : ((m + 1 : ℕ) : ℝ) * σ = (m : ℝ) * σ + σ := by push_cast <;> ring
      simpa only [he, pow_succ] using ih.mul hg

theorem twoColumns {u v : ℝ → ℂ × ℂ}
    (hu : HasLogJetBound σ u) (hv : HasLogJetBound σ v) :
    HasLogJetBound σ (fun t => spectralTwoColumns (u t) (v t)) := by
  exact (hu.map ((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
    (ContinuousLinearMap.fst ℂ ℂ ℂ)).restrictScalars ℝ)).add
      (hv.map ((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
        (ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ))

end HasLogJetBound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual radial coefficients satisfy the finite Euler-row bounds

In logarithmic radius, the normalized profile contributes bounded jets.
The sole growing coefficient is the explicit Schrödinger diagonal.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousLogFastDiagonal_norm (w : V) :
    ‖homogeneousLogFastDiagonal w‖ = (1 / 2 : ℝ) * ‖w‖ := by
  simp only [homogeneousLogFastDiagonal, spectralTwoColumns_apply, Prod.norm_def,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero, zero_add, norm_mul, norm_div, norm_neg,
    Complex.norm_I, Complex.norm_ofNat]
  rw [← max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm]

theorem HasLogJetBound.spectralDiagonal {σ : ℝ} {q : ℝ → ℂ}
    (hq : HasLogJetBound σ q) (m : ℕ) :
    HasLogJetBound (2 * (m : ℝ) * σ) (fun t => spectralDiagonalCoefficient m (q t)) := by
  have hp := ((hq.pow m).mul (hq.conj.pow m)).const_mul (m + 1)
  have he : (m : ℝ) * σ + (m : ℝ) * σ = 2 * (m : ℝ) * σ := by ring
  simpa only [spectralDiagonalCoefficient, he, Nat.cast_add, Nat.cast_one, mul_assoc] using hp

theorem HasLogJetBound.spectralCross {σ : ℝ} {q : ℝ → ℂ}
    (hq : HasLogJetBound σ q) (m : ℕ) (hm : 1 ≤ m) :
    HasLogJetBound (2 * (m : ℝ) * σ) (fun t => spectralCrossCoefficient m (q t)) := by
  have hp := ((hq.pow (m + 1)).mul (hq.conj.pow (m - 1))).const_mul m
  have he : ((m + 1 : ℕ) : ℝ) * σ + ((m - 1 : ℕ) : ℝ) * σ = 2 * (m : ℝ) * σ := by
    rw [Nat.cast_add, Nat.cast_sub hm]
    push_cast
    ring
  simpa only [spectralCrossCoefficient, he, mul_assoc] using hp

theorem homogeneousLogRadialStiffness_bound (νp νm eta : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (σ : ℝ) (hσ : 2 * (m : ℝ) * σ = -2)
    (Q : ℝ → ℂ) (hQ : HasLogJetBound σ Q) :
    HasLogJetBound 2 (homogeneousLogRadialStiffness νp νm eta m Q) := by
  have hD : HasLogJetBound (-2) (fun t => spectralDiagonalCoefficient m (Q t)) := by
    simpa only [hσ] using hQ.spectralDiagonal m
  have hC : HasLogJetBound (-2) (fun t => spectralCrossCoefficient m (Q t)) := by
    simpa only [hσ] using hQ.spectralCross m hm
  let F : ℝ → End := fun t => spectralTwoColumns
    (-spectralDiagonalCoefficient m (Q t), -star (spectralCrossCoefficient m (Q t)))
    (-spectralCrossCoefficient m (Q t), -star (spectralDiagonalCoefficient m (Q t)))
  have hF : HasLogJetBound (-2) F :=
    (hD.neg.pair hC.conj.neg).twoColumns (hC.neg.pair hD.conj.neg)
  have hsmall : HasLogJetBound 0 (fun t => Real.exp (2 * t) • F t) := by
    have hp := (HasLogJetBound.exponential 2 (1 : End)).mul hF
    have he : (fun t => (Real.exp (2 * t) • (1 : End)) * F t) =
        (fun t => Real.exp (2 * t) • F t) := by
      funext t
      rfl
    simpa only [he, show (2 : ℝ) + -2 = 0 by norm_num] using hp
  exact ((HasLogJetBound.exponential 2
    (spectralTwoColumns (-Complex.I * νp / 2, 0) (0, Complex.I * νm / 2))).add
      ((HasLogJetBound.const (spectralTwoColumns (-eta, 0) (0, -eta))).mono
        (by norm_num : (0 : ℝ) ≤ 2))).add (hsmall.mono (by norm_num : (0 : ℝ) ≤ 2))

theorem radialExteriorCanonical_logJetBound (ν b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (hb : b ≠ 0) :
    HasLogJetBound 0 (fun t => (radialExteriorCanonical ν m b L t).1) := by
  refine ⟨⟨L, radialExteriorODE_position_contDiffOn ν m _ L
    (fun t ht => ((radialExteriorCanonical_spec hX).2.2 t ht.le).2)⟩, ?_⟩
  intro k
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    radialExteriorCanonical_derivatives_bounded ν b m L hX hb k

theorem homogeneousPhysicalProfile_logJetBound (ν : ℂ) (q : ℝ → ℂ)
    (hq : HasLogJetBound 0 q) :
    HasLogJetBound ν.re (fun t => Complex.exp (ν * (t : ℂ)) * q t) := by
  obtain ⟨L, hL⟩ := hq.smooth
  refine ⟨⟨L, (radial_complexExp_contDiff ν).contDiffOn.mul hL⟩, ?_⟩
  apply radial_logarithmic_product_bound ν q L hL
  intro k
  simpa only [zero_mul, Real.exp_zero, mul_one] using hq.bound k

theorem homogeneousCanonicalEulerRows_norm_lower (ν νp νm eta b : ℂ)
    (m n : ℕ) (hm : 1 ≤ m) (hν : 2 * (m : ℝ) * ν.re = -2)
    (L : ℝ) (hX : HasRadialExterior ν m b L) (hb : b ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ w : V,
      ((1 / 2 : ℝ) ^ n / 2) * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤
        ‖(homogeneousEulerRows homogeneousLogRadialDamping
          (homogeneousLogRadialStiffness νp νm eta m
            (fun s => Complex.exp (ν * (s : ℂ)) *
              (radialExteriorCanonical ν m b L s).1)) (n + 1)).2 t w‖ := by
  exact homogeneousEulerRows_norm_lower _ _ homogeneousLogFastDiagonal
    (fun _ => (10 : End)) (HasLogJetBound.const _)
    (homogeneousLogRadialStiffness_bound νp νm eta m hm ν.re hν _
      (homogeneousPhysicalProfile_logJetBound ν _
        (radialExteriorCanonical_logJetBound ν b m L hX hb)))
    (fun _ => rfl) (1 / 2) (by norm_num) homogeneousLogFastDiagonal_norm n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Coarse derivative growth for the coupled profile and spectral state

The six scalar coordinates form a polynomial differential system with the
single explicit coefficient `exp(2t)`. This records coarse derivative
growth, independent of the order of any comparison polynomial.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

namespace HomogeneousSpectralExpr

theorem eval_pow (F : ℝ → Fin 6 → ℂ) (t : ℝ) (a : HomogeneousSpectralExpr) (n : ℕ) :
    eval F t (pow a n) = eval F t a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, eval, ih, pow_succ]

theorem hasDerivAt_eval (D : Fin 6 → HomogeneousSpectralExpr)
    (F : ℝ → Fin 6 → ℂ) (t : ℝ)
    (hF : ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (a : HomogeneousSpectralExpr) :
    HasDerivAt (fun s => eval F s a) (eval F t (differentiate D a)) t := by
  induction a with
  | constant c => exact hasDerivAt_const t c
  | exponential =>
      convert (((hasDerivAt_id t).const_mul 2).exp).ofReal_comp using 1 <;>
        simp only [eval, differentiate, Complex.ofReal_mul, Complex.ofReal_ofNat, id_eq, mul_one]
      ring
  | coordinate i => exact hF i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | conjugate a ha => exact ha.star

theorem iteratedDeriv_eval (D : Fin 6 → HomogeneousSpectralExpr)
    (F : ℝ → Fin 6 → ℂ) (L : ℝ)
    (hF : ∀ t, L < t → ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (a : HomogeneousSpectralExpr) (k : ℕ) : ∀ t, L < t →
      iteratedDeriv k (fun s => eval F s a) t = eval F t ((differentiate D)^[k] a) := by
  induction k with
  | zero => intro t ht; rfl
  | succ k ih =>
      intro t ht
      have he : iteratedDeriv k (fun s => eval F s a) =ᶠ[𝓝 t]
          (fun s => eval F s ((differentiate D)^[k] a)) := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        exact ih s hs
      rw [iteratedDeriv_succ, he.deriv_eq]
      simpa only [Function.iterate_succ_apply'] using
        (hasDerivAt_eval D F t (hF t ht) ((differentiate D)^[k] a)).deriv

theorem eval_exponential_bound (a : HomogeneousSpectralExpr)
    (F : ℝ → Fin 6 → ℂ) (M U : ℝ) (hM : 0 ≤ M)
    (hF : ∀ t, U ≤ t → ∀ i, ‖F t i‖ ≤ M) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ t, U ≤ t → 0 ≤ t →
      ‖eval F t a‖ ≤ B * Real.exp (C * t) := by
  induction a with
  | constant c =>
      refine ⟨0, ‖c‖, le_rfl, norm_nonneg _, ?_⟩
      intro t ht ht0
      simp only [eval, zero_mul, Real.exp_zero, mul_one, le_refl]
  | exponential =>
      refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
      intro t ht ht0
      simp only [eval, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), one_mul, le_refl]
  | coordinate i =>
      refine ⟨0, M, le_rfl, hM, ?_⟩
      intro t ht ht0
      simpa only [eval, zero_mul, Real.exp_zero, mul_one] using hF t ht i
  | add a b ha hb =>
      obtain ⟨Ca, Ba, hCa, hBa, hba⟩ := ha
      obtain ⟨Cb, Bb, hCb, hBb, hbb⟩ := hb
      refine ⟨Ca + Cb, Ba + Bb, add_nonneg hCa hCb, add_nonneg hBa hBb, ?_⟩
      intro t ht ht0
      have hea : Real.exp (Ca * t) ≤ Real.exp ((Ca + Cb) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have heb : Real.exp (Cb * t) ≤ Real.exp ((Ca + Cb) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        ‖eval F t (add a b)‖ ≤ ‖eval F t a‖ + ‖eval F t b‖ := norm_add_le _ _
        _ ≤ Ba * Real.exp (Ca * t) + Bb * Real.exp (Cb * t) :=
          add_le_add (hba t ht ht0) (hbb t ht ht0)
        _ ≤ Ba * Real.exp ((Ca + Cb) * t) + Bb * Real.exp ((Ca + Cb) * t) :=
          add_le_add (mul_le_mul_of_nonneg_left hea hBa) (mul_le_mul_of_nonneg_left heb hBb)
        _ = _ := by ring
  | mul a b ha hb =>
      obtain ⟨Ca, Ba, hCa, hBa, hba⟩ := ha
      obtain ⟨Cb, Bb, hCb, hBb, hbb⟩ := hb
      refine ⟨Ca + Cb, Ba * Bb, add_nonneg hCa hCb, mul_nonneg hBa hBb, ?_⟩
      intro t ht ht0
      calc
        ‖eval F t (mul a b)‖ = ‖eval F t a‖ * ‖eval F t b‖ := norm_mul _ _
        _ ≤ (Ba * Real.exp (Ca * t)) * (Bb * Real.exp (Cb * t)) :=
          mul_le_mul (hba t ht ht0) (hbb t ht ht0) (norm_nonneg _)
            (mul_nonneg hBa (Real.exp_pos _).le)
        _ = (Ba * Bb) * (Real.exp (Ca * t) * Real.exp (Cb * t)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
  | conjugate a ha =>
      obtain ⟨C, B, hC, hB, hb⟩ := ha
      refine ⟨C, B, hC, hB, ?_⟩
      intro t ht ht0
      simpa only [eval, norm_star] using hb t ht ht0

theorem derivatives_exponential_bound (D : Fin 6 → HomogeneousSpectralExpr)
    (F : ℝ → Fin 6 → ℂ) (L U M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ t, L < t → ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (hB : ∀ t, U ≤ t → ∀ i, ‖F t i‖ ≤ M) (i : Fin 6) (k : ℕ) :
    ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ L < T ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => F s i) t‖ ≤ B * Real.exp (C * t) := by
  obtain ⟨C, B, hC, hB0, hb⟩ := eval_exponential_bound
    ((differentiate D)^[k] (coordinate i)) F M U hM hB
  let T := max U (max 0 (L + 1))
  have hLT : L < T := lt_of_lt_of_le (by linarith : L < L + 1)
    ((le_max_right 0 _).trans (le_max_right U _))
  refine ⟨C, B, T, hC, hB0, hLT, ?_⟩
  intro t ht
  rw [show iteratedDeriv k (fun s => F s i) t =
      eval F t ((differentiate D)^[k] (coordinate i)) from
    iteratedDeriv_eval D F L hF (coordinate i) k t (hLT.trans_le ht)]
  exact hb t ((le_max_left U _).trans ht)
    (((le_max_left 0 _).trans (le_max_right U _)).trans ht)

end HomogeneousSpectralExpr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralGrowthEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Applying polynomial derivative growth to the actual circular equation -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneousSpectralDifferential_eval (ν νp νm eta : ℂ) (m : ℕ)
    (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ) (i : Fin 6) :
    HomogeneousSpectralExpr.eval (homogeneousSpectralState q Y) t
      (homogeneousSpectralDifferential ν νp νm eta m i) =
      homogeneousSpectralState
        (fun _ => radialExteriorODEField ν m t (q t))
        (fun _ => circularLeadingField t (Y t) +
          circularBoundedField νp νm eta m (q t).1 (Y t)) t i := by
  fin_cases i <;>
    simp only [homogeneousSpectralDifferential, HomogeneousSpectralExpr.eval,
      HomogeneousSpectralExpr.eval_pow, homogeneousSpectralState_zero,
      homogeneousSpectralState_one, homogeneousSpectralState_two, homogeneousSpectralState_three,
      homogeneousSpectralState_four, homogeneousSpectralState_five,
      Matrix.cons_val_zero', Matrix.cons_val_succ',
      radialExteriorODEField, circularLeadingField, circularBoundedField,
      spectralDiagonalCoefficient, spectralCrossCoefficient, oddPowerNonlinearity,
      Complex.ofReal_div, Complex.ofReal_ofNat,
      star_add, star_mul, star_natCast, star_one, Nat.cast_add, Nat.cast_one]
  all_goals simp only [homogeneousSpectralState, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Prod.fst_add, Prod.snd_add]
  all_goals ring

theorem homogeneousSpectralState_hasDerivAt (ν νp νm eta : ℂ) (m : ℕ)
    (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ)
    (hq : HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t) (i : Fin 6) :
    HasDerivAt (fun s => homogeneousSpectralState q Y s i)
      (HomogeneousSpectralExpr.eval (homogeneousSpectralState q Y) t
        (homogeneousSpectralDifferential ν νp νm eta m i)) t := by
  rw [homogeneousSpectralDifferential_eval]
  have hq₀ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq
  have hq₁ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hn := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  fin_cases i
  · exact hq₀
  · exact hq₁
  · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hn
  · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hn

theorem homogeneousSpectralState_bound (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t M : ℝ)
    (hq : ‖q t‖ ≤ M) (hY : ‖Y t‖ ≤ M) (i : Fin 6) :
    ‖homogeneousSpectralState q Y t i‖ ≤ M := by
  fin_cases i
  · exact (norm_fst_le _).trans hq
  · exact (norm_snd_le _).trans hq
  · exact (norm_fst_le _).trans ((norm_fst_le _).trans hY)
  · exact (norm_snd_le _).trans ((norm_fst_le _).trans hY)
  · exact (norm_fst_le _).trans ((norm_snd_le _).trans hY)
  · exact (norm_snd_le _).trans ((norm_snd_le _).trans hY)

theorem homogeneousSpectral_derivatives_exponential_bound
    (ν νp νm eta : ℂ) (m : ℕ) (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄)
    (L U M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ t, L < t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L < t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t)
    (hbq : ∀ t, U ≤ t → ‖q t‖ ≤ M) (hbY : ∀ t, U ≤ t → ‖Y t‖ ≤ M)
    (i : Fin 6) (k : ℕ) :
    ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ L < T ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => homogeneousSpectralState q Y s i) t‖ ≤
        B * Real.exp (C * t) := by
  exact HomogeneousSpectralExpr.derivatives_exponential_bound
    (homogeneousSpectralDifferential ν νp νm eta m) (homogeneousSpectralState q Y) L U M hM
    (fun t ht => homogeneousSpectralState_hasDerivAt ν νp νm eta m q Y t
      (hq t ht) (hY t ht))
    (fun t ht i => homogeneousSpectralState_bound q Y t M (hbq t ht) (hbY t ht) i) i k

theorem homogeneousCoupledSpectralField_contDiff (ν νp νm eta : ℂ) (m : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (homogeneousCoupledSpectralField ν νp νm eta m)) := by
  have he : ContDiff ℝ ∞ (fun z : ℝ × ((ℂ × ℂ) × V₄) =>
      ((Real.exp (2 * z.1) / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).div_const 2)
  have hstar : ContDiff ℝ ∞ (star : ℂ → ℂ) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
  unfold Function.uncurry homogeneousCoupledSpectralField radialExteriorODEField
    circularLeadingField circularBoundedField spectralDiagonalCoefficient
    spectralCrossCoefficient oddPowerNonlinearity
  fun_prop

theorem homogeneousSpectral_solution_contDiffOn
    (ν νp νm eta : ℂ) (m : ℕ) (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (L : ℝ)
    (hq : ∀ t, L < t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L < t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t) :
    ContDiffOn ℝ ∞ Y (Ioi L) := by
  have hZ : ContDiffOn ℝ ∞ (fun t => (q t, Y t)) (Ioi L) := by
    intro r hr
    change L < r at hr
    have hI : Icc ((r + L) / 2) (r + 1) ⊆ Ioi L := fun t ht => by
      change L < t
      linarith [ht.1]
    have hF := (homogeneousCoupledSpectralField_contDiff ν νp νm eta m).contDiffOn
      (s := Icc ((r + L) / 2) (r + 1) ×ˢ (univ : Set ((ℂ × ℂ) × V₄)))
    have hh := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) hF
      (fun t ht => ((hq t (hI ht)).prodMk (hY t (hI ht))).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
    exact (hh r ⟨by linarith, by linarith⟩).contDiffAt
      (Icc_mem_nhds (by linarith) (by linarith)) |>.contDiffWithinAt
  exact hZ.snd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralInterpolation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiating arbitrary-order outgoing value expansions

Only the already constructed value expansions and coarse ODE derivative
growth are used. In particular no differentiated asymptotic is assumed.
-/

open Polynomial Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

theorem radialPolynomial_positive_derivative_decay (P : ℂ[X]) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv k (radialExteriorPolynomialFunction P) t‖ ≤ B * Real.exp (-2 * t) := by
  have hX : X ∣ P - C (P.coeff 0) := by
    apply X_dvd_iff.mpr
    simp
  obtain ⟨B, hB, hb⟩ := radialExteriorPolynomial_deriv_decay (P - C (P.coeff 0)) 1 k (by simpa using hX)
  refine ⟨B, hB, ?_⟩
  intro t ht
  have he : radialExteriorPolynomialFunction (P - C (P.coeff 0)) =
      radialExteriorPolynomialFunction P - fun _ => P.coeff 0 := by
    funext s
    simp only [radialExteriorPolynomialFunction, eval_sub, eval_C, Pi.sub_apply]
  have h := hb t ht
  rw [he, iteratedDeriv_sub ((radialPolynomialFunction_contDiff P).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    contDiffAt_const, iteratedDeriv_const] at h
  simpa only [Nat.ne_of_gt hk, ite_false, if_false, sub_zero, Nat.cast_one, mul_one] using h

theorem radial_arbitrary_approximation_positive_derivative_decay
    (F : ℝ → ℂ) (P : ℕ → ℂ[X]) (L : ℝ)
    (hF : ContDiffOn ℝ ∞ F (Ioi L))
    (hgrowth : ∀ k : ℕ, ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ t, T ≤ t → ‖iteratedDeriv k F t‖ ≤ B * Real.exp (C * t))
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ t, T ≤ t → ‖F t - radialExteriorPolynomialFunction (P j) t‖ ≤
        A * Real.exp (-(2 * (j : ℝ)) * t)) (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k F t‖ ≤ A * Real.exp (-2 * t) := by
  obtain ⟨j, _hj, A, T, hA, hb⟩ :=
    radial_expansion_derivative_selection F P L hF hgrowth happrox k 2 (by norm_num) 0
  obtain ⟨B, hB, hp⟩ := radialPolynomial_positive_derivative_decay (P j) k hk
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (0 : ℝ),
    eventually_gt_atTop L] with t ht ht0 hLt
  have hf : ContDiffAt ℝ k F t :=
    ((hF t hLt).contDiffAt (Ioi_mem_nhds hLt)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have h := hb t ht
  rw [iteratedDeriv_sub hf ((radialPolynomialFunction_contDiff (P j)).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))] at h
  calc
    ‖iteratedDeriv k F t‖ =
        ‖(iteratedDeriv k F t - iteratedDeriv k (radialExteriorPolynomialFunction (P j)) t) +
          iteratedDeriv k (radialExteriorPolynomialFunction (P j)) t‖ := by rw [sub_add_cancel]
    _ ≤
        ‖iteratedDeriv k F t - iteratedDeriv k (radialExteriorPolynomialFunction (P j)) t‖ +
          ‖iteratedDeriv k (radialExteriorPolynomialFunction (P j)) t‖ :=
      norm_add_le _ _
    _ ≤ A * Real.exp (-2 * t) + B * Real.exp (-2 * t) := add_le_add h (hp t ht0)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularUnweight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the exponential weight from the coupled spectral correction. -/

open Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularUnweight_hasDerivAt (κ t : ℝ) (νp νm η : ℂ) (m : ℕ)
    (q : ℂ) (v : CircularTailSpace) (R : E₄)
    (hv : HasDerivAt (circularTailEvaluation v)
      (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
        circularBoundedField νp νm η m q (circularTailEvaluation v t)+R) t) :
    HasDerivAt (circularUnweight κ v)
      (circularLeadingField t (circularUnweight κ v t)+
        circularBoundedField νp νm η m q (circularUnweight κ v t)+Real.exp (-κ*t) • R) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-κ*s)) (-κ*Real.exp (-κ*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-κ)).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
  apply (he.smul hv).congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularUnweight,circularLeadingField,circularBoundedField,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
  all_goals push_cast; ring

theorem circularUnweight_norm (κ t : ℝ) (v : CircularTailSpace) :
    ‖circularUnweight κ v t‖ ≤ Real.exp (-κ*t)*‖v‖ := by
  rw [circularUnweight,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (circularTailEvaluation_norm v t) (Real.exp_nonneg _)

theorem circularUnweight_tendsto (κ : ℝ) (hκ : 0 < κ) (v : CircularTailSpace) :
    Tendsto (circularUnweight κ v) atTop (nhds 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-κ*t)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul,id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  apply squeeze_zero_norm (fun t => circularUnweight_norm κ t v)
  simpa only [zero_mul] using he.mul_const ‖v‖

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial approximate solutions of the full two-channel spectral equation. -/

open Polynomial Filter
namespace DefocusingNLS

theorem circularPolynomialJet_hasDerivAt (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (t : ℝ) :
    HasDerivAt (circularPolynomialJet U)
      (circularLeadingField t (circularPolynomialJet U t)+
        circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
          (circularPolynomialJet U t)+circularPolynomialResidualJet νp νm η m P U t) t := by
  have hp := spectralPolynomialResidual_equation 1 νp η
    (spectralDiagonalPolynomial m P) (spectralCrossPolynomial m P) U.1 U.2 t
  have hm := spectralPolynomialResidual_equation (-1) νm η
    (Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial m P))
    (Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial m P)) U.2 U.1 t
  have hs (Q : ℂ[X]) :
      radialExteriorPolynomialFunction (Polynomial.mapRingHom (starRingEnd ℂ) Q) t=
        star (radialExteriorPolynomialFunction Q t) := by
    simpa only [radialExteriorPolynomialFunction,Polynomial.coe_mapRingHom,
      Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := Q) (starRingEnd ℂ) (Real.exp (-2*t) : ℂ))
  have hA : radialExteriorPolynomialFunction (spectralDiagonalPolynomial m P) t=
      spectralDiagonalCoefficient m (radialExteriorPolynomialFunction P t) :=
    spectralDiagonalPolynomial_eval m P (Real.exp (-2*t))
  have hB : radialExteriorPolynomialFunction (spectralCrossPolynomial m P) t=
      spectralCrossCoefficient m (radialExteriorPolynomialFunction P t) :=
    spectralCrossPolynomial_eval m P (Real.exp (-2*t))
  rw [hs,hs,hA,hB] at hm
  rw [hA,hB] at hp
  apply (((radialExteriorPolynomialFunction_hasDerivAt U.1 t).prodMk
    (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler U.1) t)).prodMk
    ((radialExteriorPolynomialFunction_hasDerivAt U.2 t).prodMk
      (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler U.2) t))).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · simp [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet]
  · simp only [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet,Prod.fst_add,Prod.snd_add,
      spectralPolynomialResidualPair]
    linear_combination hp
  · simp [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet]
  · simp only [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet,Prod.snd_add,
      spectralPolynomialResidualPair]
    linear_combination hm

theorem circularPolynomialJet_tendsto (U : ℂ[X] × ℂ[X]) :
    Tendsto (circularPolynomialJet U) atTop
      (nhds ((U.1.coeff 0,0),(U.2.coeff 0,0))) := by
  have hzero (P : ℂ[X]) : (radialPolynomialEuler P).coeff 0=0 := by
    simp [radialPolynomialEuler_coeff]
  unfold circularPolynomialJet
  simpa only [hzero] using
    ((radialExteriorPolynomialFunction_tendsto U.1).prodMk_nhds
      (radialExteriorPolynomialFunction_tendsto (radialPolynomialEuler U.1))).prodMk_nhds
      ((radialExteriorPolynomialFunction_tendsto U.2).prodMk_nhds
        (radialExteriorPolynomialFunction_tendsto (radialPolynomialEuler U.2)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Adding a decaying correction to a polynomial spectral column. -/

open Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPolynomial_corrected (νp νm η : ℂ) (m : ℕ) (P : ℂ[X])
    (U : ℂ[X] × ℂ[X]) (Y : ℝ → E₄) (q : ℂ) (t : ℝ)
    (hY : HasDerivAt Y
      (circularLeadingField t (Y t)+circularBoundedField νp νm η m q (Y t)+
        (circularBoundedField νp νm η m q (circularPolynomialJet U t)-
         circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
           (circularPolynomialJet U t))-
        circularPolynomialResidualJet νp νm η m P U t) t) :
    HasDerivAt (fun s => circularPolynomialJet U s+Y s)
      (circularLeadingField t (circularPolynomialJet U t+Y t)+
        circularBoundedField νp νm η m q (circularPolynomialJet U t+Y t)) t := by
  apply ((circularPolynomialJet_hasDerivAt νp νm η m P U t).add hY).congr_deriv
  rw [circularLeadingField_add,circularBoundedField_add]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The unitary circular gauge and uniqueness of a sufficiently rapidly decaying tail. -/

open Set
namespace DefocusingNLS
local notation "E₂" => ℂ × ℂ
local notation "E₄" => E₂ × E₂

theorem circularGauge_norm (t : ℝ) (z : E₄) : ‖circularGauge t z‖=‖z‖ := by
  simp only [circularGauge,Prod.norm_def,norm_mul,norm_star,radialExteriorPhase_norm,one_mul]

theorem circularGauge_hasDerivAt (Z : ℝ → E₄) (t : ℝ) (F : E₄)
    (hZ : HasDerivAt Z (circularLeadingField t (Z t)+F) t) :
    HasDerivAt (fun s => circularGauge s (Z s)) (circularGauge t F) t := by
  have hZp := (ContinuousLinearMap.fst ℝ E₂ E₂).hasFDerivAt.comp_hasDerivAt t hZ
  have hZm := (ContinuousLinearMap.snd ℝ E₂ E₂).hasFDerivAt.comp_hasDerivAt t hZ
  have hZp0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZp
  have hZp1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZp
  have hZm0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZm
  have hZm1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZm
  change HasDerivAt (fun s => (Z s).1.1) (0+F.1.1) t at hZp0
  change HasDerivAt (fun s => (Z s).1.2)
    (-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).1.2+F.1.2) t at hZp1
  change HasDerivAt (fun s => (Z s).2.1) (0+F.2.1) t at hZm0
  change HasDerivAt (fun s => (Z s).2.2)
    (Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2.2+F.2.2) t at hZm1
  have hp := radialExteriorPhase_second_hasDerivAt 0 t
  have hm : HasDerivAt (fun s => star (radialExteriorPhase 0 s))
      (-Complex.I*(Real.exp (2*t)/2 : ℝ)*star (radialExteriorPhase 0 t)) t := by
    apply hp.star.congr_deriv
    simp only [star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    ring
  apply ((hZp0.prodMk (hp.mul hZp1)).prodMk (hZm0.prodMk (hm.mul hZm1))).congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularGauge]
  all_goals ring

theorem circularLeadingField_sub (t : ℝ) (z w : E₄) :
    circularLeadingField t (z-w)=circularLeadingField t z-circularLeadingField t w := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [circularLeadingField,mul_sub]

theorem circular_fast_decay_zero (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M κ C T : ℝ) (q : ℝ → ℂ) (Z : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η m (q t) (Z t)) t)
    (hdec : ∀ t, T ≤ t → ‖Z t‖ ≤ C*Real.exp (-κ*t))
    (hκ : circularFieldBound νp νm η m M < κ) (t : ℝ) (ht : T ≤ t) : Z t=0 := by
  let W := fun s => circularGauge s (Z s)
  let W' := fun s => circularGauge s (circularBoundedField νp νm η m (q s) (Z s))
  have hd : ∀ s, T ≤ s → HasDerivAt W (W' s) s := by
    intro s hs
    exact circularGauge_hasDerivAt Z s _ (hZ s hs)
  have hb : ∀ s, T ≤ s → ‖W' s‖ ≤ circularFieldBound νp νm η m M*‖W s‖ := by
    intro s hs
    simpa only [W,W',circularGauge_norm] using
      circularBoundedField_norm νp νm η m hm M (q s) (hq s hs) (Z s)
  have he := eq_zero_of_fast_exponential_decay W W' (circularFieldBound νp νm η m M)
    κ C T (fun s hs => (hd s hs).continuousAt.continuousWithinAt) hd hb
    (fun s hs => by simpa only [W,circularGauge_norm] using hdec s hs) hκ t ht
  apply norm_eq_zero.mp
  rw [← circularGauge_norm t (Z t)]
  exact norm_eq_zero.mpr he

theorem circular_fast_decay_unique (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M κ C T : ℝ) (q : ℝ → ℂ) (Z W : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η m (q t) (Z t)) t)
    (hW : ∀ t, T ≤ t → HasDerivAt W
      (circularLeadingField t (W t)+circularBoundedField νp νm η m (q t) (W t)) t)
    (hdec : ∀ t, T ≤ t → ‖Z t-W t‖ ≤ C*Real.exp (-κ*t))
    (hκ : circularFieldBound νp νm η m M < κ) (t : ℝ) (ht : T ≤ t) : Z t=W t := by
  apply sub_eq_zero.mp
  apply circular_fast_decay_zero νp νm η m hm M κ C T q (fun s => Z s-W s) hq _ hdec hκ t ht
  intro s hs
  apply ((hZ s hs).sub (hW s hs)).congr_deriv
  rw [circularLeadingField_sub,circularBoundedField_sub]
  abel


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialStability
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite spectral coefficients depend only on the matching finite profile jet. -/

open Polynomial
namespace DefocusingNLS

private theorem polynomial_mul_difference_dvd (D A B C E : ℂ[X])
    (hAB : D ∣ A-B) (hCE : D ∣ C-E) : D ∣ A*C-B*E := by
  have h := dvd_add (dvd_mul_of_dvd_left hAB C) (dvd_mul_of_dvd_right hCE B)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem spectralPolynomial_star_difference_dvd (P Q : ℂ[X]) (j : ℕ)
    (h : X^j ∣ P-Q) :
    X^j ∣ Polynomial.mapRingHom (starRingEnd ℂ) P-
      Polynomial.mapRingHom (starRingEnd ℂ) Q := by
  have hm := Polynomial.map_dvd (starRingEnd ℂ) h
  simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.coe_mapRingHom] using hm

theorem spectralPolynomial_coefficients_difference_dvd (m : ℕ) (P Q : ℂ[X]) (j : ℕ)
    (h : X^j ∣ P-Q) :
    X^j ∣ spectralDiagonalPolynomial m P-spectralDiagonalPolynomial m Q ∧
    X^j ∣ spectralCrossPolynomial m P-spectralCrossPolynomial m Q := by
  have hp (k : ℕ) : X^j ∣ P^k-Q^k := h.trans (sub_dvd_pow_sub_pow P Q k)
  have hs := spectralPolynomial_star_difference_dvd P Q j h
  have hsp (k : ℕ) : X^j ∣
      (Polynomial.mapRingHom (starRingEnd ℂ) P)^k-
      (Polynomial.mapRingHom (starRingEnd ℂ) Q)^k :=
    hs.trans (sub_dvd_pow_sub_pow _ _ k)
  constructor
  · unfold spectralDiagonalPolynomial
    rw [mul_assoc,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right (polynomial_mul_difference_dvd _ _ _ _ _ (hp m) (hsp m)) _
  · unfold spectralCrossPolynomial
    rw [mul_assoc,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right
      (polynomial_mul_difference_dvd _ _ _ _ _ (hp (m+1)) (hsp (m-1))) _

theorem spectralPolynomialResidual_coefficient_change (h ν η : ℂ)
    (A B A' B' U V : ℂ[X]) (j k : ℕ) (hkj : k < j)
    (hA : X^j ∣ A'-A) (hB : X^j ∣ B'-B) :
    (spectralPolynomialResidual h ν η A' B' U V).coeff k=
      (spectralPolynomialResidual h ν η A B U V).coeff k := by
  have hAU := (X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hA U)) k hkj
  have hBV := (X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hB V)) k hkj
  have heA : (A'*U).coeff k=(A*U).coeff k := by
    rw [sub_mul,coeff_sub] at hAU
    exact sub_eq_zero.mp hAU
  have heB : (B'*V).coeff k=(B*V).coeff k := by
    rw [sub_mul,coeff_sub] at hBV
    exact sub_eq_zero.mp hBV
  simp only [spectralPolynomialResidual,coeff_sub,heA,heB]

theorem spectralOutgoingPolynomial_coeff_stable (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j k : ℕ) (hk : k ≤ j) :
    (spectralOutgoingPolynomial νp νm η m P c (j+1)).1.coeff k=
      (spectralOutgoingPolynomial νp νm η m P c j).1.coeff k ∧
    (spectralOutgoingPolynomial νp νm η m P c (j+1)).2.coeff k=
      (spectralOutgoingPolynomial νp νm η m P c j).2.coeff k := by
  have hne : j+1 ≠ k := by omega
  simp [spectralOutgoingPolynomial,coeff_monomial,hne]

theorem spectralOutgoingPolynomial_profile_jet (νp νm η : ℂ) (m : ℕ)
    (P Q : ℂ[X]) (c : ℂ × ℂ) (J i : ℕ) (hi : i ≤ J)
    (hPQ : X^J ∣ P-Q) :
    spectralOutgoingPolynomial νp νm η m P c i=
      spectralOutgoingPolynomial νp νm η m Q c i := by
  obtain ⟨hA,hB⟩ := spectralPolynomial_coefficients_difference_dvd m P Q J hPQ
  have hsA := spectralPolynomial_star_difference_dvd
    (spectralDiagonalPolynomial m P) (spectralDiagonalPolynomial m Q) J hA
  have hsB := spectralPolynomial_star_difference_dvd
    (spectralCrossPolynomial m P) (spectralCrossPolynomial m Q) J hB
  induction i with
  | zero => rfl
  | succ i ih =>
    have hiJ : i < J := by omega
    have he := ih (by omega)
    let U := spectralOutgoingPolynomial νp νm η m Q c i
    have hp : (spectralPolynomialResidualPair νp νm η m P U).1.coeff i=
        (spectralPolynomialResidualPair νp νm η m Q U).1.coeff i :=
      spectralPolynomialResidual_coefficient_change 1 νp η _ _ _ _ U.1 U.2 J i hiJ hA hB
    have hm : (spectralPolynomialResidualPair νp νm η m P U).2.coeff i=
        (spectralPolynomialResidualPair νp νm η m Q U).2.coeff i :=
      spectralPolynomialResidual_coefficient_change (-1) νm η _ _ _ _ U.2 U.1 J i hiJ hsA hsB
    simp only [spectralOutgoingPolynomial,he]
    change (U.1+_,U.2+_)=(U.1+_,U.2+_)
    rw [hp,hm]

theorem spectralOutgoingPolynomial_coeff_initial (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j k i : ℕ) (hjk : j ≤ k) (hi : i ≤ j) :
    (spectralOutgoingPolynomial νp νm η m P c k).1.coeff i=
      (spectralOutgoingPolynomial νp νm η m P c j).1.coeff i ∧
    (spectralOutgoingPolynomial νp νm η m P c k).2.coeff i=
      (spectralOutgoingPolynomial νp νm η m P c j).2.coeff i := by
  induction k with
  | zero =>
    have hj : j=0 := by omega
    subst j
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    by_cases hj : j=k+1
    · subst j; exact ⟨rfl,rfl⟩
    · have hjk' : j ≤ k := by omega
      have hs := spectralOutgoingPolynomial_coeff_stable νp νm η m P c k i (hi.trans hjk')
      have hh := ih hjk'
      exact ⟨hs.1.trans hh.1,hs.2.trans hh.2⟩

theorem spectralOutgoingPolynomial_order_difference (νp νm η : ℂ) (m : ℕ)
    (P Q : ℂ[X]) (c : ℂ × ℂ) (j k : ℕ) (hjk : j ≤ k)
    (hPQ : X^j ∣ P-Q) :
    X^(j+1) ∣ (spectralOutgoingPolynomial νp νm η m Q c k).1-
      (spectralOutgoingPolynomial νp νm η m P c j).1 ∧
    X^(j+1) ∣ (spectralOutgoingPolynomial νp νm η m Q c k).2-
      (spectralOutgoingPolynomial νp νm η m P c j).2 := by
  have he := spectralOutgoingPolynomial_profile_jet νp νm η m P Q c j j le_rfl hPQ
  rw [he]
  constructor
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,(spectralOutgoingPolynomial_coeff_initial νp νm η m Q c j k i hjk
      (by omega)).1,sub_self]
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,(spectralOutgoingPolynomial_coeff_initial νp νm η m Q c j k i hjk
      (by omega)).2,sub_self]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralExpansionUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Independence of the truncation used to construct a coupled outgoing solution. -/

open Polynomial Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPolynomialJet_sub (U V : ℂ[X] × ℂ[X]) (t : ℝ) :
    circularPolynomialJet (U-V) t=circularPolynomialJet U t-circularPolynomialJet V t := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [circularPolynomialJet,radialExteriorPolynomialFunction,radialPolynomialEuler,
      derivative_sub,mul_sub]

theorem circularPolynomialJet_factor_decay (U : ℂ[X] × ℂ[X]) (j : ℕ)
    (hU : X^j ∣ U.1) (hV : X^j ∣ U.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖circularPolynomialJet U t‖ ≤ C*Real.exp (-(2*(j : ℝ))*t) := by
  obtain ⟨C,hC,hCb⟩ := radialPolynomialJet_factor_decay U.1 j hU
  obtain ⟨D,hD,hDb⟩ := radialPolynomialJet_factor_decay U.2 j hV
  refine ⟨max C D,le_max_of_le_left hC,?_⟩
  intro t ht
  change max ‖radialPolynomialJet U.1 t‖ ‖radialPolynomialJet U.2 t‖ ≤ _
  apply max_le
  · exact (hCb t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · exact (hDb t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

theorem circular_profile_expansions_difference (ν νp νm η b : ℂ) (n : ℕ)
    (c : ℂ × ℂ) (j k : ℕ) (hjk : j ≤ k) (v w : CircularTailSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖(circularPolynomialJet (spectralOutgoingPolynomial νp νm η n
          (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t)-
       (circularPolynomialJet (spectralOutgoingPolynomial νp νm η n
          (radialExteriorExpansion ν n b k) c k) t+circularUnweight (2*(k : ℝ)) w t)‖ ≤
        C*Real.exp (-(2*(j : ℝ))*t) := by
  let U := spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b j) c j
  let V := spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b k) c k
  have hPQ : X^j ∣ radialExteriorExpansion ν n b j-radialExteriorExpansion ν n b k := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,radialExteriorExpansion_coeff_initial ν n b j k i hjk (by omega),sub_self]
  obtain ⟨hU,hV⟩ := spectralOutgoingPolynomial_order_difference νp νm η n
    (radialExteriorExpansion ν n b j) (radialExteriorExpansion ν n b k) c j k hjk hPQ
  have hpow : (X : ℂ[X])^j ∣ X^(j+1) := pow_dvd_pow X (Nat.le_succ j)
  obtain ⟨C,hC,hCb⟩ := circularPolynomialJet_factor_decay (V-U) j
    (hpow.trans hU) (hpow.trans hV)
  refine ⟨C+‖v‖+‖w‖,by positivity,?_⟩
  intro t ht
  have hE : Real.exp (-(2*(k : ℝ))*t) ≤ Real.exp (-(2*(j : ℝ))*t) := by
    apply Real.exp_le_exp.mpr
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    nlinarith
  have hpoly : ‖circularPolynomialJet U t-circularPolynomialJet V t‖ ≤
      C*Real.exp (-(2*(j : ℝ))*t) := by
    simpa only [circularPolynomialJet_sub,norm_sub_rev] using hCb t ht
  change ‖(circularPolynomialJet U t+circularUnweight (2*(j : ℝ)) v t)-
    (circularPolynomialJet V t+circularUnweight (2*(k : ℝ)) w t)‖ ≤ _
  have he : (circularPolynomialJet U t+circularUnweight (2*(j : ℝ)) v t)-
      (circularPolynomialJet V t+circularUnweight (2*(k : ℝ)) w t)=
      (circularPolynomialJet U t-circularPolynomialJet V t)+
        circularUnweight (2*(j : ℝ)) v t-circularUnweight (2*(k : ℝ)) w t := by abel
  rw [he]
  calc
    _ ≤ ‖circularPolynomialJet U t-circularPolynomialJet V t‖+
        ‖circularUnweight (2*(j : ℝ)) v t‖+‖circularUnweight (2*(k : ℝ)) w t‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C*Real.exp (-(2*(j : ℝ))*t)+Real.exp (-(2*(j : ℝ))*t)*‖v‖+
        Real.exp (-(2*(k : ℝ))*t)*‖w‖ :=
      add_le_add (add_le_add hpoly (circularUnweight_norm _ _ v)) (circularUnweight_norm _ _ w)
    _ ≤ C*Real.exp (-(2*(j : ℝ))*t)+Real.exp (-(2*(j : ℝ))*t)*‖v‖+
        Real.exp (-(2*(j : ℝ))*t)*‖w‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    _ = _ := by ring

theorem circular_outgoing_orders_unique (ν νp νm η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (c : ℂ × ℂ) (j k : ℕ) (hjk : j ≤ k) (v w : CircularTailSpace)
    (M T : ℝ) (q : ℝ → ℂ) (Z W : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η n (q t) (Z t)) t)
    (hW : ∀ t, T ≤ t → HasDerivAt W
      (circularLeadingField t (W t)+circularBoundedField νp νm η n (q t) (W t)) t)
    (heZ : ∀ t, T ≤ t → Z t=circularPolynomialJet
      (spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b j) c j) t+
        circularUnweight (2*(j : ℝ)) v t)
    (heW : ∀ t, T ≤ t → W t=circularPolynomialJet
      (spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b k) c k) t+
        circularUnweight (2*(k : ℝ)) w t)
    (hκ : circularFieldBound νp νm η n M < 2*(j : ℝ)) :
    ∀ t, max T 0 ≤ t → Z t=W t := by
  obtain ⟨C,_,hC⟩ := circular_profile_expansions_difference ν νp νm η b n c j k hjk v w
  intro t ht
  apply circular_fast_decay_unique νp νm η n hn M (2*(j : ℝ)) C (max T 0) q Z W
    (fun s hs => hq s ((le_max_left _ _).trans hs))
    (fun s hs => hZ s ((le_max_left _ _).trans hs))
    (fun s hs => hW s ((le_max_left _ _).trans hs)) _ hκ t ht
  intro s hs
  rw [heZ s ((le_max_left _ _).trans hs),heW s ((le_max_left _ _).trans hs)]
  exact hC s ((le_max_right _ _).trans hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local Lipschitz control of the actual odd-power coefficient pair. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralCoefficient_lipschitz (m : ℕ) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q p : ℂ, ‖q‖ ≤ M → ‖p‖ ≤ M →
      ‖(spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p,
        spectralCrossCoefficient m q-spectralCrossCoefficient m p)‖ ≤ K*‖q-p‖ := by
  let F := fun q : ℂ => (spectralDiagonalCoefficient m q,spectralCrossCoefficient m q)
  have hF : ContDiff ℝ 1 F := by
    have hi : ContDiff ℝ 1 (fun q : ℂ => q) := contDiff_id
    have hs : ContDiff ℝ 1 (fun q : ℂ => star q) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
    exact ((contDiff_const.mul (hi.pow m)).mul (hs.pow m)).prodMk
      ((contDiff_const.mul (hi.pow (m+1))).mul (hs.pow (m-1)))
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : ℕ∞ω)≠0)
    (convex_closedBall (0 : ℂ) M) (isCompact_closedBall (0 : ℂ) M)
  refine ⟨K,K.coe_nonneg,?_⟩
  intro q p hq hp
  exact hK.norm_sub_le (by simpa only [Metric.mem_closedBall,dist_zero_right] using hq)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hp)

theorem circularBoundedField_coefficient_difference (νp νm η : ℂ) (m : ℕ)
    (q p : ℂ) (z : E₄) :
    circularBoundedField νp νm η m q z-circularBoundedField νp νm η m p z=
      circularCoefficientAction
        (spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p)
        (spectralCrossCoefficient m q-spectralCrossCoefficient m p) z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularBoundedField,circularCoefficientAction,Prod.fst_sub,Prod.snd_sub,star_sub]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded extensions of the approximate column and its normalized residual. -/

open scoped BoundedContinuousFunction
open Polynomial
namespace DefocusingNLS

theorem boundedCircularPolynomialJet_eq (U : ℂ[X] × ℂ[X]) (t : ℝ) (ht : 0 ≤ t) :
    circularTailEvaluation (boundedCircularPolynomialJet U) t=circularPolynomialJet U t := by
  change ((boundedRadialPolynomial U.1 t,
    boundedRadialPolynomial (radialPolynomialEuler U.1) t),
    (boundedRadialPolynomial U.2 t,
    boundedRadialPolynomial (radialPolynomialEuler U.2) t))=circularPolynomialJet U t
  simp only [boundedRadialPolynomial_nonneg _ t ht,circularPolynomialJet]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailLinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward circular integral is a bounded complex-linear operator. -/

open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularTailCLM_norm (κ : ℝ) (hκ : 0 < κ) :
    ‖circularTailCLM κ hκ‖ ≤ 1/κ := by
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldOperator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex-linear coefficient operators and their polynomial dependence on the spectral parameter. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularFieldOperator_evaluation (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (circularFieldOperator νp νm η m hm q v) t=
      circularBoundedField νp νm η m (q t) (circularTailEvaluation v t) := rfl

theorem circularFieldOperator_norm (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) :
    ‖circularFieldOperator νp νm η m hm q‖ ≤ circularFieldBound νp νm η m ‖q‖ := by
  exact LinearMap.mkContinuous_norm_le _ (circularFieldBound_nonneg νp νm η m ‖q‖) _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic dependence of the actual coupled coefficient operator on the spectral parameter. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

local instance instIsBoundedSMulComplexContinuousLinearMapIdCircularTailSpace : IsBoundedSMul ℂ (CircularTailSpace →L[ℂ] CircularTailSpace) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := CircularTailSpace →L[ℂ] CircularTailSpace))

theorem circularBoundedField_shift_eq (νp νm η lam : ℂ) (m : ℕ) (q : ℂ) (z : E₄) :
    circularBoundedField (νp-2*lam) (νm-2*lam) η m q z=
      circularBoundedField νp νm η m q z+
      (lam/2) • (circularBoundedField (νp-2) (νm-2) η m q z-
        circularBoundedField (νp+2) (νm+2) η m q z)+
      (lam^2/2) • (circularBoundedField (νp-2) (νm-2) η m q z+
        circularBoundedField (νp+2) (νm+2) η m q z-
        (2 : ℂ) • circularBoundedField νp νm η m q z) := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularBoundedField,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals ring

theorem circularFieldOperator_shift_eq (νp νm η lam : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) :
    circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q=
      circularFieldOperator νp νm η m hm q+
      (lam/2) • (circularFieldOperator (νp-2) (νm-2) η m hm q-
        circularFieldOperator (νp+2) (νm+2) η m hm q)+
      (lam^2/2) • (circularFieldOperator (νp-2) (νm-2) η m hm q+
        circularFieldOperator (νp+2) (νm+2) η m hm q-
        (2 : ℂ) • circularFieldOperator νp νm η m hm q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro t
    exact congrArg Prod.fst (circularBoundedField_shift_eq νp νm η lam m (q t)
      (circularTailEvaluation v t))
  · apply BoundedContinuousFunction.ext
    intro t
    exact congrArg Prod.snd (circularBoundedField_shift_eq νp νm η lam m (q t)
      (circularTailEvaluation v t))

theorem circularFieldOperator_analyticAt (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun lam => circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q) z := by
  simp_rw [circularFieldOperator_shift_eq]
  have hi : AnalyticAt ℂ (fun lam : ℂ => lam) z := analyticAt_id
  exact (analyticAt_const.add (hi.div_const.smul analyticAt_const)).add
    ((hi.pow 2).div_const.smul analyticAt_const)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralResolventAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted spectral correction resolvent is holomorphic wherever the tail contracts. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularCorrection_isUnit (κ : ℝ) (hκ : 0 < κ) (νp νm η : ℂ)
    (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (hgap : circularFieldBound νp νm η m ‖q‖ < κ) :
    IsUnit (1-circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q) := by
  have hn : ‖circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q‖ < 1 := by
    calc
      _ ≤ ‖circularTailCLM κ hκ‖*‖circularFieldOperator νp νm η m hm q‖ :=
        (circularTailCLM κ hκ).opNorm_comp_le (circularFieldOperator νp νm η m hm q)
      _ ≤ (1/κ)*circularFieldBound νp νm η m ‖q‖ :=
        mul_le_mul (circularTailCLM_norm κ hκ) (circularFieldOperator_norm νp νm η m hm q)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
      _ < 1 := by rw [one_div_mul_eq_div]; exact (div_lt_one hκ).mpr hgap
  convert! (isUnit_one_sub_of_norm_lt_one
    (R := CircularTailSpace →L[ℂ] CircularTailSpace)
    (x := circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q) (by convert! hn))

theorem circularCorrectionResolvent_analyticAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ)
    (hgap : circularFieldBound (νp-2*z) (νm-2*z) η m ‖q‖ < κ) :
    AnalyticAt ℂ (circularCorrectionResolvent κ hκ νp νm η m hm q) z := by
  let D := fun lam => 1-circularTailCLM κ hκ*
    circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q
  have hp : AnalyticAt ℂ (fun lam => circularTailCLM κ hκ*
      circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q) z := by
    convert! (AnalyticAt.mul (𝕜 := ℂ) (A := CircularTailSpace →L[ℂ] CircularTailSpace) (z := z)
      (f := fun _ : ℂ => circularTailCLM κ hκ)
      (g := fun lam => circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q)
      (by exact analyticAt_const)
      (by convert! circularFieldOperator_analyticAt νp νm η m hm q z))
  have hD : AnalyticAt ℂ D z := by
    convert! (analyticAt_const (v := (1 : CircularTailSpace →L[ℂ] CircularTailSpace))).sub
      hp
  have hu : IsUnit (D z) := circularCorrection_isUnit κ hκ _ _ η m hm q hgap
  have hi : AnalyticAt ℂ Ring.inverse (D z) := by
    have hi := analyticAt_inverse (𝕜 := ℂ)
      (A := CircularTailSpace →L[ℂ] CircularTailSpace)
      (by convert! hu.unit)
    convert! hi using 1
    all_goals try with_reducible_and_instances rfl
  exact hi.comp hD

theorem circularCorrectionResolvent_solve (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (lam : ℂ)
    (hgap : circularFieldBound (νp-2*lam) (νm-2*lam) η m ‖q‖ < κ)
    (r : CircularTailSpace) :
    let v := circularCorrectionResolvent κ hκ νp νm η m hm q lam (circularTailCLM κ hκ r)
    v=circularTailCLM κ hκ (circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q v+r) := by
  intro v
  have hu := circularCorrection_isUnit κ hκ (νp-2*lam) (νm-2*lam) η m hm q hgap
  have he := congrArg (fun A : CircularTailSpace →L[ℂ] CircularTailSpace =>
    A (circularTailCLM κ hκ r)) (Ring.mul_inverse_cancel _ hu)
  change v-circularTailCLM κ hκ
    (circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q v)=circularTailCLM κ hκ r at he
  rw [map_add]
  simpa only [add_comm] using sub_eq_iff_eq_add.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAnalyticCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic forcing gives the actual bounded spectral correction, with its equation and estimate. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "End₄" => CircularTailSpace →L[ℂ] CircularTailSpace

theorem circularResolvedCorrection_analyticAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp-2*z) (νm-2*z) η m ‖q‖ < κ) :
    AnalyticAt ℂ (circularResolvedCorrection κ hκ νp νm η m hm q r) z := by
  have hi := circularCorrectionResolvent_analyticAt κ hκ νp νm η m hm q z hgap
  have ht : AnalyticAt ℂ (fun lam => circularTailCLM κ hκ (r lam)) z := by
    convert! ((circularTailCLM κ hκ).analyticAt (r z)).comp hr
  have ha : AnalyticAt ℂ (fun p : End₄ × CircularTailSpace => p.1 p.2)
      (circularCorrectionResolvent κ hκ νp νm η m hm q z,circularTailCLM κ hκ (r z)) := by
    convert! ((ContinuousLinearMap.apply ℂ CircularTailSpace).flip).analyticAt_bilinear
      (circularCorrectionResolvent κ hκ νp νm η m hm q z,circularTailCLM κ hκ (r z))
  exact ha.comp₂ hi ht

theorem circularResolvedCorrection_hasDerivAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (lam : ℂ)
    (hgap : circularFieldBound (νp-2*lam) (νm-2*lam) η m ‖q‖ < κ) (t : ℝ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r lam
    HasDerivAt (circularTailEvaluation v)
      (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
        circularBoundedField (νp-2*lam) (νm-2*lam) η m (q t) (circularTailEvaluation v t)+
        circularTailEvaluation (r lam) t) t := by
  intro v
  let B := circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q
  have hv : circularTail κ hκ (B v+r lam)=v :=
    (circularCorrectionResolvent_solve κ hκ νp νm η m hm q lam hgap (r lam)).symm
  have hd := circularTail_hasDerivAt κ hκ (B v+r lam) t
  dsimp only at hd
  rw [hv] at hd
  apply hd.congr_deriv
  have he := circularFieldOperator_evaluation (νp-2*lam) (νm-2*lam) η m hm q v t
  change circularTailEvaluation (B v) t=_ at he
  rw [← he]
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularTailEvaluation,circularLeadingField,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,BoundedContinuousFunction.add_apply]
    abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic coefficients of the finite slow-column expansions. -/

open Polynomial
namespace DefocusingNLS

theorem polynomial_mul_coeff_analytic (A : ℂ[X]) (U : ℂ → ℂ[X]) (z : ℂ)
    (hU : ∀ k, AnalyticAt ℂ (fun lam => (U lam).coeff k) z) (k : ℕ) :
    AnalyticAt ℂ (fun lam => (A*U lam).coeff k) z := by
  simp_rw [Polynomial.coeff_mul]
  exact (Finset.HasAntidiagonal.antidiagonal k).analyticAt_fun_sum (fun i _ => analyticAt_const.mul (hU i.2))

theorem spectralPolynomialResidual_coeff_analytic (h η : ℂ) (ν : ℂ → ℂ)
    (A B : ℂ[X]) (U V : ℂ → ℂ[X]) (z : ℂ) (hν : AnalyticAt ℂ ν z)
    (hU : ∀ k, AnalyticAt ℂ (fun lam => (U lam).coeff k) z)
    (hV : ∀ k, AnalyticAt ℂ (fun lam => (V lam).coeff k) z) (k : ℕ) :
    AnalyticAt ℂ (fun lam => (spectralPolynomialResidual h (ν lam) η A B (U lam) (V lam)).coeff k) z := by
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative]
  exact (((((analyticAt_const.mul (analyticAt_const.mul (hU k))).add
    (((analyticAt_const.mul hν).add analyticAt_const).mul (analyticAt_const.mul (hU k)))).add
    ((hν.mul (hν.add analyticAt_const) |>.sub analyticAt_const).mul (hU k))).sub
    (analyticAt_const.mul ((hU (k+1)).mul analyticAt_const))).sub
    (polynomial_mul_coeff_analytic A U z hU k)).sub
    (polynomial_mul_coeff_analytic B V z hV k)

theorem spectralOutgoingPolynomial_coeff_analytic (νp νm : ℂ → ℂ) (η : ℂ)
    (m : ℕ) (P : ℂ[X]) (c : ℂ × ℂ) (z : ℂ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) (j k : ℕ) :
    AnalyticAt ℂ (fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).1.coeff k) z ∧
    AnalyticAt ℂ (fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).2.coeff k) z := by
  induction j generalizing k with
  | zero => exact ⟨analyticAt_const,analyticAt_const⟩
  | succ j ih =>
    let Up := fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).1
    let Um := fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).2
    have hRp := spectralPolynomialResidual_coeff_analytic 1 η νp
      (spectralDiagonalPolynomial m P) (spectralCrossPolynomial m P) Up Um z hp
      (fun k => (ih k).1) (fun k => (ih k).2) j
    have hRm := spectralPolynomialResidual_coeff_analytic (-1) η νm
      (Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial m P))
      (Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial m P)) Um Up z hm
      (fun k => (ih k).2) (fun k => (ih k).1) j
    constructor
    · change AnalyticAt ℂ (fun lam => (Up lam).coeff k+
        (monomial (j+1) ((spectralPolynomialResidualPair (νp lam) (νm lam) η m P
          (Up lam,Um lam)).1.coeff j/(Complex.I*(j+1 : ℕ)))).coeff k) z
      simp only [coeff_monomial]
      by_cases he : j+1=k
      · simp only [he,ite_true, if_true]
        exact (ih k).1.add hRp.div_const
      · simp only [he,ite_false, if_false,add_zero]
        exact (ih k).1
    · change AnalyticAt ℂ (fun lam => (Um lam).coeff k+
        (monomial (j+1) ((spectralPolynomialResidualPair (νp lam) (νm lam) η m P
          (Up lam,Um lam)).2.coeff j/(-Complex.I*(j+1 : ℕ)))).coeff k) z
      simp only [coeff_monomial]
      by_cases he : j+1=k
      · simp only [he,ite_true, if_true]
        exact (ih k).2.add hRm.div_const
      · simp only [he,ite_false, if_false,add_zero]
        exact (ih k).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedPolynomialAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite holomorphic coefficient families define holomorphic bounded exterior data. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialPolynomial_finite (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    boundedRadialPolynomial P=
      ∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialPolynomial (X^k) := by
  apply BoundedContinuousFunction.ext
  intro t
  change P.eval (radialExteriorClampedVariable t : ℂ)=
    (BoundedContinuousFunction.evalCLM ℂ t)
      (∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialPolynomial (X^k))
  simp only [map_sum,map_smul,BoundedContinuousFunction.evalCLM_apply,
    boundedRadialPolynomial_apply,smul_eq_mul,eval_pow,eval_X]
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) _

theorem boundedRadialPolynomial_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => boundedRadialPolynomial (P lam)) z := by
  have he : (fun lam => boundedRadialPolynomial (P lam))=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k • boundedRadialPolynomial (X^k) := by
    funext lam
    exact boundedRadialPolynomial_finite (P lam) d (hd lam)
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).smul analyticAt_const)

theorem polynomial_eval_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z x : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => (P lam).eval x) z := by
  have he : (fun lam => (P lam).eval x)=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k*x^k := by
    funext lam
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hd lam)) x
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).mul analyticAt_const)

theorem spectralPolynomialJet_analyticAt (νp νm : ℂ → ℂ) (η : ℂ)
    (m : ℕ) (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (z : ℂ) (t : ℝ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) :
    AnalyticAt ℂ (fun lam => circularPolynomialJet
      (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j) t) z := by
  let U := fun lam => spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j
  have hd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp lam) (νm lam) η m P c j
  have hc (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic νp νm η m P c z hp hm j k
  have hEuler (Q : ℂ[X]) (hQ : Q.natDegree ≤ j) : (radialPolynomialEuler Q).natDegree ≤ j := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [radialPolynomialEuler_coeff,coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hk),mul_zero]
  have h1 := polynomial_eval_analyticAt (fun lam => (U lam).1) j z
    (Real.exp (-2*t) : ℂ) (fun lam => (hd lam).1) (fun k => (hc k).1)
  have h2 := polynomial_eval_analyticAt (fun lam => (U lam).2) j z
    (Real.exp (-2*t) : ℂ) (fun lam => (hd lam).2) (fun k => (hc k).2)
  have h1' := polynomial_eval_analyticAt (fun lam => radialPolynomialEuler (U lam).1) j z
    (Real.exp (-2*t) : ℂ) (fun lam => hEuler _ (hd lam).1) (fun k => by
      simp only [radialPolynomialEuler_coeff]
      exact analyticAt_const.mul (hc k).1)
  have h2' := polynomial_eval_analyticAt (fun lam => radialPolynomialEuler (U lam).2) j z
    (Real.exp (-2*t) : ℂ) (fun lam => hEuler _ (hd lam).2) (fun k => by
      simp only [radialPolynomialEuler_coeff]
      exact analyticAt_const.mul (hc k).2)
  exact (h1.prod h1').prod (h2.prod h2')

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientForcing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coefficient functions for the normalized actual-profile error. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_bounded_normalized_coefficients (m : ℕ) (κ : ℝ)
    (q p e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t-p t=(Real.exp (-κ*t) : ℂ)*e t) :
    ∃ A B : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
      A t=(Real.exp (κ*t) : ℂ)*(spectralDiagonalCoefficient m (q t)-
        spectralDiagonalCoefficient m (p t)) ∧
      B t=(Real.exp (κ*t) : ℂ)*(spectralCrossCoefficient m (q t)-
        spectralCrossCoefficient m (p t)) := by
  let M := max ‖q‖ ‖p‖
  obtain ⟨K,hK,hLip⟩ := spectralCoefficient_lipschitz m M
  let F : ℝ → ℂ × ℂ := fun t => Real.exp (κ*max t 0) •
    (spectralDiagonalCoefficient m (q (max t 0))-spectralDiagonalCoefficient m (p (max t 0)),
     spectralCrossCoefficient m (q (max t 0))-spectralCrossCoefficient m (p (max t 0)))
  have hF : Continuous F := by
    dsimp [F,spectralDiagonalCoefficient,spectralCrossCoefficient]
    fun_prop
  have hbound (t : ℝ) : ‖F t‖ ≤ K*‖e‖ := by
    let s := max t 0
    have hs : 0 ≤ s := le_max_right t 0
    have he : Real.exp (κ*s)*Real.exp (-κ*s)=1 := by
      rw [← Real.exp_add]
      simp
    have hdiff : ‖q s-p s‖ ≤ Real.exp (-κ*s)*‖e‖ := by
      rw [hqe s hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (e.norm_coe_le_norm s) (Real.exp_nonneg _)
    change ‖Real.exp (κ*s) • (_ : ℂ × ℂ)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (κ*s)*(K*‖q s-p s‖) :=
        mul_le_mul_of_nonneg_left (hLip (q s) (p s)
          ((q.norm_coe_le_norm s).trans (le_max_left _ _))
          ((p.norm_coe_le_norm s).trans (le_max_right _ _))) (Real.exp_nonneg _)
      _ ≤ Real.exp (κ*s)*(K*(Real.exp (-κ*s)*‖e‖)) := by gcongr
      _ = K*‖e‖ := by
        calc
          _ = (Real.exp (κ*s)*Real.exp (-κ*s))*(K*‖e‖) := by ring
          _ = _ := by rw [he,one_mul]
  let G : ℝ →ᵇ ℂ × ℂ := BoundedContinuousFunction.ofNormedAddCommGroup F hF (K*‖e‖) hbound
  refine ⟨(ContinuousLinearMap.fst ℂ ℂ ℂ).compLeftContinuousBounded ℝ G,
    (ContinuousLinearMap.snd ℂ ℂ ℂ).compLeftContinuousBounded ℝ G,?_⟩
  intro t ht
  change (F t).1=_ ∧ (F t).2=_
  simp [F,max_eq_left ht,Complex.real_smul]

theorem circularCoefficientForcing_analyticAt (A B : ℝ →ᵇ ℂ)
    (f g : ℂ → ℝ →ᵇ ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun lam => circularCoefficientForcing A B (f lam) (g lam)) z := by
  have hp : AnalyticAt ℂ (fun lam => A*f lam+B*g lam) z :=
    (analyticAt_const.mul hf).add (analyticAt_const.mul hg)
  have hm : AnalyticAt ℂ (fun lam => star A*g lam+star B*f lam) z :=
    (analyticAt_const.mul hg).add (analyticAt_const.mul hf)
  exact (((boundedZeroFirst).analyticAt _).comp hp).prod
    (((boundedZeroFirst).analyticAt _).comp hm)

theorem circularCoefficientForcing_evaluation (A B f g : ℝ →ᵇ ℂ) (t : ℝ) :
    circularTailEvaluation (circularCoefficientForcing A B f g) t=
      circularCoefficientAction (A t) (B t) ((f t,0),(g t,0)) := rfl

theorem circularCoefficientForcing_normalized (A B f g : ℝ →ᵇ ℂ)
    (νp νm η : ℂ) (m : ℕ) (κ t : ℝ) (q p : ℂ)
    (Z : (ℂ × ℂ) × (ℂ × ℂ)) (hf : f t=Z.1.1) (hg : g t=Z.2.1)
    (hA : A t=(Real.exp (κ*t) : ℂ)*
      (spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p))
    (hB : B t=(Real.exp (κ*t) : ℂ)*
      (spectralCrossCoefficient m q-spectralCrossCoefficient m p)) :
    circularTailEvaluation (circularCoefficientForcing A B f g) t=
      Real.exp (κ*t) • (circularBoundedField νp νm η m q Z-
        circularBoundedField νp νm η m p Z) := by
  rw [circularCoefficientForcing_evaluation,circularBoundedField_coefficient_difference,hA,hB,hf,hg]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularCoefficientAction,Prod.smul_mk,Complex.real_smul,star_mul,
      Complex.star_def,Complex.conj_ofReal]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedResidual
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A canonical, holomorphic choice of the normalized finite spectral residual. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem spectralDropPolynomial_coeff (P : ℂ[X]) (j k : ℕ) :
    (spectralDropPolynomial P j).coeff k=P.coeff (k+j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [spectralDropPolynomial,Function.iterate_succ_apply',coeff_divX]
    change (spectralDropPolynomial P j).coeff (k+1)=_
    rw [ih]
    congr 1
    omega

theorem spectralDropPolynomial_factor (P : ℂ[X]) (j : ℕ) (hj : X^j ∣ P) :
    X^j*spectralDropPolynomial P j=P := by
  obtain ⟨Q,hQ⟩ := hj
  have hdrop : spectralDropPolynomial P j=Q := by
    ext k
    rw [spectralDropPolynomial_coeff,hQ,coeff_X_pow_mul]
  rw [hdrop]
  exact hQ.symm

theorem spectralDropPolynomial_degree (P : ℂ[X]) (j : ℕ) :
    (spectralDropPolynomial P j).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [spectralDropPolynomial_coeff]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem spectralPolynomialResidual_degree (h ν η : ℂ) (A B U V : ℂ[X])
    (j : ℕ) (hU : U.natDegree ≤ j) (hV : V.natDegree ≤ j) :
    (spectralPolynomialResidual h ν η A B U V).natDegree ≤ j+A.natDegree+B.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hu : U.coeff k=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hu' : U.coeff (k+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ha : (A*U).coeff k=0 := coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega))
  have hb : (B*V).coeff k=0 := coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega))
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,hu,hu',ha,hb,mul_zero,zero_mul,
    add_zero,sub_zero]

theorem boundedRadialResidual_finite (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    boundedRadialResidual P=
      ∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialResidual (X^k) := by
  apply BoundedContinuousFunction.ext
  intro t
  change (0,-P.eval (radialExteriorClampedVariable t : ℂ))=
    (BoundedContinuousFunction.evalCLM ℂ t)
      (∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialResidual (X^k))
  rw [map_sum]
  simp only [map_smul,BoundedContinuousFunction.evalCLM_apply,boundedRadialResidual_apply,
    boundedRadialPolynomial_apply,eval_pow,eval_X,Prod.smul_mk,
    smul_eq_mul,mul_neg]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp
  · simp only [Prod.snd_sum,Finset.sum_neg_distrib]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]

theorem boundedRadialResidual_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => boundedRadialResidual (P lam)) z := by
  have he : (fun lam => boundedRadialResidual (P lam))=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k • boundedRadialResidual (X^k) := by
    funext lam
    exact boundedRadialResidual_finite (P lam) d (hd lam)
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).smul analyticAt_const)

theorem spectralNormalizedResidual_eq (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(2*(j : ℝ))*t) •
        circularTailEvaluation (spectralNormalizedResidual νp νm η m P c j) t=
      -circularPolynomialResidualJet νp νm η m P
        (spectralOutgoingPolynomial νp νm η m P c j) t := by
  let R := spectralPolynomialResidualPair νp νm η m P
    (spectralOutgoingPolynomial νp νm η m P c j)
  have hd := spectralOutgoingPolynomial_residual νp νm η m P c j
  have hp := spectralDropPolynomial_factor R.1 j hd.1
  have hm := spectralDropPolynomial_factor R.2 j hd.2
  have he : (Real.exp (-(2*(j : ℝ))*t) : ℂ)=
      (Real.exp (-2*t) : ℂ)^j := by
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring
  have hfactor (Q : ℂ[X]) (hQ : X^j*spectralDropPolynomial Q j=Q) :
      radialExteriorPolynomialFunction Q t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*
          radialExteriorPolynomialFunction (spectralDropPolynomial Q j) t := by
    conv_lhs => rw [← hQ]
    simp only [radialExteriorPolynomialFunction,eval_mul,eval_pow,eval_X,he]
  have hp' := hfactor R.1 hp
  have hm' := hfactor R.2 hm
  change Real.exp (-(2*(j : ℝ))*t) •
    ((0,-boundedRadialPolynomial (spectralDropPolynomial R.1 j) t),
     (0,-boundedRadialPolynomial (spectralDropPolynomial R.2 j) t))=
    -((0,radialExteriorPolynomialFunction R.1 t),(0,radialExteriorPolynomialFunction R.2 t))
  simp only [boundedRadialPolynomial_nonneg _ t ht,Prod.smul_mk,Prod.neg_mk,
    smul_zero,neg_zero,Complex.real_smul,mul_neg,hp',hm']

theorem spectralNormalizedResidual_analyticAt (νp νm : ℂ → ℂ) (η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (z : ℂ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) :
    AnalyticAt ℂ (fun lam => spectralNormalizedResidual (νp lam) (νm lam) η m P c j) z := by
  let U := fun lam => spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j
  let A := spectralDiagonalPolynomial m P
  let B := spectralCrossPolynomial m P
  let A' := Polynomial.mapRingHom (starRingEnd ℂ) A
  let B' := Polynomial.mapRingHom (starRingEnd ℂ) B
  have hU (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic νp νm η m P c z hp hm j k
  have hUd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp lam) (νm lam) η m P c j
  have hplus : AnalyticAt ℂ (fun lam => boundedRadialResidual
      (spectralDropPolynomial (spectralPolynomialResidual 1 (νp lam) η A B
        (U lam).1 (U lam).2) j)) z := by
    apply boundedRadialResidual_analyticAt _ (j+A.natDegree+B.natDegree) z
    · intro lam
      exact (spectralDropPolynomial_degree _ j).trans
        (spectralPolynomialResidual_degree _ _ _ _ _ _ _ j (hUd lam).1 (hUd lam).2)
    · intro k
      simp only [spectralDropPolynomial_coeff]
      exact spectralPolynomialResidual_coeff_analytic 1 η νp A B
        (fun lam => (U lam).1) (fun lam => (U lam).2) z hp
        (fun k => (hU k).1) (fun k => (hU k).2) (k+j)
  have hminus : AnalyticAt ℂ (fun lam => boundedRadialResidual
      (spectralDropPolynomial (spectralPolynomialResidual (-1) (νm lam) η A' B'
        (U lam).2 (U lam).1) j)) z := by
    apply boundedRadialResidual_analyticAt _ (j+A'.natDegree+B'.natDegree) z
    · intro lam
      exact (spectralDropPolynomial_degree _ j).trans
        (spectralPolynomialResidual_degree _ _ _ _ _ _ _ j (hUd lam).2 (hUd lam).1)
    · intro k
      simp only [spectralDropPolynomial_coeff]
      exact spectralPolynomialResidual_coeff_analytic (-1) η νm A' B'
        (fun lam => (U lam).2) (fun lam => (U lam).1) z hm
        (fun k => (hU k).2) (fun k => (hU k).1) (k+j)
  exact hplus.prod hminus

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAnalyticTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The entire bounded forcing family for the actual-profile slow-column construction. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem spectralAnalyticTailData_analyticAt (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (A B : ℝ →ᵇ ℂ) (z : ℂ) :
    AnalyticAt ℂ (spectralAnalyticTailData νp νm η m P c j A B) z := by
  have hp : AnalyticAt ℂ (fun lam : ℂ => νp-2*lam) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hm : AnalyticAt ℂ (fun lam : ℂ => νm-2*lam) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hc (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic
    (fun lam => νp-2*lam) (fun lam => νm-2*lam) η m P c z hp hm j k
  have hd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp-2*lam) (νm-2*lam) η m P c j
  exact (circularCoefficientForcing_analyticAt A B _ _ z
    (boundedRadialPolynomial_analyticAt _ j z (fun lam => (hd lam).1) (fun k => (hc k).1))
    (boundedRadialPolynomial_analyticAt _ j z (fun lam => (hd lam).2) (fun k => (hc k).2))).add
      (spectralNormalizedResidual_analyticAt _ _ η m P c j z hp hm)

theorem spectralAnalyticTailData_normalized (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (A B q : ℝ →ᵇ ℂ)
    (hAB : ∀ t, 0 ≤ t →
      A t=(Real.exp ((2*(j : ℝ))*t) : ℂ)*(spectralDiagonalCoefficient m (q t)-
        spectralDiagonalCoefficient m (boundedRadialPolynomial P t)) ∧
      B t=(Real.exp ((2*(j : ℝ))*t) : ℂ)*(spectralCrossCoefficient m (q t)-
        spectralCrossCoefficient m (boundedRadialPolynomial P t)))
    (lam : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    let U := spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η m P c j
    Real.exp (-(2*(j : ℝ))*t) •
        circularTailEvaluation (spectralAnalyticTailData νp νm η m P c j A B lam) t=
      (circularBoundedField (νp-2*lam) (νm-2*lam) η m (q t) (circularPolynomialJet U t)-
        circularBoundedField (νp-2*lam) (νm-2*lam) η m
          (radialExteriorPolynomialFunction P t) (circularPolynomialJet U t))-
        circularPolynomialResidualJet (νp-2*lam) (νm-2*lam) η m P U t := by
  intro U
  have he := circularCoefficientForcing_normalized A B
    (boundedRadialPolynomial U.1) (boundedRadialPolynomial U.2)
    (νp-2*lam) (νm-2*lam) η m (2*(j : ℝ)) t (q t) (boundedRadialPolynomial P t)
    (circularPolynomialJet U t)
    (boundedRadialPolynomial_nonneg U.1 t ht) (boundedRadialPolynomial_nonneg U.2 t ht)
    (hAB t ht).1 (hAB t ht).2
  have hexp : Real.exp (-(2*(j : ℝ))*t)*Real.exp ((2*(j : ℝ))*t)=1 := by
    rw [← Real.exp_add]
    simp
  change Real.exp (-(2*(j : ℝ))*t) •
    (circularTailEvaluation (circularCoefficientForcing A B
      (boundedRadialPolynomial U.1) (boundedRadialPolynomial U.2)) t+
     circularTailEvaluation (spectralNormalizedResidual (νp-2*lam) (νm-2*lam) η m P c j) t)=_
  rw [smul_add,he,smul_smul,hexp,one_smul,spectralNormalizedResidual_eq _ _ _ _ _ _ _ t ht,
    boundedRadialPolynomial_nonneg P t ht]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing columns are locally holomorphic on every contracting parameter region. -/

open Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularUnweight_analyticAt (κ t : ℝ) (v : ℂ → CircularTailSpace) (z : ℂ)
    (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun lam => circularUnweight κ (v lam) t) z := by
  have he : (fun lam => circularUnweight κ (v lam) t)=
      fun lam => (Real.exp (-κ*t) : ℂ) • circularTailEvaluationCLM t (v lam) := by
    funext lam
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [circularUnweight,circularTailEvaluation,circularTailEvaluationCLM,
        ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
        BoundedContinuousFunction.evalCLM_apply,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,
        Complex.real_smul,smul_eq_mul]
  rw [he]
  have hc : AnalyticAt ℂ (fun _ : ℂ => (Real.exp (-κ*t) : ℂ)) z := analyticAt_const
  convert! hc.smul (((circularTailEvaluationCLM t).analyticAt (v z)).comp hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Applying the all-order slow-column construction to the canonical nonlinear profile. -/

open Polynomial Filter Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem canonical_circular_expansion_data (ν b : ℂ) (n : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν n b L) (hb : b ≠ 0) :
    ∃ q : ℝ →ᵇ ℂ,
      (∀ t, 0 ≤ t → q t=(radialExteriorCanonical ν n b L t).1) ∧
      ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ e : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
        q t-radialExteriorPolynomialFunction (radialExteriorExpansion ν n b j) t=
          (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t := by
  obtain ⟨hqcont,hqexp,_⟩ := radialExteriorCanonical_spec hX
  obtain ⟨q,hq⟩ := continuous_tendsto_halfLine_bounded
    (fun t => (radialExteriorCanonical ν n b L t).1) hqcont.fst b hqexp.tendsto.fst_nhds
  refine ⟨q,hq,?_⟩
  intro J
  obtain ⟨j,hJj,v,T,hv⟩ := radialExteriorCanonical_allOrders ν b n L hX hb J
  let P := radialExteriorExpansion ν n b j
  let κ : ℝ := 2*(j : ℝ)
  let f : ℝ → ℂ := fun t => (Real.exp (κ*t) : ℂ)*
    (q t-radialExteriorPolynomialFunction P t)
  have hf : Continuous f := by
    dsimp [f,radialExteriorPolynomialFunction]
    fun_prop
  have hef : ∀ᶠ t in atTop, ‖f t‖ ≤ ‖v‖ := by
    filter_upwards [eventually_ge_atTop (max T 0)] with t ht
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have he := congrArg Prod.fst (hv t htT)
    simp only [radialPolynomialJet,Prod.fst_add,radialExteriorUnweight,
      Prod.smul_fst,Complex.real_smul] at he
    have hexp : (Real.exp (κ*t) : ℂ)*(Real.exp (-κ*t) : ℂ)=1 := by
      rw [← Complex.ofReal_mul,← Real.exp_add]
      simp
    have heq : f t=(v t).1 := by
      dsimp [f]
      rw [hq t ht0,he]
      change (Real.exp (κ*t) : ℂ)*
        ((radialExteriorPolynomialFunction P t+(Real.exp (-κ*t) : ℂ)*(v t).1)-
          radialExteriorPolynomialFunction P t)=(v t).1
      rw [add_sub_cancel_left,← mul_assoc,hexp,one_mul]
    rw [heq]
    exact (norm_fst_le (v t)).trans (v.norm_coe_le_norm t)
  obtain ⟨e,he⟩ := exists_bounded_extension_nonneg f hf ⟨‖v‖,hef⟩
  refine ⟨j,hJj,e,?_⟩
  intro t ht
  rw [he t ht]
  change q t-radialExteriorPolynomialFunction P t=
    (Real.exp (-κ*t) : ℂ)*((Real.exp (κ*t) : ℂ)*
      (q t-radialExteriorPolynomialFunction P t))
  have hexp : (Real.exp (-κ*t) : ℂ)*(Real.exp (κ*t) : ℂ)=1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    simp
  rw [← mul_assoc,hexp,one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiated bounds for the constructed outgoing spectral columns -/

open Set Filter Topology Polynomial
open scoped ContDiff

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneous_circular_positive_derivatives
    (ν νp νm eta : ℂ) (m : ℕ) (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄)
    (L U M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ t, L < t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L < t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t)
    (hbq : ∀ t, U ≤ t → ‖q t‖ ≤ M) (hbY : ∀ t, U ≤ t → ‖Y t‖ ≤ M)
    (P : ℕ → ℂ[X] × ℂ[X])
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Y t = circularPolynomialJet (P j) t + circularUnweight (2 * (j : ℝ)) v t) :
    (∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (Y s).1.1) t‖ ≤ A * Real.exp (-2 * t)) ∧
    (∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (Y s).2.1) t‖ ≤ A * Real.exp (-2 * t)) := by
  have hs := homogeneousSpectral_solution_contDiffOn ν νp νm eta m q Y L hq hY
  have hg (i : Fin 6) (k : ℕ) : ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ t, T ≤ t → ‖iteratedDeriv k (fun s => homogeneousSpectralState q Y s i) t‖ ≤
        B * Real.exp (C * t) := by
    obtain ⟨C, B, T, hC, hB, _hT, hb⟩ :=
      homogeneousSpectral_derivatives_exponential_bound ν νp νm eta m q Y L U M
        hM hq hY hbq hbY i k
    exact ⟨C, B, T, hC, hB, hb⟩
  have hap : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ t, T ≤ t → ‖(Y t).1.1 - radialExteriorPolynomialFunction (P j).1 t‖ ≤
        A * Real.exp (-(2 * (j : ℝ)) * t) := by
    intro J
    obtain ⟨j, hj, v, hv⟩ := happrox J
    refine ⟨j, hj, ‖v‖, 0, norm_nonneg _, ?_⟩
    intro t ht
    have he : (Y t).1.1 - radialExteriorPolynomialFunction (P j).1 t =
        (circularUnweight (2 * (j : ℝ)) v t).1.1 := by
      rw [hv t ht]
      simp only [circularPolynomialJet, Prod.fst_add, add_sub_cancel_left]
    rw [he]
    exact (norm_fst_le _).trans ((norm_fst_le _).trans
      ((circularUnweight_norm (2 * (j : ℝ)) t v).trans_eq (mul_comm _ _)))
  have ham : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ t, T ≤ t → ‖(Y t).2.1 - radialExteriorPolynomialFunction (P j).2 t‖ ≤
        A * Real.exp (-(2 * (j : ℝ)) * t) := by
    intro J
    obtain ⟨j, hj, v, hv⟩ := happrox J
    refine ⟨j, hj, ‖v‖, 0, norm_nonneg _, ?_⟩
    intro t ht
    have he : (Y t).2.1 - radialExteriorPolynomialFunction (P j).2 t =
        (circularUnweight (2 * (j : ℝ)) v t).2.1 := by
      rw [hv t ht]
      simp only [circularPolynomialJet, Prod.snd_add, Prod.fst_add, add_sub_cancel_left]
    rw [he]
    exact (norm_fst_le _).trans ((norm_snd_le _).trans
      ((circularUnweight_norm (2 * (j : ℝ)) t v).trans_eq (mul_comm _ _)))
  constructor
  · intro k hk
    apply radial_arbitrary_approximation_positive_derivative_decay
      (fun s => (Y s).1.1) (fun j => (P j).1) L hs.fst.fst _ hap k hk
    intro j
    simpa only [homogeneousSpectralState_two] using hg 2 j
  · intro k hk
    apply radial_arbitrary_approximation_positive_derivative_decay
      (fun s => (Y s).2.1) (fun j => (P j).2) L hs.snd.fst _ ham k hk
    intro j
    simpa only [homogeneousSpectralState_four] using hg 4 j

theorem homogeneous_canonical_circular_positive_derivatives
    (ν νp νm eta b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (Y : ℝ → V₄) (c : ℂ × ℂ)
    (hY : ∀ t, 0 ≤ t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (radialExteriorCanonical ν m b L t).1 (Y t)) t)
    (hlim : Tendsto Y atTop (𝓝 ((c.1, 0), (c.2, 0))))
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Y t = circularPolynomialJet
        (spectralOutgoingPolynomial νp νm eta m (radialExteriorExpansion ν m b j) c j) t +
          circularUnweight (2 * (j : ℝ)) v t) :
    (∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (Y s).1.1) t‖ ≤ A * Real.exp (-2 * t)) ∧
    (∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (Y s).2.1) t‖ ≤ A * Real.exp (-2 * t)) := by
  let M := max (‖(b, (0 : ℂ))‖ + 1) (‖((c.1, (0 : ℂ)), (c.2, (0 : ℂ)))‖ + 1)
  obtain ⟨Uq, hUq⟩ := eventually_atTop.mp
    ((radialExteriorCanonical_spec hX).2.1.tendsto.norm.eventually
      (gt_mem_nhds (show ‖(b, (0 : ℂ))‖ < ‖(b, (0 : ℂ))‖ + 1 by linarith)))
  obtain ⟨UY, hUY⟩ := eventually_atTop.mp
    (hlim.norm.eventually (gt_mem_nhds
      (show ‖((c.1, (0 : ℂ)), (c.2, (0 : ℂ)))‖ <
        ‖((c.1, (0 : ℂ)), (c.2, (0 : ℂ)))‖ + 1 by linarith)))
  apply homogeneous_circular_positive_derivatives ν νp νm eta m
    (radialExteriorCanonical ν m b L) Y (max L 0) (max Uq UY) M
    (le_trans (by positivity : 0 ≤ ‖(b, (0 : ℂ))‖ + 1) (le_max_left _ _))
    _ _ _ _ _ happrox
  · intro t ht
    exact ((radialExteriorCanonical_spec hX).2.2 t
      ((le_max_left L 0).trans ht.le)).2
  · intro t ht
    exact hY t ((le_max_right L 0).trans ht.le)
  · intro t ht
    exact (hUq t ((le_max_left Uq UY).trans ht)).le.trans (le_max_left _ _)
  · intro t ht
    exact (hUY t ((le_max_right Uq UY).trans ht)).le.trans (le_max_right _ _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingLogJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Normalized falling-Euler derivatives of the outgoing columns

Factoring the exact physical exponential leaves only a finite recurrence
in the bounded normalized jets. This is the value-row estimate needed in
the transverse-defect argument.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem HasLogJetBound.of_tendsto_positive_decay
    (f : ℝ → ℂ) (L : ℝ) (c : ℂ) (hf : ContDiffOn ℝ ∞ f (Ioi L))
    (hlim : Tendsto f atTop (𝓝 c))
    (hb : ∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k f t‖ ≤ A * Real.exp (-2 * t)) : HasLogJetBound 0 f := by
  refine ⟨⟨L, hf⟩, ?_⟩
  intro k
  cases k with
  | zero =>
      refine ⟨‖c‖ + 1, by positivity, ?_⟩
      simpa only [iteratedDeriv_zero, zero_mul, Real.exp_zero, mul_one] using
        (hlim.norm.eventually (gt_mem_nhds (show ‖c‖ < ‖c‖ + 1 by linarith))).mono
          (fun _ h => h.le)
  | succ k =>
      obtain ⟨A, hA, hbound⟩ := hb (k + 1) (by omega)
      refine ⟨A, hA, ?_⟩
      filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t ht ht0
      simpa only [zero_mul, Real.exp_zero, mul_one] using ht.trans
        (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (by linarith)))

theorem homogeneous_canonical_circular_value_logJets
    (ν νp νm eta b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (Y : ℝ → V₄) (c : V)
    (hY : ∀ t, 0 ≤ t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (radialExteriorCanonical ν m b L t).1 (Y t)) t)
    (hlim : Tendsto Y atTop (𝓝 ((c.1, 0), (c.2, 0))))
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Y t = circularPolynomialJet
        (spectralOutgoingPolynomial νp νm eta m (radialExteriorExpansion ν m b j) c j) t +
          circularUnweight (2 * (j : ℝ)) v t) :
    HasLogJetBound 0 (fun t => (Y t).1.1) ∧
      HasLogJetBound 0 (fun t => (Y t).2.1) := by
  have hs := homogeneousSpectral_solution_contDiffOn ν νp νm eta m
    (radialExteriorCanonical ν m b L) Y (max L 0)
    (fun t ht => ((radialExteriorCanonical_spec hX).2.2 t
      ((le_max_left L 0).trans ht.le)).2)
    (fun t ht => hY t ((le_max_right L 0).trans ht.le))
  obtain ⟨hp, hm⟩ := homogeneous_canonical_circular_positive_derivatives
    ν νp νm eta b m L hX Y c hY hlim happrox
  exact ⟨HasLogJetBound.of_tendsto_positive_decay _ _ c.1 hs.fst.fst
      hlim.fst_nhds.fst_nhds hp,
    HasLogJetBound.of_tendsto_positive_decay _ _ c.2 hs.snd.fst
      hlim.snd_nhds.fst_nhds hm⟩

theorem homogeneousNormalizedEuler_smooth (ν : ℂ) (f : ℝ → ℂ) (L : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ioi L)) (n : ℕ) :
    ContDiffOn ℝ ∞ (homogeneousNormalizedEuler ν f n) (Ioi L) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      exact (ih.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).add (contDiffOn_const.mul ih)

theorem homogeneousNormalizedEuler_bound (ν : ℂ) (f : ℝ → ℂ)
    (hf : HasLogJetBound 0 f) (n : ℕ) :
    HasLogJetBound 0 (homogeneousNormalizedEuler ν f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.deriv.add (ih.const_mul _)

theorem homogeneousEulerDeriv_normalized (νp νm : ℂ) (f g : ℝ → ℂ) (L : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ioi L)) (hg : ContDiffOn ℝ ∞ g (Ioi L)) (n : ℕ) :
    ∀ t, L < t →
      homogeneousEulerDeriv
        (fun s => (Complex.exp (νp * (s : ℂ)) * f s,
          Complex.exp (νm * (s : ℂ)) * g s)) n t =
        (Complex.exp (νp * (t : ℂ)) * homogeneousNormalizedEuler νp f n t,
          Complex.exp (νm * (t : ℂ)) * homogeneousNormalizedEuler νm g n t) := by
  induction n with
  | zero => intro t ht; rfl
  | succ n ih =>
      intro t ht
      let fp := homogeneousNormalizedEuler νp f n
      let fm := homogeneousNormalizedEuler νm g n
      have hfp : HasDerivAt fp (deriv fp t) t :=
        (((homogeneousNormalizedEuler_smooth νp f L hf n) t ht).contDiffAt
          (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hfm : HasDerivAt fm (deriv fm t) t :=
        (((homogeneousNormalizedEuler_smooth νm g L hg n) t ht).contDiffAt
          (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hp := ((hasDerivAt_id t).ofReal_comp.const_mul νp).cexp
      have hm := ((hasDerivAt_id t).ofReal_comp.const_mul νm).cexp
      simp only [id_eq, Complex.ofReal_one, mul_one] at hp hm
      have hEq : homogeneousEulerDeriv
          (fun s => (Complex.exp (νp * (s : ℂ)) * f s,
            Complex.exp (νm * (s : ℂ)) * g s)) n =ᶠ[𝓝 t]
          (fun s => (Complex.exp (νp * (s : ℂ)) * fp s,
            Complex.exp (νm * (s : ℂ)) * fm s)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih s hs
      have hd := ((hp.mul hfp).prodMk (hm.mul hfm)).congr_of_eventuallyEq hEq
      change deriv (homogeneousEulerDeriv _ n) t - (n : ℝ) •
        homogeneousEulerDeriv _ n t = _
      rw [hd.deriv, ih t ht]
      apply Prod.ext
      all_goals
        simp only [homogeneousNormalizedEuler, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, Complex.real_smul, fp, fm]
        push_cast
        ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialRiccati
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Riccati identity of the actual outgoing columns

No inverse derivative formula is assumed. Differentiate `A Φ = Φ'`,
then use invertibility of the two value columns to obtain the Riccati
equation from their original second-order ODE.
-/

open Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousTwoColumns_hasDerivAt (u v : ℝ → V) (u' v' : V) (r : ℝ)
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r) :
    HasDerivAt (fun t => spectralTwoColumns (u t) (v t))
      (spectralTwoColumns u' v') r := by
  have hp := ((ContinuousLinearMap.smulRightL ℂ V V
    (ContinuousLinearMap.fst ℂ ℂ ℂ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hu
  have hm := ((ContinuousLinearMap.smulRightL ℂ V V
    (ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hv
  exact hp.add hm

theorem homogeneousValueInverse_differentiableAt (u v : ℝ → V) (u' v' : V) (r : ℝ)
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r)
    (hd : spectralValueDet (u r) (v r) ≠ 0) :
    DifferentiableAt ℝ (fun t => spectralValueInverse (u t) (v t)) r := by
  have hdet : HasDerivAt (fun t => spectralValueDet (u t) (v t))
      (u'.1 * (v r).2 + (u r).1 * v'.2 -
        (u'.2 * (v r).1 + (u r).2 * v'.1)) r := by
    exact ((homogeneousPair_fst_hasDerivAt hu).mul (homogeneousPair_snd_hasDerivAt hv)).sub
      ((homogeneousPair_snd_hasDerivAt hu).mul (homogeneousPair_fst_hasDerivAt hv))
  have hadj := homogeneousTwoColumns_hasDerivAt
    (fun t => ((v t).2, -(u t).2)) (fun t => (-(v t).1, (u t).1))
    (v'.2, -u'.2) (-v'.1, u'.1) r
    ((homogeneousPair_snd_hasDerivAt hv).prodMk (homogeneousPair_snd_hasDerivAt hu).neg)
    ((homogeneousPair_fst_hasDerivAt hv).neg.prodMk (homogeneousPair_fst_hasDerivAt hu))
  exact ((hdet.inv hd).smul hadj).differentiableAt

theorem homogeneousTwoColumns_surjective (u v : V)
    (hd : spectralValueDet u v ≠ 0) : Function.Surjective (spectralTwoColumns u v) := by
  apply LinearMap.surjective_of_injective (f := (spectralTwoColumns u v).toLinearMap)
  exact (show Function.LeftInverse (spectralValueInverse u v) (spectralTwoColumns u v) from
    fun z => spectralValueInverse_apply_columns u v z hd).injective

theorem homogeneousRadialRiccati_from_columns
    (B C : End) (u v du dv : ℝ → V) (r : ℝ)
    (hu : HasDerivAt u (du r) r) (hv : HasDerivAt v (dv r) r)
    (hdu : HasDerivAt du (-B (du r) - C (u r)) r)
    (hdv : HasDerivAt dv (-B (dv r) - C (v r)) r)
    (hd : spectralValueDet (u r) (v r) ≠ 0) :
    let A := fun t => spectralRobinOperator (u t) (v t) (du t) (dv t)
    HasDerivAt A (-B * A r - C - A r * A r) r := by
  intro A
  let F := fun t => spectralTwoColumns (u t) (v t)
  let D := fun t => spectralTwoColumns (du t) (dv t)
  have hF : HasDerivAt F (D r) r := homogeneousTwoColumns_hasDerivAt u v _ _ r hu hv
  have hD : HasDerivAt D (-B * D r - C * F r) r := by
    apply (homogeneousTwoColumns_hasDerivAt du dv _ _ r hdu hdv).congr_deriv
    apply ContinuousLinearMap.ext
    intro z
    simp only [D, F, spectralTwoColumns_apply, sub_apply, neg_apply, mul_apply_eq_comp,
      map_add, map_smul, smul_sub, smul_neg]
    abel
  have hA : DifferentiableAt ℝ A r := by
    have hi := homogeneousValueInverse_differentiableAt u v _ _ r hu hv hd
    change DifferentiableAt ℝ (fun t => D t * spectralValueInverse (u t) (v t)) r
    exact hD.differentiableAt.mul hi
  have hdetc : ContinuousAt (fun t => spectralValueDet (u t) (v t)) r :=
    (hu.continuousAt.fst.mul hv.continuousAt.snd).sub
      (hu.continuousAt.snd.mul hv.continuousAt.fst)
  have hAD : (fun t => A t * F t) =ᶠ[𝓝 r] D := by
    filter_upwards [hdetc.eventually (eventually_ne_nhds hd)] with t ht
    apply ContinuousLinearMap.ext
    intro z
    exact spectralRobinOperator_columns (u t) (v t) (du t) (dv t) z ht
  have hder : deriv A r * F r + A r * D r = -B * D r - C * F r :=
    (hA.hasDerivAt.mul hF).unique (hD.congr_of_eventuallyEq hAD)
  have hArF : A r * F r = D r := hAD.self_of_nhds
  have hR : deriv A r = -B * A r - C - A r * A r := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := homogeneousTwoColumns_surjective (u r) (v r) hd x
    have hz := congrArg (fun L : End => L z) hder
    have hzD := congrArg (fun L : End => L z) hArF
    simp only [mul_apply_eq_comp] at hzD
    change A r (F r z) = D r z at hzD
    simp only [add_apply, sub_apply, neg_apply, mul_apply_eq_comp] at hz ⊢
    change deriv A r (F r z) + A r (D r z) = -B (D r z) - C (F r z) at hz
    rw [← hzD] at hz
    exact (eq_sub_iff_add_eq).mpr hz
  exact hA.hasDerivAt.congr_deriv hR

theorem homogeneousRadialDefect_from_columns
    (B C : End) (u v du dv U V' : ℝ → V) (r : ℝ)
    (hu : HasDerivAt u (du r) r) (hv : HasDerivAt v (dv r) r)
    (hdu : HasDerivAt du (-B (du r) - C (u r)) r)
    (hdv : HasDerivAt dv (-B (dv r) - C (v r)) r)
    (hd : spectralValueDet (u r) (v r) ≠ 0)
    (hU : HasDerivAt U (V' r) r) (hV : HasDerivAt V' (-B (V' r) - C (U r)) r) :
    let A := fun t => spectralRobinOperator (u t) (v t) (du t) (dv t)
    HasDerivAt (homogeneousRadialDefect A U V')
      (-(B + A r) (homogeneousRadialDefect A U V' r)) r := by
  intro A
  exact homogeneousRadialDefect_hasDerivAt B C A U V' r hU hV
    (homogeneousRadialRiccati_from_columns B C u v du dv r hu hv hdu hdv hd)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical coordinate change preserves holomorphic dependence on the spectral parameter. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalPair_analyticAt (νp νm : ℂ → ℂ) (Y : ℂ → ℝ → E₄)
    (z : ℂ) (r : ℝ) (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z)
    (hY : AnalyticAt ℂ (fun lam => Y lam (Real.log r)) z) :
    AnalyticAt ℂ (fun lam => spectralPhysicalPair (νp lam) (νm lam) (Y lam) r) z := by
  have h1 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).1) z := by
    convert! ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)).analyticAt _).comp hY
  have h2 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).2) z := by
    convert! ((ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)).analyticAt _).comp hY
  have h11 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).1.1) z := by
    convert! ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h1
  have h12 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).1.2) z := by
    convert! ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h1
  have h21 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).2.1) z := by
    convert! ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h2
  have h22 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).2.2) z := by
    convert! ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h2
  have hAp : AnalyticAt ℂ (fun lam => Complex.exp (νp lam*(Real.log r : ℂ))) z :=
    (hp.mul analyticAt_const).cexp'
  have hAm : AnalyticAt ℂ (fun lam => Complex.exp (νm lam*(Real.log r : ℂ))) z :=
    (hm.mul analyticAt_const).cexp'
  exact ((hAp.mul h11).prod (hAp.div_const.mul ((hp.mul h11).add h12))).prod
    ((hAm.mul h21).prod (hAm.div_const.mul ((hm.mul h21).add h22)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity and holomorphy of the exact outgoing Robin matrix, on the
open set where the value columns are invertible. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralValueInverse_analyticAt (u v : ℂ → ℂ × ℂ) (z : ℂ)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z)
    (h : spectralValueDet (u z) (v z) ≠ 0) :
    AnalyticAt ℂ (fun w => spectralValueInverse (u w) (v w)) z := by
  have hu₁ : AnalyticAt ℂ (fun w => (u w).1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (u z)).comp hu
  have hu₂ : AnalyticAt ℂ (fun w => (u w).2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (u z)).comp hu
  have hv₁ : AnalyticAt ℂ (fun w => (v w).1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (v z)).comp hv
  have hv₂ : AnalyticAt ℂ (fun w => (v w).2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (v z)).comp hv
  have hd : AnalyticAt ℂ (fun w => spectralValueDet (u w) (v w)) z :=
    (hu₁.mul hv₂).sub (hu₂.mul hv₁)
  have hc := spectralTwoColumns_analyticAt
    (fun w => ((v w).2,-(u w).2)) (fun w => (-(v w).1,(u w).1)) z
    (hv₂.prod hu₂.neg) (hv₁.neg.prod hu₁)
  exact (hd.inv h).smul hc

theorem spectralRobinOperator_analyticAt (u v du dv : ℂ → ℂ × ℂ) (z : ℂ)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z)
    (hdu : AnalyticAt ℂ du z) (hdv : AnalyticAt ℂ dv z)
    (h : spectralValueDet (u z) (v z) ≠ 0) :
    AnalyticAt ℂ (fun w => spectralRobinOperator (u w) (v w) (du w) (dv w)) z := by
  have hc := spectralTwoColumns_analyticAt du dv z hdu hdv
  have hi := spectralValueInverse_analyticAt u v z hu hv h
  exact ((ContinuousLinearMap.compL ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).analyticAt_bilinear _).comp
    (hc.prod hi)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinPlane
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Robin condition is precisely the two-column outgoing plane whenever
the value columns are invertible. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralTwoColumns_apply_inverse (u v z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralTwoColumns u v (spectralValueInverse u v z)=z := by
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rcases z with ⟨x,y⟩
  change a*d-c*b ≠ 0 at h
  apply Prod.ext
  · change ((a*d-c*b)⁻¹*(x*d+y*(-b)))*a+((a*d-c*b)⁻¹*(x*(-c)+y*a))*b=x
    field_simp [h]
    ring
  · change ((a*d-c*b)⁻¹*(x*d+y*(-b)))*c+((a*d-c*b)⁻¹*(x*(-c)+y*a))*d=y
    field_simp [h]
    ring

theorem spectralJetRobin_plane (U V W : E₄)
    (h : spectralValueDet (spectralPhysicalValueMap U) (spectralPhysicalValueMap V) ≠ 0) :
    spectralPhysicalDerivativeMap W=spectralJetRobin U V (spectralPhysicalValueMap W) ↔
      ∃ c : ℂ × ℂ, W=c.1 • U+c.2 • V := by
  constructor
  · intro hW
    let c := spectralValueInverse (spectralPhysicalValueMap U) (spectralPhysicalValueMap V)
      (spectralPhysicalValueMap W)
    have hv : spectralPhysicalValueMap (c.1 • U+c.2 • V)=spectralPhysicalValueMap W := by
      rw [map_add,map_smul,map_smul]
      exact spectralTwoColumns_apply_inverse _ _ _ h
    have hd : spectralPhysicalDerivativeMap (c.1 • U+c.2 • V)=spectralPhysicalDerivativeMap W := by
      rw [map_add,map_smul,map_smul,hW]
      rfl
    change ((c.1 • U+c.2 • V).1.1,(c.1 • U+c.2 • V).2.1)=(W.1.1,W.2.1) at hv
    change ((c.1 • U+c.2 • V).1.2,(c.1 • U+c.2 • V).2.2)=(W.1.2,W.2.2) at hd
    have h11 := congrArg (fun x : ℂ × ℂ => x.1) hv.symm
    have h12 := congrArg (fun x : ℂ × ℂ => x.1) hd.symm
    have h21 := congrArg (fun x : ℂ × ℂ => x.2) hv.symm
    have h22 := congrArg (fun x : ℂ × ℂ => x.2) hd.symm
    exact ⟨c,Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)⟩
  · rintro ⟨c,rfl⟩
    change spectralPhysicalDerivativeMap (c.1 • U+c.2 • V)=
      spectralRobinOperator (spectralPhysicalValueMap U) (spectralPhysicalValueMap V)
        (spectralPhysicalDerivativeMap U) (spectralPhysicalDerivativeMap V)
        (spectralPhysicalValueMap (c.1 • U+c.2 • V))
    convert (spectralRobinOperator_columns (spectralPhysicalValueMap U)
      (spectralPhysicalValueMap V) (spectralPhysicalDerivativeMap U)
      (spectralPhysicalDerivativeMap V) c h).symm using 1 <;>
      simp only [spectralTwoColumns_apply,map_add,map_smul]

theorem spectralJetRobin_analyticAt (U V : ℂ → E₄) (z : ℂ)
    (hU : AnalyticAt ℂ U z) (hV : AnalyticAt ℂ V z)
    (h : spectralValueDet (spectralPhysicalValueMap (U z)) (spectralPhysicalValueMap (V z)) ≠ 0) :
    AnalyticAt ℂ (fun w => spectralJetRobin (U w) (V w)) z := by
  exact spectralRobinOperator_analyticAt _ _ _ _ z
    ((spectralPhysicalValueMap.analyticAt _).comp hU)
    ((spectralPhysicalValueMap.analyticAt _).comp hV)
    ((spectralPhysicalDerivativeMap.analyticAt _).comp hU)
    ((spectralPhysicalDerivativeMap.analyticAt _).comp hV) h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingMatrix
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded normalized inverse for the actual outgoing value matrix

The two physical channel factors have the same modulus. Consequently
conjugation by their diagonal does not enlarge an operator norm. No
derivative of the inverse matrix is used in the high-derivative estimate.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousTwoColumns_norm (u v : V) :
    ‖spectralTwoColumns u v‖ ≤ ‖u‖ + ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [spectralTwoColumns_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  calc
    _ ≤ ‖w‖ * ‖u‖ + ‖w‖ * ‖v‖ := add_le_add
      (mul_le_mul_of_nonneg_right (norm_fst_le w) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_snd_le w) (norm_nonneg _))
    _ = _ := by ring

theorem homogeneousDiagonal_apply (a b : ℂ) (w : V) :
    homogeneousDiagonal a b w = (a * w.1, b * w.2) := by
  apply Prod.ext <;>
    simp only [homogeneousDiagonal, spectralTwoColumns_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, zero_add, mul_comm]

theorem homogeneousDiagonal_norm (a b : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (w : V) :
    ‖homogeneousDiagonal a b w‖ = ρ * ‖w‖ := by
  rw [homogeneousDiagonal_apply]
  simp only [Prod.norm_def, norm_mul, ha, hb]
  exact (mul_max_of_nonneg _ _ hρ).symm

theorem homogeneousDiagonal_inv_apply (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (w : V) :
    homogeneousDiagonal a⁻¹ b⁻¹ (homogeneousDiagonal a b w) = w := by
  simp only [homogeneousDiagonal_apply, ← mul_assoc, inv_mul_cancel₀ ha,
    inv_mul_cancel₀ hb, one_mul, Prod.mk.eta]

theorem homogeneousDiagonal_columns (a b : ℂ) (u v : V) :
    spectralTwoColumns (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) =
      homogeneousDiagonal a b * spectralTwoColumns u v := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [spectralTwoColumns_apply, mul_apply_eq_comp, map_add, map_smul]

theorem homogeneousDiagonal_det (a b : ℂ) (u v : V) :
    spectralValueDet (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) =
      a * b * spectralValueDet u v := by
  simp only [homogeneousDiagonal_apply, spectralValueDet]
  ring

theorem homogeneousDiagonal_valueInverse (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (u v : V) (hd : spectralValueDet u v ≠ 0) :
    spectralValueInverse (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) =
      spectralValueInverse u v * homogeneousDiagonal a⁻¹ b⁻¹ := by
  have hdet : spectralValueDet (homogeneousDiagonal a b u)
      (homogeneousDiagonal a b v) ≠ 0 := by
    rw [homogeneousDiagonal_det]
    exact mul_ne_zero (mul_ne_zero ha hb) hd
  apply ContinuousLinearMap.ext
  intro w
  let z := spectralValueInverse (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) w
  have hz : homogeneousDiagonal a b (spectralTwoColumns u v z) = w := by
    rw [← mul_apply_eq_comp, ← homogeneousDiagonal_columns]
    exact spectralTwoColumns_apply_inverse _ _ w hdet
  have h := congrArg (homogeneousDiagonal a⁻¹ b⁻¹) hz
  rw [homogeneousDiagonal_inv_apply a b ha hb] at h
  change z = spectralValueInverse u v (homogeneousDiagonal a⁻¹ b⁻¹ w)
  rw [← h, spectralValueInverse_apply_columns u v z hd]

theorem homogeneousDiagonal_conjugate_norm (a b : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (M : End) :
    ‖homogeneousDiagonal a b * M * homogeneousDiagonal a⁻¹ b⁻¹‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro w
  have hia : ‖a⁻¹‖ = ρ⁻¹ := by rw [norm_inv, ha]
  have hib : ‖b⁻¹‖ = ρ⁻¹ := by rw [norm_inv, hb]
  simp only [mul_apply_eq_comp]
  rw [homogeneousDiagonal_norm a b ρ hρ.le ha hb]
  calc
    _ ≤ ρ * (‖M‖ * ‖homogeneousDiagonal a⁻¹ b⁻¹ w‖) :=
      mul_le_mul_of_nonneg_left (M.le_opNorm _) hρ.le
    _ = ‖M‖ * ‖w‖ := by
      rw [homogeneousDiagonal_norm a⁻¹ b⁻¹ ρ⁻¹ (inv_nonneg.mpr hρ.le) hia hib]
      field_simp

theorem homogeneousDiagonal_remainder_norm (a b : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (u v p q : V)
    (hd : spectralValueDet u v ≠ 0) :
    ‖spectralTwoColumns (homogeneousDiagonal a b p) (homogeneousDiagonal a b q) *
      spectralValueInverse (homogeneousDiagonal a b u) (homogeneousDiagonal a b v)‖ ≤
      ‖spectralTwoColumns p q‖ * ‖spectralValueInverse u v‖ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ hρ)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hb.symm ▸ hρ)
  rw [homogeneousDiagonal_columns,
    homogeneousDiagonal_valueInverse a b ha0 hb0 u v hd]
  calc
    _ = ‖homogeneousDiagonal a b *
        (spectralTwoColumns p q * spectralValueInverse u v) *
          homogeneousDiagonal a⁻¹ b⁻¹‖ := by simp only [mul_assoc]
    _ ≤ ‖spectralTwoColumns p q * spectralValueInverse u v‖ :=
      homogeneousDiagonal_conjugate_norm a b ρ hρ ha hb _
    _ ≤ _ := norm_mul_le _ _

theorem homogeneousDiagonal_commute (a b c d : ℂ) :
    Commute (homogeneousDiagonal a b) (homogeneousDiagonal c d) := by
  change homogeneousDiagonal a b * homogeneousDiagonal c d =
    homogeneousDiagonal c d * homogeneousDiagonal a b
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp only [mul_apply_eq_comp, homogeneousDiagonal_apply]
  all_goals ring

theorem homogeneousDiagonal_robin_difference (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (u v du dv : V) (hd : spectralValueDet u v ≠ 0) (K : End)
    (hK : Commute K (homogeneousDiagonal a b)) :
    spectralRobinOperator (homogeneousDiagonal a b u) (homogeneousDiagonal a b v)
        (homogeneousDiagonal a b (K u + du)) (homogeneousDiagonal a b (K v + dv)) - K =
      homogeneousDiagonal a b * (spectralTwoColumns du dv * spectralValueInverse u v) *
        homogeneousDiagonal a⁻¹ b⁻¹ := by
  have hdet : spectralValueDet (homogeneousDiagonal a b u)
      (homogeneousDiagonal a b v) ≠ 0 := by
    rw [homogeneousDiagonal_det]
    exact mul_ne_zero (mul_ne_zero ha hb) hd
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := homogeneousTwoColumns_surjective
    (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) hdet x
  have hz : spectralTwoColumns (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) z =
      homogeneousDiagonal a b (spectralTwoColumns u v z) := by
    rw [homogeneousDiagonal_columns, mul_apply_eq_comp]
  rw [sub_apply, spectralRobinOperator_columns _ _ _ _ z hdet, hz]
  change spectralTwoColumns (homogeneousDiagonal a b (K u + du))
      (homogeneousDiagonal a b (K v + dv)) z - K (homogeneousDiagonal a b (spectralTwoColumns u v z)) =
    homogeneousDiagonal a b (spectralTwoColumns du dv (spectralValueInverse u v
      (homogeneousDiagonal a⁻¹ b⁻¹ (homogeneousDiagonal a b (spectralTwoColumns u v z)))))
  rw [homogeneousDiagonal_inv_apply a b ha hb, spectralValueInverse_apply_columns u v z hd]
  have hcomm := congrArg (fun M : End => M (spectralTwoColumns u v z)) hK.eq
  simp only [mul_apply_eq_comp] at hcomm
  rw [hcomm]
  simp only [spectralTwoColumns_apply, map_add, map_smul, smul_add]
  abel

theorem homogeneousDiagonal_robin_bound (a b : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (u v du dv : V)
    (hd : spectralValueDet u v ≠ 0) (K : End)
    (hK : Commute K (homogeneousDiagonal a b)) :
    ‖spectralRobinOperator (homogeneousDiagonal a b u) (homogeneousDiagonal a b v)
        (homogeneousDiagonal a b (K u + du)) (homogeneousDiagonal a b (K v + dv)) - K‖ ≤
      (‖du‖ + ‖dv‖) * ‖spectralValueInverse u v‖ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ hρ)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hb.symm ▸ hρ)
  rw [homogeneousDiagonal_robin_difference a b ha0 hb0 u v du dv hd K hK]
  exact (homogeneousDiagonal_conjugate_norm a b ρ hρ ha hb _).trans
    ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (homogeneousTwoColumns_norm du dv) (norm_nonneg _)))

theorem homogeneousValueInverse_tendsto {α : Type*} {l : Filter α}
    (u v : α → V) (u₀ v₀ : V)
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
    (hd : spectralValueDet u₀ v₀ ≠ 0) :
    Tendsto (fun t => spectralValueInverse (u t) (v t)) l
      (𝓝 (spectralValueInverse u₀ v₀)) := by
  have hcol :=
    (((ContinuousLinearMap.smulRightL ℂ V V (ContinuousLinearMap.fst ℂ ℂ ℂ)).continuous.continuousAt.tendsto).comp
      (hv.snd_nhds.prodMk_nhds hu.snd_nhds.neg)).add
    (((ContinuousLinearMap.smulRightL ℂ V V (ContinuousLinearMap.snd ℂ ℂ ℂ)).continuous.continuousAt.tendsto).comp
      (hv.fst_nhds.neg.prodMk_nhds hu.fst_nhds))
  have hdet := (hu.fst_nhds.mul hv.snd_nhds).sub (hu.snd_nhds.mul hv.fst_nhds)
  exact (hdet.inv₀ hd).smul hcol

theorem homogeneousNormalizedInverse_bound (u v : ℝ → V)
    (hu : Tendsto u atTop (𝓝 (1, 0))) (hv : Tendsto v atTop (𝓝 (0, 1))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (u t) (v t) ≠ 0 ∧ ‖spectralValueInverse (u t) (v t)‖ ≤ K := by
  have hd : spectralValueDet (1, 0) (0, 1) ≠ 0 := by norm_num [spectralValueDet]
  have hinv := homogeneousValueInverse_tendsto u v (1, 0) (0, 1) hu hv hd
  have hdet : Tendsto (fun t => spectralValueDet (u t) (v t)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [spectralValueDet, one_mul, zero_mul, sub_zero] using
      (hu.fst_nhds.mul hv.snd_nhds).sub (hu.snd_nhds.mul hv.fst_nhds)
  refine ⟨‖spectralValueInverse (1, 0) (0, 1)‖ + 1, by positivity, ?_⟩
  filter_upwards [hdet.eventually (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)),
    hinv.norm.eventually (gt_mem_nhds (show ‖spectralValueInverse (1, 0) (0, 1)‖ <
      ‖spectralValueInverse (1, 0) (0, 1)‖ + 1 by linarith))] with t ht hb
  exact ⟨ht, hb.le⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingEstimates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded physical derivative rows from the normalized outgoing columns

The radial powers in the value matrix and its inverse cancel. The
remaining bound depends only on the bounded normalized jets and inverse.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

theorem homogeneousNormalizedEulerColumn_bound (νp νm : ℂ)
    (f g : ℝ → ℂ) (hf : HasLogJetBound 0 f) (hg : HasLogJetBound 0 g) (n : ℕ) :
    HasLogJetBound 0 (homogeneousNormalizedEulerColumn νp νm f g n) :=
  (homogeneousNormalizedEuler_bound νp f hf n).pair
    (homogeneousNormalizedEuler_bound νm g hg n)

theorem homogeneousPhysicalLogColumn_diagonal (νp νm : ℂ)
    (f g : ℝ → ℂ) (t : ℝ) :
    homogeneousPhysicalLogColumn νp νm f g t =
      homogeneousDiagonal (Complex.exp (νp * (t : ℂ))) (Complex.exp (νm * (t : ℂ)))
        (f t, g t) := by
  rw [homogeneousDiagonal_apply]
  rfl

theorem homogeneousPhysicalLogColumn_euler (νp νm : ℂ)
    (f g : ℝ → ℂ) (L : ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi L))
    (hg : ContDiffOn ℝ ∞ g (Ioi L)) (n : ℕ) (t : ℝ) (ht : L < t) :
    homogeneousEulerDeriv (homogeneousPhysicalLogColumn νp νm f g) n t =
      homogeneousDiagonal (Complex.exp (νp * (t : ℂ))) (Complex.exp (νm * (t : ℂ)))
        (homogeneousNormalizedEulerColumn νp νm f g n t) := by
  rw [homogeneousDiagonal_apply]
  exact homogeneousEulerDeriv_normalized νp νm f g L hf hg n t ht

theorem homogeneousOutgoingDerivativeRows_bound (νp νm : ℂ) (hν : νp.re = νm.re)
    (fp gp fm gm : ℝ → ℂ)
    (hfp : HasLogJetBound 0 fp) (hgp : HasLogJetBound 0 gp)
    (hfm : HasLogJetBound 0 fm) (hgm : HasLogJetBound 0 gm)
    (hp : Tendsto (fun t => (fp t, gp t)) atTop (𝓝 (1, 0)))
    (hm : Tendsto (fun t => (fm t, gm t)) atTop (𝓝 (0, 1))) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (homogeneousPhysicalLogColumn νp νm fp gp t)
        (homogeneousPhysicalLogColumn νp νm fm gm t) ≠ 0 ∧
      ‖spectralTwoColumns
          (homogeneousEulerDeriv (homogeneousPhysicalLogColumn νp νm fp gp) n t)
          (homogeneousEulerDeriv (homogeneousPhysicalLogColumn νp νm fm gm) n t) *
        spectralValueInverse (homogeneousPhysicalLogColumn νp νm fp gp t)
          (homogeneousPhysicalLogColumn νp νm fm gm t)‖ ≤ K := by
  obtain ⟨Lf, hLf⟩ := hfp.smooth
  obtain ⟨Lg, hLg⟩ := hgp.smooth
  obtain ⟨Lh, hLh⟩ := hfm.smooth
  obtain ⟨Li, hLi⟩ := hgm.smooth
  let L := max (max Lf Lg) (max Lh Li)
  have hLf' : ContDiffOn ℝ ∞ fp (Ioi L) :=
    hLf.mono (Ioi_subset_Ioi ((le_max_left Lf Lg).trans (le_max_left _ _)))
  have hLg' : ContDiffOn ℝ ∞ gp (Ioi L) :=
    hLg.mono (Ioi_subset_Ioi ((le_max_right Lf Lg).trans (le_max_left _ _)))
  have hLh' : ContDiffOn ℝ ∞ fm (Ioi L) :=
    hLh.mono (Ioi_subset_Ioi ((le_max_left Lh Li).trans (le_max_right _ _)))
  have hLi' : ContDiffOn ℝ ∞ gm (Ioi L) :=
    hLi.mono (Ioi_subset_Ioi ((le_max_right Lh Li).trans (le_max_right _ _)))
  obtain ⟨J, hJ, hInv⟩ := homogeneousNormalizedInverse_bound _ _ hp hm
  obtain ⟨A, hA, ha⟩ := (homogeneousNormalizedEulerColumn_bound νp νm fp gp hfp hgp n).bound 0
  obtain ⟨B, hB, hb⟩ := (homogeneousNormalizedEulerColumn_bound νp νm fm gm hfm hgm n).bound 0
  refine ⟨(A + B) * J, mul_nonneg (add_nonneg hA hB) hJ, ?_⟩
  filter_upwards [hInv, ha, hb, eventually_gt_atTop L] with t hi htA htB htL
  simp only [iteratedDeriv_zero, zero_mul, Real.exp_zero, mul_one] at htA htB
  have hnormp : ‖Complex.exp (νp * (t : ℂ))‖ = Real.exp (νp.re * t) := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hnormm : ‖Complex.exp (νm * (t : ℂ))‖ = Real.exp (νp.re * t) := by
    simpa only [hν] using (show ‖Complex.exp (νm * (t : ℂ))‖ = Real.exp (νm.re * t) by
      simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero])
  refine ⟨?_, ?_⟩
  · simp only [homogeneousPhysicalLogColumn_diagonal, homogeneousDiagonal_det]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hi.1
  · rw [homogeneousPhysicalLogColumn_euler νp νm fp gp L hLf' hLg' n t htL,
      homogeneousPhysicalLogColumn_euler νp νm fm gm L hLh' hLi' n t htL]
    simp only [homogeneousPhysicalLogColumn_diagonal]
    apply (homogeneousDiagonal_remainder_norm _ _ (Real.exp (νp.re * t))
      (Real.exp_pos _) hnormp hnormm (fp t, gp t) (fm t, gm t) _ _ hi.1).trans
    apply (mul_le_mul_of_nonneg_right (homogeneousTwoColumns_norm _ _) (norm_nonneg _)).trans
    exact mul_le_mul (add_le_add htA htB) hi.2 (norm_nonneg _)
      (add_nonneg hA hB)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingRobin
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing Robin error in logarithmic radius

The normalized first derivatives decay like `exp (-2t)`. The equal-modulus
physical diagonal transfers that decay to the full two-channel Robin map.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

private theorem norm_pair_le_sum (u v : ℂ) : ‖(u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  rw [Prod.norm_def]
  exact max_le (by linarith [norm_nonneg v]) (by linarith [norm_nonneg u])

theorem homogeneousOutgoingRobin_error (νp νm : ℂ) (hν : νp.re = νm.re)
    (fp gp fm gm : ℝ → ℂ)
    (hp : Tendsto (fun t => (fp t, gp t)) atTop (𝓝 (1, 0)))
    (hm : Tendsto (fun t => (fm t, gm t)) atTop (𝓝 (0, 1)))
    (hfp : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, ‖deriv fp t‖ ≤ A * Real.exp (-2 * t))
    (hgp : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, ‖deriv gp t‖ ≤ A * Real.exp (-2 * t))
    (hfm : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, ‖deriv fm t‖ ≤ A * Real.exp (-2 * t))
    (hgm : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, ‖deriv gm t‖ ≤ A * Real.exp (-2 * t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in atTop,
      ‖spectralRobinOperator (homogeneousPhysicalLogColumn νp νm fp gp t)
          (homogeneousPhysicalLogColumn νp νm fm gm t)
          (homogeneousPhysicalLogDerivativeColumn νp νm fp gp t)
          (homogeneousPhysicalLogDerivativeColumn νp νm fm gm t) -
        homogeneousDiagonal νp νm‖ ≤ M * Real.exp (-2 * t) := by
  obtain ⟨J, hJ, hInv⟩ := homogeneousNormalizedInverse_bound _ _ hp hm
  obtain ⟨A, hA, ha⟩ := hfp
  obtain ⟨B, hB, hb⟩ := hgp
  obtain ⟨C, hC, hc⟩ := hfm
  obtain ⟨D, hD, hd⟩ := hgm
  refine ⟨(A + B + C + D) * J, by positivity, ?_⟩
  filter_upwards [hInv, ha, hb, hc, hd] with t hi htA htB htC htD
  have hnormp : ‖Complex.exp (νp * (t : ℂ))‖ = Real.exp (νp.re * t) := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hnormm : ‖Complex.exp (νm * (t : ℂ))‖ = Real.exp (νp.re * t) := by
    simpa only [hν] using (show ‖Complex.exp (νm * (t : ℂ))‖ = Real.exp (νm.re * t) by
      simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero])
  have hpair : ‖(deriv fp t, deriv gp t)‖ + ‖(deriv fm t, deriv gm t)‖ ≤
      (A + B + C + D) * Real.exp (-2 * t) := by
    calc
      _ ≤ (‖deriv fp t‖ + ‖deriv gp t‖) + (‖deriv fm t‖ + ‖deriv gm t‖) :=
        add_le_add (norm_pair_le_sum _ _) (norm_pair_le_sum _ _)
      _ ≤ (A * Real.exp (-2 * t) + B * Real.exp (-2 * t)) +
          (C * Real.exp (-2 * t) + D * Real.exp (-2 * t)) :=
        add_le_add (add_le_add htA htB) (add_le_add htC htD)
      _ = _ := by ring
  have hh := homogeneousDiagonal_robin_bound _ _ (Real.exp (νp.re * t)) (Real.exp_pos _)
    hnormp hnormm (fp t, gp t) (fm t, gm t) (deriv fp t, deriv gp t) (deriv fm t, deriv gm t)
    hi.1 (homogeneousDiagonal νp νm) (homogeneousDiagonal_commute _ _ _ _)
  simp only [homogeneousPhysicalLogColumn_diagonal, homogeneousPhysicalLogDerivativeColumn]
  apply hh.trans
  have h := mul_le_mul hpair hi.2 (norm_nonneg _)
    (show 0 ≤ (A + B + C + D) * Real.exp (-2 * t) by positivity)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem homogeneousLogRobin_error_to_radial
    (A : ℝ → V →L[ℂ] V) (K : V →L[ℂ] V) (M : ℝ)
    (hA : ∀ᶠ t in atTop, ‖A t - K‖ ≤ M * Real.exp (-2 * t)) :
    ∀ᶠ r : ℝ in atTop,
      ‖r⁻¹ • A (Real.log r) - r⁻¹ • K‖ ≤ M / r ^ (3 : ℕ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually hA,
    eventually_gt_atTop (0 : ℝ)] with r hAr hr
  rw [← smul_sub (r⁻¹ : ℝ) (A (Real.log r)) K,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  apply (mul_le_mul_of_nonneg_left hAr (inv_nonneg.mpr hr.le)).trans_eq
  have he : Real.exp (-2 * Real.log r) = (r * r)⁻¹ := by
    rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hr]
  rw [he]
  field_simp [hr.ne']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCanonicalLogEstimates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Robin and derivative-row estimates for the canonical outgoing columns

Both estimates follow from the already constructed all-order expansions.
The physical powers cancel between the value matrix and its inverse.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneous_canonical_outgoing_log_estimates
    (ν νp νm eta b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (hν : νp.re = νm.re)
    (Yp Ym : ℝ → V₄)
    (hYp : ∀ t, 0 ≤ t → HasDerivAt Yp (circularLeadingField t (Yp t) +
      circularBoundedField νp νm eta m (radialExteriorCanonical ν m b L t).1 (Yp t)) t)
    (hYm : ∀ t, 0 ≤ t → HasDerivAt Ym (circularLeadingField t (Ym t) +
      circularBoundedField νp νm eta m (radialExteriorCanonical ν m b L t).1 (Ym t)) t)
    (hplim : Tendsto Yp atTop (𝓝 (((1 : ℂ), 0), (0, 0))))
    (hmlim : Tendsto Ym atTop (𝓝 (((0 : ℂ), 0), (1, 0))))
    (hpall : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Yp t = circularPolynomialJet
        (spectralOutgoingPolynomial νp νm eta m (radialExteriorExpansion ν m b j) (1, 0) j) t +
          circularUnweight (2 * (j : ℝ)) v t)
    (hmall : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Ym t = circularPolynomialJet
        (spectralOutgoingPolynomial νp νm eta m (radialExteriorExpansion ν m b j) (0, 1) j) t +
          circularUnweight (2 * (j : ℝ)) v t) :
    let Fp := homogeneousPhysicalLogColumn νp νm (fun t => (Yp t).1.1) (fun t => (Yp t).2.1)
    let Fm := homogeneousPhysicalLogColumn νp νm (fun t => (Ym t).1.1) (fun t => (Ym t).2.1)
    let Dp := homogeneousPhysicalLogDerivativeColumn νp νm
      (fun t => (Yp t).1.1) (fun t => (Yp t).2.1)
    let Dm := homogeneousPhysicalLogDerivativeColumn νp νm
      (fun t => (Ym t).1.1) (fun t => (Ym t).2.1)
    (∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (Fp t) (Fm t) ≠ 0 ∧
      ‖spectralTwoColumns (homogeneousEulerDeriv Fp N t) (homogeneousEulerDeriv Fm N t) *
        spectralValueInverse (Fp t) (Fm t)‖ ≤ K) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in atTop,
      ‖spectralRobinOperator (Fp t) (Fm t) (Dp t) (Dm t) -
        homogeneousDiagonal νp νm‖ ≤ M * Real.exp (-2 * t)) := by
  intro Fp Fm Dp Dm
  obtain ⟨hfp, hgp⟩ := homogeneous_canonical_circular_value_logJets
    ν νp νm eta b m L hX Yp (1, 0) hYp hplim hpall
  obtain ⟨hfm, hgm⟩ := homogeneous_canonical_circular_value_logJets
    ν νp νm eta b m L hX Ym (0, 1) hYm hmlim hmall
  have hp : Tendsto (fun t => ((Yp t).1.1, (Yp t).2.1)) atTop (𝓝 (1, 0)) :=
    hplim.fst_nhds.fst_nhds.prodMk_nhds hplim.snd_nhds.fst_nhds
  have hm : Tendsto (fun t => ((Ym t).1.1, (Ym t).2.1)) atTop (𝓝 (0, 1)) :=
    hmlim.fst_nhds.fst_nhds.prodMk_nhds hmlim.snd_nhds.fst_nhds
  constructor
  · intro N
    exact homogeneousOutgoingDerivativeRows_bound νp νm hν
      _ _ _ _ hfp hgp hfm hgm hp hm N
  · obtain ⟨hdp, hdp'⟩ := homogeneous_canonical_circular_positive_derivatives
      ν νp νm eta b m L hX Yp (1, 0) hYp hplim hpall
    obtain ⟨hdm, hdm'⟩ := homogeneous_canonical_circular_positive_derivatives
      ν νp νm eta b m L hX Ym (0, 1) hYm hmlim hmall
    apply homogeneousOutgoingRobin_error νp νm hν _ _ _ _ hp hm
    · simpa only [iteratedDeriv_one] using hdp 1 zero_lt_one
    · simpa only [iteratedDeriv_one] using hdp' 1 zero_lt_one
    · simpa only [iteratedDeriv_one] using hdm 1 zero_lt_one
    · simpa only [iteratedDeriv_one] using hdm' 1 zero_lt_one

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDefectEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A power lower bound for a nonzero transverse radial defect

The large imaginary diagonal in the radial equation does not enter this
energy estimate. An integrable `O(r⁻³)` perturbation only changes the
positive lower-bound constant, not the radial power.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousPairEnergy_nonneg (w : V) : 0 ≤ homogeneousPairEnergy w := by
  unfold homogeneousPairEnergy
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem homogeneousPairEnergy_eq_norms (w : V) :
    homogeneousPairEnergy w = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
  simp only [homogeneousPairEnergy, Complex.normSq_eq_norm_sq]

theorem homogeneousPairEnergy_lower (w : V) : ‖w‖ ^ 2 ≤ homogeneousPairEnergy w := by
  rw [Prod.norm_def, homogeneousPairEnergy_eq_norms]
  rcases le_total ‖w.1‖ ‖w.2‖ with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ‖w.1‖]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ‖w.2‖]

theorem homogeneousPairEnergy_upper (w : V) : homogeneousPairEnergy w ≤ 2 * ‖w‖ ^ 2 := by
  rw [homogeneousPairEnergy_eq_norms]
  have h₁ := (sq_le_sq₀ (norm_nonneg w.1) (norm_nonneg w)).2 (norm_fst_le w)
  have h₂ := (sq_le_sq₀ (norm_nonneg w.2) (norm_nonneg w)).2 (norm_snd_le w)
  linarith

theorem homogeneousPairEnergy_pos {w : V} (hw : w ≠ 0) :
    0 < homogeneousPairEnergy w :=
  lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hw)) (homogeneousPairEnergy_lower w)

theorem homogeneousPairReal_bound (u v : V) :
    |homogeneousPairReal u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  calc
    |homogeneousPairReal u v| ≤ ‖star u.1 * v.1 + star u.2 * v.2‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖star u.1 * v.1‖ + ‖star u.2 * v.2‖ := norm_add_le _ _
    _ = ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ := by simp only [norm_mul, norm_star]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add
      (mul_le_mul (norm_fst_le u) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖u‖ * ‖v‖ := by ring

theorem homogeneousComplexNormSq_hasDerivAt {u : ℝ → ℂ} {v : ℂ} {r : ℝ}
    (hu : HasDerivAt u v r) :
    HasDerivAt (fun t => Complex.normSq (u t)) (2 * (star (u r) * v).re) r := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hu.star.mul hu)
  convert! h using 1
  · ext t
    simp [Complex.normSq_apply, Complex.mul_re]
  · simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

theorem homogeneousPairEnergy_hasDerivAt {w : ℝ → V} {v : V} {r : ℝ}
    (hw : HasDerivAt w v r) :
    HasDerivAt (fun t => homogeneousPairEnergy (w t))
      (2 * homogeneousPairReal (w r) v) r := by
  convert! (homogeneousComplexNormSq_hasDerivAt (homogeneousPair_fst_hasDerivAt hw)).add
    (homogeneousComplexNormSq_hasDerivAt (homogeneousPair_snd_hasDerivAt hw)) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [homogeneousPairReal, Complex.add_re]
  ring

theorem homogeneousPairReal_damping (w e : V) (d omega₁ omega₂ : ℝ) :
    homogeneousPairReal w
      (-((d : ℂ) + Complex.I * omega₁) * w.1 - e.1,
        -((d : ℂ) + Complex.I * omega₂) * w.2 - e.2) =
      -d * homogeneousPairEnergy w - homogeneousPairReal w e := by
  simp only [homogeneousPairReal, homogeneousPairEnergy, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem homogeneousPairEnergy_damping_lower (w e : V) (d omega₁ omega₂ M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 < r) (he : ‖e‖ ≤ M / r ^ 3 * ‖w‖) :
    -(2 * d / r + 4 * M / r ^ 3) * homogeneousPairEnergy w ≤
      2 * homogeneousPairReal w
        (-(((d / r : ℝ) : ℂ) + Complex.I * omega₁) * w.1 - e.1,
          -(((d / r : ℝ) : ℂ) + Complex.I * omega₂) * w.2 - e.2) := by
  rw [homogeneousPairReal_damping]
  have hR : homogeneousPairReal w e ≤ 2 * (M / r ^ 3) * homogeneousPairEnergy w := by
    calc
      homogeneousPairReal w e ≤ |homogeneousPairReal w e| := le_abs_self _
      _ ≤ 2 * ‖w‖ * ‖e‖ := homogeneousPairReal_bound w e
      _ ≤ 2 * ‖w‖ * (M / r ^ 3 * ‖w‖) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = 2 * (M / r ^ 3) * ‖w‖ ^ 2 := by ring
      _ ≤ 2 * (M / r ^ 3) * homogeneousPairEnergy w :=
        mul_le_mul_of_nonneg_left (homogeneousPairEnergy_lower w) (by positivity)
  have heq : -(2 * d / r + 4 * M / r ^ 3) * homogeneousPairEnergy w =
      2 * (-(d / r) * homogeneousPairEnergy w -
        2 * (M / r ^ 3) * homogeneousPairEnergy w) := by ring
  rw [heq]
  linarith

theorem homogeneousDefectWeight_hasDerivAt (d M r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousDefectWeight d M)
      ((2 * d / r + 4 * M / r ^ 3) * homogeneousDefectWeight d M r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_mul (2 * d)
  have hinv := ((hasDerivAt_id r).pow 2).inv (pow_ne_zero 2 hr.ne')
  have h := (hlog.sub (hinv.const_mul (2 * M))).exp
  apply h.congr_deriv
  change homogeneousDefectWeight d M r *
      (2 * d * r⁻¹ - 2 * M * (-(2 * r ^ (2 - 1) * 1) / (r ^ 2) ^ 2)) =
    (2 * d / r + 4 * M / r ^ 3) * homogeneousDefectWeight d M r
  rw [mul_comm (homogeneousDefectWeight d M r)]
  congr 1
  norm_num
  field_simp [hr.ne']
  ring

theorem homogeneousDefectWeight_pos (d M r : ℝ) : 0 < homogeneousDefectWeight d M r :=
  Real.exp_pos _

theorem homogeneousDefectWeight_le (d M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r) :
    homogeneousDefectWeight d M r ≤ r ^ (2 * d) := by
  rw [Real.rpow_def_of_pos hr]
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ 2 * M / r ^ 2 := by positivity
  nlinarith

/-- The normalized squared defect is monotone on every positive tail. -/
theorem homogeneousDefectEnergy_monotone (E E' : ℝ → ℝ) (d M R : ℝ)
    (hR : 0 < R) (hE : ∀ r, R ≤ r → HasDerivAt E (E' r) r)
    (hlower : ∀ r, R ≤ r → -(2 * d / r + 4 * M / r ^ 3) * E r ≤ E' r) :
    MonotoneOn (fun r => homogeneousDefectWeight d M r * E r) (Ici R) := by
  have hd : ∀ r, R ≤ r → HasDerivAt
      (fun t => homogeneousDefectWeight d M t * E t)
      (homogeneousDefectWeight d M r *
        ((2 * d / r + 4 * M / r ^ 3) * E r + E' r)) r := by
    intro r hr
    convert! (homogeneousDefectWeight_hasDerivAt d M r (hR.trans_le hr)).mul (hE r hr) using 1
    all_goals try with_reducible_and_instances rfl
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici R)
  · intro r hr
    exact (hd r hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [(hd r (interior_subset hr)).deriv]
    apply mul_nonneg (homogeneousDefectWeight_pos d M r).le
    linarith [hlower r (interior_subset hr)]

/-- A positive squared defect stays above a positive multiple of its radial power. -/
theorem homogeneousDefectEnergy_power_lower (E E' : ℝ → ℝ) (d M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R) (hE0 : 0 < E R)
    (hEn : ∀ r, R ≤ r → 0 ≤ E r)
    (hE : ∀ r, R ≤ r → HasDerivAt E (E' r) r)
    (hlower : ∀ r, R ≤ r → -(2 * d / r + 4 * M / r ^ 3) * E r ≤ E' r) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, R ≤ r → c ≤ r ^ (2 * d) * E r := by
  refine ⟨homogeneousDefectWeight d M R * E R,
    mul_pos (homogeneousDefectWeight_pos d M R) hE0, ?_⟩
  intro r hr
  exact ((homogeneousDefectEnergy_monotone E E' d M R hR hE hlower)
    (show R ∈ Ici R by simp only [mem_Ici, le_refl]) hr hr).trans
      (mul_le_mul_of_nonneg_right
        (homogeneousDefectWeight_le d M r hM (hR.trans_le hr)) (hEn r hr))

theorem homogeneousDefect_nonzero_power_bound
    (W e : ℝ → V) (omega₁ omega₂ : ℝ → ℝ) (d M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R) (hW0 : W R ≠ 0)
    (hW : ∀ r, R ≤ r → HasDerivAt W
      (-(((d / r : ℝ) : ℂ) + Complex.I * omega₁ r) * (W r).1 - (e r).1,
        -(((d / r : ℝ) : ℂ) + Complex.I * omega₂ r) * (W r).2 - (e r).2) r)
    (he : ∀ r, R ≤ r → ‖e r‖ ≤ M / r ^ 3 * ‖W r‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, R ≤ r →
      c ≤ r ^ (2 * d) * homogeneousPairEnergy (W r) := by
  apply homogeneousDefectEnergy_power_lower
    (fun r => homogeneousPairEnergy (W r))
    (fun r => 2 * homogeneousPairReal (W r)
      (-(((d / r : ℝ) : ℂ) + Complex.I * omega₁ r) * (W r).1 - (e r).1,
        -(((d / r : ℝ) : ℂ) + Complex.I * omega₂ r) * (W r).2 - (e r).2))
    d M R hM hR (homogeneousPairEnergy_pos hW0)
    (fun r _ => homogeneousPairEnergy_nonneg (W r))
  · intro r hr
    exact homogeneousPairEnergy_hasDerivAt (hW r hr)
  · intro r hr
    exact homogeneousPairEnergy_damping_lower (W r) (e r) d (omega₁ r) (omega₂ r)
      M r hM (hR.trans_le hr) (he r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFastTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The fast radial exponent cannot satisfy the top-derivative condition

Only the elementary power comparison is used here.  Applying it to an
actual slow/fast decomposition still requires the normalized asymptotic
formula for that solution; no decomposition is postulated as an input.
-/

open MeasureTheory Set Filter Topology

namespace DefocusingNLS

/-- The exponent in the manuscript's fast kth derivative is above the
radial L² threshold throughout the counting half-plane. -/
theorem fast_derivative_exponent (a reLam : ℝ) (k : ℕ)
    (ha : 0 ≤ a) (hLam : -(1 / 32 : ℝ) ≤ reLam) (hk : 7 ≤ k) :
    -6 < (k : ℝ) - 12 + 2 * (a + reLam) := by
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialPairL2
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two-channel radial L² obstruction

A lower bound for the sum of the two squared amplitudes already excludes
joint square integrability. No fixed choice of a dominant channel is needed.
-/

open Set MeasureTheory Filter Topology

namespace DefocusingNLS

theorem radial_pair_energy_integrable (f g : ℝ → ℂ) (R : ℝ)
    (hf : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R))
    (hg : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) :
    IntegrableOn (fun r => r ^ (11 : ℕ) * homogeneousPairEnergy (f r, g r)) (Ioi R) := by
  convert! hf.add hg using 1
  all_goals try with_reducible_and_instances rfl
  ext r
  simp only [homogeneousPairEnergy_eq_norms, Pi.add_apply]
  ring

theorem radial_pair_not_integrable_of_energy_lower
    (f g : ℝ → ℂ) (R beta c : ℝ) (hc : 0 < c) (hb : -6 ≤ beta)
    (hlower : ∀ᶠ r in atTop, c * r ^ (2 * beta) ≤ homogeneousPairEnergy (f r, g r)) :
    ¬ (IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R) ∧
      IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) := by
  rintro ⟨hf, hg⟩
  have hE := radial_pair_energy_integrable f g R hf hg
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlower
  let A := max (max R T) 1
  have hAR : R ≤ A := (le_max_left R T).trans (le_max_left _ _)
  have hAT : T ≤ A := (le_max_right R T).trans (le_max_left _ _)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall : IntegrableOn (fun r : ℝ => c * r ^ (11 + 2 * beta)) (Ioi A) := by
    apply (hE.mono_set (Ioi_subset_Ioi hAR)).mono'
    · exact (measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hA.trans hr
    have hp : c * r ^ (11 + 2 * beta) = r ^ (11 : ℕ) * (c * r ^ (2 * beta)) := by
      rw [Real.rpow_add hr0]
      simp only [Real.rpow_ofNat]
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hp]
    exact mul_le_mul_of_nonneg_left (hT r (hAT.trans hr.le)) (by positivity)
  have hpower : IntegrableOn (fun r : ℝ => r ^ (11 + 2 * beta)) (Ioi A) := by
    have h := hsmall.const_mul c⁻¹
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  have hrp : ¬ IntegrableOn (fun r : ℝ => r ^ (11 + 2 * beta)) (Ioi A) := by
    intro h
    have : 11 + 2 * beta < -1 :=
      integrableAtFilter_rpow_atTop_iff.mp ⟨Ioi A, Ioi_mem_atTop A, h⟩
    linarith
  exact hrp hpower

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDefectExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The lower-order remainder cannot hide a transverse defect

This is the scalar final step after differentiating the original ODE:
the slowly varying value term is negligible compared with the forced
high-derivative power of a nonzero transverse component.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem radial_pair_not_integrable_of_defect_remainder
    (f g : ℝ → ℂ) (E : ℝ → ℝ) (R beta d c C B : ℝ) (N : ℕ)
    (hc : 0 < c) (hC : 0 < C) (hb : -6 ≤ beta - d)
    (hgap : 0 < (N : ℝ) + beta - d)
    (hElower : ∀ᶠ r in atTop, c ≤ r ^ (2 * d) * E r)
    (hderiv : ∀ᶠ r in atTop, r ^ (2 * beta) * E r ≤
      C * homogeneousPairEnergy (f r, g r) + B * r ^ (-2 * (N : ℝ))) :
    ¬ (IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R) ∧
      IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) := by
  let delta := 2 * ((N : ℝ) + beta - d)
  have hdelta : 0 < delta := by dsimp only [delta] <;> linarith
  have hsmall : ∀ᶠ r : ℝ in atTop, B * r ^ (-delta) ≤ c / 2 := by
    have hh : Tendsto (fun r : ℝ => B * r ^ (-delta)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (y := delta) hdelta).const_mul B
    have hh' := hh.eventually (gt_mem_nhds (half_pos hc))
    exact hh'.mono (fun _ h => h.le)
  apply radial_pair_not_integrable_of_energy_lower f g R (beta - d) (c / (2 * C))
    (by positivity) hb
  filter_upwards [hElower, hderiv, hsmall, eventually_gt_atTop (0 : ℝ)] with r hE hD hB hr
  have hp₁ : r ^ (2 * (beta - d)) * r ^ (2 * d) = r ^ (2 * beta) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hp₂ : r ^ (-delta) * r ^ (2 * (beta - d)) = r ^ (-2 * (N : ℝ)) := by
    rw [← Real.rpow_add hr]
    congr 1
    dsimp only [delta]
    ring
  have hE' := mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hr.le (2 * (beta - d)))
  rw [← mul_assoc, hp₁] at hE'
  have hB' := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hr.le (2 * (beta - d)))
  rw [mul_assoc B, hp₂] at hB'
  have hmain : c / 2 * r ^ (2 * (beta - d)) ≤ C * homogeneousPairEnergy (f r, g r) := by
    nlinarith [hE'.trans hD]
  apply (mul_le_mul_iff_right₀ hC).mp
  calc
    C * (c / (2 * C) * r ^ (2 * (beta - d))) = c / 2 * r ^ (2 * (beta - d)) := by
      field_simp
    _ ≤ C * homogeneousPairEnergy (f r, g r) := hmain

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDefectComparison
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact derivative-row comparison implies the radial L² obstruction

This is the quantitative two-channel inequality used after the falling-Euler
row and the differentiated outgoing remainder have been identified.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousPair_energy_control (w x : V) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : c * a * ‖w‖ ≤ ‖x‖ + b) :
    a ^ 2 * homogeneousPairEnergy w ≤
      (4 / c ^ 2) * homogeneousPairEnergy x + (4 / c ^ 2) * b ^ 2 := by
  have hs : (c * a * ‖w‖) ^ 2 ≤ (‖x‖ + b) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 h
  have hew := mul_le_mul_of_nonneg_left (homogeneousPairEnergy_upper w)
    (sq_nonneg (c * a))
  have hex := homogeneousPairEnergy_lower x
  have hsum : (‖x‖ + b) ^ 2 ≤ 2 * homogeneousPairEnergy x + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - b)]
  have htotal : c ^ 2 * (a ^ 2 * homogeneousPairEnergy w) ≤
      4 * homogeneousPairEnergy x + 4 * b ^ 2 := by
    calc
      _ ≤ 2 * (c * a * ‖w‖) ^ 2 := by convert hew using 1 <;> first | (with_reducible_and_instances rfl) | ring
      _ ≤ 2 * (‖x‖ + b) ^ 2 := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ _ := by linarith
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hc)).2
    (show a ^ 2 * homogeneousPairEnergy w * c ^ 2 ≤
      4 * homogeneousPairEnergy x + 4 * b ^ 2 by simpa only [mul_comm] using htotal)
  convert hdiv using 1
  all_goals try with_reducible_and_instances rfl
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEulerPhysical
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Falling Euler derivatives are the actual radial derivatives

This identity converts the exact logarithmic coefficient recurrence back to
the top physical derivative occurring in the homogeneous Sobolev norm.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousPair_iteratedDeriv_smooth (U : ℝ → V)
    (hU : ContDiffOn ℝ ∞ U (Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n U) (Ioi 0) := by
  induction n with
  | zero => simpa using hU
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

theorem homogeneousEulerDeriv_physical (U : ℝ → V)
    (hU : ContDiffOn ℝ ∞ U (Ioi 0)) (n : ℕ) (t : ℝ) :
    homogeneousEulerDeriv (fun s => U (Real.exp s)) n t =
      Real.exp ((n : ℝ) * t) • iteratedDeriv n U (Real.exp t) := by
  induction n generalizing t with
  | zero => simp [homogeneousEulerDeriv]
  | succ n ih =>
      have heq : homogeneousEulerDeriv (fun s => U (Real.exp s)) n =
          (fun s => Real.exp ((n : ℝ) * s) • iteratedDeriv n U (Real.exp s)) := funext ih
      have hUn : HasDerivAt (iteratedDeriv n U) (iteratedDeriv (n + 1) U (Real.exp t))
          (Real.exp t) := by
        rw [iteratedDeriv_succ]
        exact (((homogeneousPair_iteratedDeriv_smooth U hU n) _ (Real.exp_pos t)).contDiffAt
          (Ioi_mem_nhds (Real.exp_pos t))).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hUt : HasDerivAt (fun s => iteratedDeriv n U (Real.exp s))
          (Real.exp t • iteratedDeriv (n + 1) U (Real.exp t)) t :=
        hUn.scomp t (Real.hasDerivAt_exp t)
      have hweight : HasDerivAt (fun s : ℝ => Real.exp ((n : ℝ) * s))
          ((n : ℝ) * Real.exp ((n : ℝ) * t)) t := by
        convert ((hasDerivAt_id t).const_mul (n : ℝ)).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
      have hh := hweight.smul hUt
      change HasDerivAt (fun s => Real.exp ((n : ℝ) * s) • iteratedDeriv n U (Real.exp s)) _ t at hh
      change deriv (homogeneousEulerDeriv (fun s => U (Real.exp s)) n) t -
        (n : ℝ) • homogeneousEulerDeriv (fun s => U (Real.exp s)) n t = _
      rw [heq, hh.deriv]
      simp only [smul_smul]
      have hexp : Real.exp ((n : ℝ) * t) * Real.exp t = Real.exp (((n + 1 : ℕ) : ℝ) * t) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact logarithmic form of the original physical radial equation -/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousLogRadialDamping_eq (t : ℝ) :
    homogeneousLogRadialDamping t =
      Real.exp t • homogeneousRadialDamping (Real.exp t) - 1 := by
  have hr : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have he : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  all_goals
    simp only [homogeneousLogRadialDamping, homogeneousLogFastDiagonal,
      homogeneousRadialDamping, spectralTwoColumns_apply, add_apply, sub_apply,
      smul_apply, one_apply_eq_self, ContinuousLinearMap.ofNat_apply,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul, nsmul_eq_mul, mul_zero,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast,
      add_zero, zero_add, he, Complex.ofReal_mul]
    field_simp [hr]
    ring

theorem homogeneousLogRadialStiffness_eq (νp νm eta : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (t : ℝ) :
    homogeneousLogRadialStiffness νp νm eta m Q t =
      (Real.exp t) ^ 2 • homogeneousRadialStiffness νp νm eta m (Q t) (Real.exp t) := by
  have hr : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have he : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  all_goals
    simp only [homogeneousLogRadialStiffness, homogeneousRadialStiffness,
      spectralTwoColumns_apply, add_apply, smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul, mul_zero,
      add_zero, zero_add, he, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [hr]
    ring

theorem homogeneousLogEquation_transform (U W : ℝ → V) (B C : End) (t : ℝ)
    (hU : HasDerivAt U (W (Real.exp t)) (Real.exp t))
    (hW : HasDerivAt W (-B (W (Real.exp t)) - C (U (Real.exp t))) (Real.exp t)) :
    HasDerivAt (fun s => U (Real.exp s)) (Real.exp t • W (Real.exp t)) t ∧
    HasDerivAt (fun s => Real.exp s • W (Real.exp s))
      (-((Real.exp t • B - 1) (Real.exp t • W (Real.exp t))) -
        ((Real.exp t) ^ 2 • C) (U (Real.exp t))) t := by
  refine ⟨hU.scomp t (Real.hasDerivAt_exp t), ?_⟩
  apply ((Real.hasDerivAt_exp t).smul (hW.scomp t (Real.hasDerivAt_exp t))).congr_deriv
  simp only [smul_apply, sub_apply, one_apply_eq_self,
    ContinuousLinearMap.map_smul_of_tower, smul_sub, smul_neg, smul_smul, pow_two]
  abel

theorem homogeneousPhysicalRadial_logEquation (νp νm eta : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (U W : ℝ → V) (t : ℝ)
    (hU : HasDerivAt U (W (Real.exp t)) (Real.exp t))
    (hW : HasDerivAt W
      (-homogeneousRadialDamping (Real.exp t) (W (Real.exp t)) -
        homogeneousRadialStiffness νp νm eta m (Q (Real.exp t)) (Real.exp t)
          (U (Real.exp t))) (Real.exp t)) :
    HasDerivAt (fun s => U (Real.exp s)) (Real.exp t • W (Real.exp t)) t ∧
    HasDerivAt (fun s => Real.exp s • W (Real.exp s))
      (-homogeneousLogRadialDamping t (Real.exp t • W (Real.exp t)) -
        homogeneousLogRadialStiffness νp νm eta m (fun s => Q (Real.exp s)) t
          (U (Real.exp t))) t := by
  rw [homogeneousLogRadialDamping_eq, homogeneousLogRadialStiffness_eq]
  exact homogeneousLogEquation_transform U W _ _ t hU hW

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingComparison
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The high radial derivative detects the transverse outgoing defect

The exact Euler recurrence separates its velocity row from the outgoing
remainder. Dividing by the physical derivative scaling gives the power
comparison used with radial square integrability.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousEulerRows_defect_identity
    (B C : ℝ → End) (u v du dv F G : ℝ → V) (L : ℝ)
    (hB : ContDiffOn ℝ ∞ B (Ioi L)) (hC : ContDiffOn ℝ ∞ C (Ioi L))
    (hu : ∀ t, L < t → HasDerivAt u (du t) t)
    (hv : ∀ t, L < t → HasDerivAt v (dv t) t)
    (hdu : ∀ t, L < t → HasDerivAt du (-B t (du t) - C t (u t)) t)
    (hdv : ∀ t, L < t → HasDerivAt dv (-B t (dv t) - C t (v t)) t)
    (hF : ∀ t, L < t → HasDerivAt F (G t) t)
    (hG : ∀ t, L < t → HasDerivAt G (-B t (G t) - C t (F t)) t)
    (n : ℕ) (t : ℝ) (ht : L < t) (hd : spectralValueDet (u t) (v t) ≠ 0) :
    homogeneousEulerDeriv F n t =
      (homogeneousEulerRows B C n).2 t
        (G t - spectralRobinOperator (u t) (v t) (du t) (dv t) (F t)) +
      (spectralTwoColumns (homogeneousEulerDeriv u n t)
        (homogeneousEulerDeriv v n t) * spectralValueInverse (u t) (v t)) (F t) := by
  rw [homogeneousEulerRows_identity B C F G L hB hC hF hG n t ht,
    ← homogeneousEulerRows_outgoing_remainder B C u v du dv L hB hC
      hu hv hdu hdv n t ht hd]
  simp only [add_apply, mul_apply_eq_comp, map_sub]
  abel

theorem homogeneousLogRow_norm_comparison
    (U W H : V) (T R : End) (r c K M : ℝ) (n : ℕ)
    (hr : 0 < r) (hK : 0 ≤ K)
    (hrow : c * r ^ (2 * n) * ‖r • W‖ ≤ ‖T (r • W)‖)
    (hidentity : r ^ (n + 1) • H = T (r • W) + R U)
    (hR : ‖R‖ ≤ K) (hU : ‖U‖ ≤ M) :
    c * r ^ n * ‖W‖ ≤ ‖H‖ + K * M / r ^ (n + 1) := by
  have hRnorm : ‖R U‖ ≤ K * M :=
    (ContinuousLinearMap.le_opNorm R U).trans
      (mul_le_mul hR hU (norm_nonneg _) hK)
  have htri : ‖T (r • W)‖ ≤ r ^ (n + 1) * ‖H‖ + K * M := by
    calc
      _ = ‖r ^ (n + 1) • H - R U‖ := by rw [hidentity, add_sub_cancel_right]
      _ ≤ ‖r ^ (n + 1) • H‖ + ‖R U‖ := norm_sub_le _ _
      _ ≤ r ^ (n + 1) * ‖H‖ + K * M := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)]
        exact add_le_add le_rfl hRnorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hrow
  have hp : r ^ (2 * n) * r = r ^ n * r ^ (n + 1) := by
    rw [two_mul, pow_add, pow_succ]
    ring
  apply (mul_le_mul_iff_left₀ (pow_pos hr (n + 1))).mp
  calc
    (c * r ^ n * ‖W‖) * r ^ (n + 1) = c * (r ^ n * r ^ (n + 1)) * ‖W‖ := by ring
    _ = c * r ^ (2 * n) * (r * ‖W‖) := by rw [← hp]; ring
    _ ≤ r ^ (n + 1) * ‖H‖ + K * M := hrow.trans htri
    _ = (‖H‖ + K * M / r ^ (n + 1)) * r ^ (n + 1) := by
      field_simp [hr.ne']

theorem homogeneousLogRow_energy_comparison
    (U W H : V) (T R : End) (r c K M : ℝ) (n : ℕ)
    (hr : 0 < r) (hc : 0 < c) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hrow : c * r ^ (2 * n) * ‖r • W‖ ≤ ‖T (r • W)‖)
    (hidentity : r ^ (n + 1) • H = T (r • W) + R U)
    (hR : ‖R‖ ≤ K) (hU : ‖U‖ ≤ M) :
    r ^ (2 * (n : ℝ)) * homogeneousPairEnergy W ≤
      (4 / c ^ 2) * homogeneousPairEnergy H +
        (4 / c ^ 2) * (K * M) ^ 2 * r ^ (-2 * ((n + 1 : ℕ) : ℝ)) := by
  have he := homogeneousPair_energy_control W H (r ^ n)
    (K * M / r ^ (n + 1)) c (pow_nonneg hr.le _) (by positivity) hc
    (homogeneousLogRow_norm_comparison U W H T R r c K M n hr hK
      hrow hidentity hR hU)
  have hp : r ^ (2 * (n : ℝ)) = (r ^ n) ^ 2 := by
    rw [mul_comm (2 : ℝ), Real.rpow_mul hr.le, Real.rpow_ofNat, Real.rpow_natCast]
  have hq : r ^ (-2 * ((n + 1 : ℕ) : ℝ)) = ((r ^ (n + 1))⁻¹) ^ 2 := by
    rw [show -2 * ((n + 1 : ℕ) : ℝ) = (-((n + 1 : ℕ) : ℝ)) * 2 by ring,
      Real.rpow_mul hr.le, Real.rpow_ofNat, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [hp, hq]
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  simp only [div_eq_mul_inv, mul_pow]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingDefectZero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Radial square integrability forces the outgoing defect to vanish

A nonzero defect has a fixed polynomial energy lower bound. The exact
high-derivative comparison and the twelve-dimensional radial measure
contradict that bound, even with the decaying outgoing remainder present.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousOutgoingDefect_eq_zero
    (W e : ℝ → V) (omega₁ omega₂ : ℝ → ℝ) (f g : ℝ → ℂ)
    (R d M beta C B : ℝ) (N : ℕ)
    (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 < C)
    (hbeta : -6 ≤ beta - d) (hgap : 0 < (N : ℝ) + beta - d)
    (hW : ∀ r, R ≤ r → HasDerivAt W
      (-(((d / r : ℝ) : ℂ) + Complex.I * omega₁ r) * (W r).1 - (e r).1,
        -(((d / r : ℝ) : ℂ) + Complex.I * omega₂ r) * (W r).2 - (e r).2) r)
    (he : ∀ r, R ≤ r → ‖e r‖ ≤ M / r ^ 3 * ‖W r‖)
    (hcomparison : ∀ᶠ r in atTop, r ^ (2 * beta) * homogeneousPairEnergy (W r) ≤
      C * homogeneousPairEnergy (f r, g r) + B * r ^ (-2 * (N : ℝ)))
    (hf : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R))
    (hg : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) :
    ∀ r, R ≤ r → W r = 0 := by
  intro r hr
  by_contra hn
  obtain ⟨c, hc, hlower⟩ := homogeneousDefect_nonzero_power_bound W e
    omega₁ omega₂ d M r hM (hR.trans_le hr) hn
    (fun s hs => hW s (hr.trans hs)) (fun s hs => he s (hr.trans hs))
  have hlower' : ∀ᶠ s in atTop, c ≤ s ^ (2 * d) * homogeneousPairEnergy (W s) :=
    (eventually_ge_atTop r).mono hlower
  exact radial_pair_not_integrable_of_defect_remainder f g
    (fun s => homogeneousPairEnergy (W s)) R beta d c C B N hc hC
      hbeta hgap hlower' hcomparison ⟨hf, hg⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingDefectEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing Robin estimate gives the exact defect energy equation -/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

private theorem radial_coefficient_split (z : ℂ) (r omega : ℝ) :
    11 / (r : ℂ) + Complex.I * omega + (r⁻¹ : ℝ) • z =
      (((11 + z.re) / r : ℝ) : ℂ) + Complex.I * (omega + z.im / r) := by
  apply Complex.ext
  all_goals
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im, div_eq_mul_inv]
    ring

theorem homogeneousOutgoingDefect_damping
    (νp νm : ℂ) (hν : νp.re = νm.re) (A : End) (r : ℝ) (w : V) :
    -(homogeneousRadialDamping r + A) w =
      (-((((11 + νp.re) / r : ℝ) : ℂ) +
          Complex.I * (r / 2 + νp.im / r)) * w.1 -
          ((A - r⁻¹ • homogeneousDiagonal νp νm) w).1,
        -((((11 + νp.re) / r : ℝ) : ℂ) +
          Complex.I * (-r / 2 + νm.im / r)) * w.2 -
          ((A - r⁻¹ • homogeneousDiagonal νp νm) w).2) := by
  have hp := radial_coefficient_split νp r (r / 2)
  have hm := radial_coefficient_split νm r (-r / 2)
  rw [← hν] at hm
  apply Prod.ext
  all_goals
    simp only [homogeneousRadialDamping, homogeneousDiagonal, spectralTwoColumns_apply,
      add_apply, sub_apply, smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul,
      mul_zero, add_zero, zero_add]
  · have hp' : 11 / (r : ℂ) + Complex.I * r / 2 + (r⁻¹ : ℝ) • νp =
        (((11 + νp.re) / r : ℝ) : ℂ) + Complex.I * (r / 2 + νp.im / r) := by
      convert hp using 1 <;> first | (with_reducible_and_instances rfl) | (push_cast <;> ring)
    rw [← hp']
    simp only [Complex.real_smul]
    ring
  · have hm' : 11 / (r : ℂ) - Complex.I * r / 2 + (r⁻¹ : ℝ) • νm =
        (((11 + νp.re) / r : ℝ) : ℂ) + Complex.I * (-r / 2 + νm.im / r) := by
      convert hm using 1 <;> first | (with_reducible_and_instances rfl) | (push_cast <;> ring)
    rw [← hm']
    simp only [Complex.real_smul]
    ring

theorem homogeneousOutgoingDefect_hasDerivAt
    (νp νm : ℂ) (hν : νp.re = νm.re) (A : ℝ → End) (W : ℝ → V) (r : ℝ)
    (hW : HasDerivAt W (-(homogeneousRadialDamping r + A r) (W r)) r) :
    HasDerivAt W
      (-((((11 + νp.re) / r : ℝ) : ℂ) +
          Complex.I * (r / 2 + νp.im / r)) * (W r).1 -
          ((A r - r⁻¹ • homogeneousDiagonal νp νm) (W r)).1,
        -((((11 + νp.re) / r : ℝ) : ℂ) +
          Complex.I * (-r / 2 + νm.im / r)) * (W r).2 -
          ((A r - r⁻¹ • homogeneousDiagonal νp νm) (W r)).2) r :=
  hW.congr_deriv (homogeneousOutgoingDefect_damping νp νm hν (A r) r (W r))

theorem homogeneousOutgoingDefect_eventually_zero
    (νp νm : ℂ) (hν : νp.re = νm.re) (A : ℝ → End) (W : ℝ → V)
    (f g : ℝ → ℂ) (R beta C B : ℝ) (N : ℕ)
    (hR : 0 < R) (hC : 0 < C)
    (hbeta : -6 ≤ beta - (11 + νp.re))
    (hgap : 0 < (N : ℝ) + beta - (11 + νp.re))
    (hW : ∀ r, R ≤ r → HasDerivAt W
      (-(homogeneousRadialDamping r + A r) (W r)) r)
    (hA : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in atTop,
      ‖A r - r⁻¹ • homogeneousDiagonal νp νm‖ ≤ M / r ^ 3)
    (hcomparison : ∀ᶠ r in atTop, r ^ (2 * beta) * homogeneousPairEnergy (W r) ≤
      C * homogeneousPairEnergy (f r, g r) + B * r ^ (-2 * (N : ℝ)))
    (hf : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R))
    (hg : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) :
    ∀ᶠ r in atTop, W r = 0 := by
  obtain ⟨M, hM, hAM⟩ := hA
  obtain ⟨T, hT⟩ := eventually_atTop.mp hAM
  let S := max R T
  have hRS : R ≤ S := le_max_left _ _
  have hTS : T ≤ S := le_max_right _ _
  have hzero := homogeneousOutgoingDefect_eq_zero W
    (fun r => (A r - r⁻¹ • homogeneousDiagonal νp νm) (W r))
    (fun r => r / 2 + νp.im / r) (fun r => -r / 2 + νm.im / r)
    f g S (11 + νp.re) M beta C B N (hR.trans_le hRS) hM hC hbeta hgap
    (fun r hr => by
      simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_ofNat] using
        homogeneousOutgoingDefect_hasDerivAt νp νm hν A W r (hW r (hRS.trans hr)))
    (fun r hr => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hT r (hTS.trans hr)) (norm_nonneg _)))
    hcomparison (hf.mono_set (Ioi_subset_Ioi hRS)) (hg.mono_set (Ioi_subset_Ioi hRS))
  exact (eventually_ge_atTop S).mono hzero

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRegularRank
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Regular normalization at the origin forces independence at every positive matching radius. -/

open Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralRegularField_add (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (Z W : E₄) :
    spectralRegularField d A B cp cm r (Z+W)=
      spectralRegularField d A B cp cm r Z+spectralRegularField d A B cp cm r W := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralRegularField,Prod.fst_add,Prod.snd_add]
  all_goals ring

theorem spectralRegularField_smul (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (a : ℂ) (Z : E₄) :
    spectralRegularField d A B cp cm r (a • Z)=a • spectralRegularField d A B cp cm r Z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralRegularField,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingPropagation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Propagating the outgoing plane back from a mode-dependent far radius

The ODE is linear on every positive closed annulus. A representation by
the two outgoing columns at one far point therefore holds at the fixed
radius used by the canonical boundary operator.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem physicalField_combination (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (a b : ℂ) (Zp Zm : V₄) :
    spectralPhysicalCircularField νp νm eta m q r (a • Zp + b • Zm) =
      a • spectralPhysicalCircularField νp νm eta m q r Zp +
        b • spectralPhysicalCircularField νp νm eta m q r Zm := by
  simp only [spectralPhysicalCircularField_regular, spectralRegularField_add,
    spectralRegularField_smul]

private theorem physicalField_sub (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (Z W : V₄) :
    spectralPhysicalCircularField νp νm eta m q r (Z - W) =
      spectralPhysicalCircularField νp νm eta m q r Z -
        spectralPhysicalCircularField νp νm eta m q r W := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using
    physicalField_combination νp νm eta m q r 1 (-1) Z W

theorem homogeneousPhysicalOutgoingPlane_backward
    (νp νm eta : ℂ) (m : ℕ) (Q : ℝ → ℂ) (Z Zp Zm : ℝ → V₄)
    (R T : ℝ) (hR : 0 < R) (hRT : R ≤ T)
    (hQ : ContinuousOn Q (Icc R T))
    (hZ : ∀ r ∈ Icc R T, HasDerivAt Z
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Z r)) r)
    (hZp : ∀ r ∈ Icc R T, HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zp r)) r)
    (hZm : ∀ r ∈ Icc R T, HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zm r)) r)
    (c : ℂ × ℂ) (hc : Z T = c.1 • Zp T + c.2 • Zm T) :
    Z R = c.1 • Zp R + c.2 • Zm R := by
  let D := fun r => Z r - (c.1 • Zp r + c.2 • Zm r)
  have hd (r : ℝ) (hr : r ∈ Icc R T) : HasDerivAt D
      (spectralPhysicalCircularField νp νm eta m (Q r) r (D r)) r := by
    apply ((hZ r hr).sub (((hZp r hr).const_smul c.1).add
      ((hZm r hr).const_smul c.2))).congr_deriv
    dsimp only [D]
    rw [physicalField_sub, physicalField_combination]
  obtain ⟨C, hC⟩ := spectralPhysicalCircularField_bounded_on νp νm eta m Q R T hR hQ
  have hzero := spectral_zero_on_annulus D
    (fun r => spectralPhysicalCircularField νp νm eta m (Q r) r (D r)) R T C
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt) hd
    (fun r hr => hC r hr (D r)) (by simp only [D, hc, sub_self]) R ⟨le_rfl, hRT⟩
  exact sub_eq_zero.mp hzero

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingRadialRows
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The logarithmic derivative-row estimate in physical radius -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

private theorem scalar_iterated_smooth (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) (Ioi 0) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

theorem homogeneousPair_iteratedDeriv (f g : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    iteratedDeriv n (fun s => (f s, g s)) r = (iteratedDeriv n f r, iteratedDeriv n g r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
      have he : iteratedDeriv n (fun s => (f s, g s)) =ᶠ[𝓝 r]
          (fun s => (iteratedDeriv n f s, iteratedDeriv n g s)) :=
        Filter.mem_of_superset (Ioi_mem_nhds hr) (fun s hs => ih s hs)
      have hfs := scalar_iterated_smooth f hf n
      have hgs := scalar_iterated_smooth g hg n
      have hfd := ((hfs r hr).contDiffAt (Ioi_mem_nhds hr)).differentiableAt
        (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (∞ : WithTop ℕ∞) ≠ 0)
      have hgd := ((hgs r hr).contDiffAt (Ioi_mem_nhds hr)).differentiableAt
        (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (∞ : WithTop ℕ∞) ≠ 0)
      rw [iteratedDeriv_succ, he.deriv_eq]
      simpa only [iteratedDeriv_succ] using (hfd.hasDerivAt.prodMk hgd.hasDerivAt).deriv

theorem homogeneousOutgoingRows_physical_comparison
    (U W : ℝ → V) (T R : ℝ → End) (n : ℕ) (c K M : ℝ)
    (hU : ContDiffOn ℝ ∞ U (Ioi 0)) (hc : 0 < c) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hbound : ∀ r, ‖U r‖ ≤ M)
    (hrow : ∀ᶠ t in atTop, ∀ w : V,
      c * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤ ‖T t w‖)
    (hR : ∀ᶠ t in atTop, ‖R t‖ ≤ K)
    (hid : ∀ᶠ t in atTop,
      homogeneousEulerDeriv (fun s => U (Real.exp s)) (n + 1) t =
        T t (Real.exp t • W (Real.exp t)) + R t (U (Real.exp t))) :
    ∀ᶠ r in atTop, r ^ (2 * (n : ℝ)) * homogeneousPairEnergy (W r) ≤
      (4 / c ^ 2) * homogeneousPairEnergy (iteratedDeriv (n + 1) U r) +
        (4 / c ^ 2) * (K * M) ^ 2 * r ^ (-2 * ((n + 1 : ℕ) : ℝ)) := by
  have hall := hrow.and (hR.and hid)
  have hlog := Real.tendsto_log_atTop.eventually hall
  filter_upwards [hlog, eventually_gt_atTop (0 : ℝ)] with r h hr
  have he2 : Real.exp (2 * (n : ℝ) * Real.log r) = r ^ (2 * n) := by
    rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hr]
  have heN : Real.exp (((n + 1 : ℕ) : ℝ) * Real.log r) = r ^ (n + 1) := by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  have hident := h.2.2
  rw [homogeneousEulerDeriv_physical U hU, heN, Real.exp_log hr] at hident
  apply homogeneousLogRow_energy_comparison (U r) (W r)
    (iteratedDeriv (n + 1) U r) (T (Real.log r)) (R (Real.log r))
    r c K M n hr hc hK hM
  · simpa only [he2, Real.exp_log hr] using h.1 (r • W r)
  · exact hident
  · exact h.2.1
  · exact hbound r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalColumnJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact value and derivative maps of the physical outgoing columns -/

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneousCircularValue_derivatives (νp νm eta q : ℂ) (m : ℕ)
    (Y : ℝ → V₄) (t : ℝ)
    (hY : HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m q (Y t)) t) :
    deriv (fun s => (Y s).1.1) t = (Y t).1.2 ∧
      deriv (fun s => (Y s).2.1) t = (Y t).2.2 := by
  have hp := (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t hY
  have hm := (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t hY
  constructor
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_fst',
      circularLeadingField, circularBoundedField, Prod.fst_add, zero_add]
      using (homogeneousPair_fst_hasDerivAt hp).deriv
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_snd',
      circularLeadingField, circularBoundedField, Prod.snd_add, Prod.fst_add, zero_add]
      using (homogeneousPair_fst_hasDerivAt hm).deriv

theorem homogeneousPhysicalState_pair_derivatives
    (νp νm eta : ℂ) (m : ℕ) (Q : ℂ) (Z : ℝ → V₄) (r : ℝ)
    (hZ : HasDerivAt Z (spectralPhysicalCircularField νp νm eta m Q r (Z r)) r) :
    HasDerivAt (fun s => spectralPhysicalValueMap (Z s))
        (spectralPhysicalDerivativeMap (Z r)) r ∧
      HasDerivAt (fun s => spectralPhysicalDerivativeMap (Z s))
        (-homogeneousRadialDamping r (spectralPhysicalDerivativeMap (Z r)) -
          homogeneousRadialStiffness νp νm eta m Q r (spectralPhysicalValueMap (Z r))) r := by
  have hv := (spectralPhysicalValueMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hZ
  have hd := (spectralPhysicalDerivativeMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hZ
  exact ⟨hv, hd.congr_deriv (homogeneousRadial_acceleration νp νm eta m Q r (Z r))⟩

theorem homogeneousPhysicalColumn_logValue (νp νm : ℂ) (Y : ℝ → V₄) (r : ℝ) :
    spectralPhysicalValueMap (spectralPhysicalPair νp νm Y r) =
      homogeneousPhysicalLogColumn νp νm (fun t => (Y t).1.1)
        (fun t => (Y t).2.1) (Real.log r) := rfl

theorem homogeneousPhysicalColumn_logDerivative
    (νp νm : ℂ) (Y : ℝ → V₄) (r : ℝ)
    (hp : deriv (fun t => (Y t).1.1) (Real.log r) = (Y (Real.log r)).1.2)
    (hm : deriv (fun t => (Y t).2.1) (Real.log r) = (Y (Real.log r)).2.2) :
    spectralPhysicalDerivativeMap (spectralPhysicalPair νp νm Y r) =
      r⁻¹ • homogeneousPhysicalLogDerivativeColumn νp νm
        (fun t => (Y t).1.1) (fun t => (Y t).2.1) (Real.log r) := by
  change (Complex.exp (νp * (Real.log r : ℂ)) / (r : ℂ) *
      (νp * (Y (Real.log r)).1.1 + (Y (Real.log r)).1.2),
    Complex.exp (νm * (Real.log r : ℂ)) / (r : ℂ) *
      (νm * (Y (Real.log r)).2.1 + (Y (Real.log r)).2.2)) = _
  rw [homogeneousPhysicalLogDerivativeColumn, homogeneousDiagonal_apply,
    homogeneousDiagonal_apply]
  apply Prod.ext
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Complex.real_smul, hp, hm, div_eq_mul_inv, Complex.ofReal_inv]
    ring

theorem homogeneousRobin_smul_derivatives (u v du dv : V) (c : ℝ) :
    spectralRobinOperator u v (c • du) (c • dv) = c • spectralRobinOperator u v du dv := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [spectralRobinOperator, ContinuousLinearMap.comp_apply, smul_apply,
    spectralTwoColumns_apply]
  rw [smul_comm _ c du, smul_comm _ c dv, smul_add]

theorem homogeneousPhysicalColumn_robin (νp νm : ℂ) (Yp Ym : ℝ → V₄) (r : ℝ)
    (hpp : deriv (fun t => (Yp t).1.1) (Real.log r) = (Yp (Real.log r)).1.2)
    (hpm : deriv (fun t => (Yp t).2.1) (Real.log r) = (Yp (Real.log r)).2.2)
    (hmp : deriv (fun t => (Ym t).1.1) (Real.log r) = (Ym (Real.log r)).1.2)
    (hmm : deriv (fun t => (Ym t).2.1) (Real.log r) = (Ym (Real.log r)).2.2) :
    spectralRobinOperator
      (spectralPhysicalValueMap (spectralPhysicalPair νp νm Yp r))
      (spectralPhysicalValueMap (spectralPhysicalPair νp νm Ym r))
      (spectralPhysicalDerivativeMap (spectralPhysicalPair νp νm Yp r))
      (spectralPhysicalDerivativeMap (spectralPhysicalPair νp νm Ym r)) =
      r⁻¹ • spectralRobinOperator
        (homogeneousPhysicalLogColumn νp νm (fun t => (Yp t).1.1) (fun t => (Yp t).2.1)
          (Real.log r))
        (homogeneousPhysicalLogColumn νp νm (fun t => (Ym t).1.1) (fun t => (Ym t).2.1)
          (Real.log r))
        (homogeneousPhysicalLogDerivativeColumn νp νm
          (fun t => (Yp t).1.1) (fun t => (Yp t).2.1) (Real.log r))
        (homogeneousPhysicalLogDerivativeColumn νp νm
          (fun t => (Ym t).1.1) (fun t => (Ym t).2.1) (Real.log r)) := by
  rw [homogeneousPhysicalColumn_logValue, homogeneousPhysicalColumn_logValue,
    homogeneousPhysicalColumn_logDerivative νp νm Yp r hpp hpm,
    homogeneousPhysicalColumn_logDerivative νp νm Ym r hmp hmm,
    homogeneousRobin_smul_derivatives]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Selection of the outgoing plane by the top radial derivative -/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "V₄" => V × V

theorem homogeneousPhysicalOutgoing_selection
    (νp νm eta : ℂ) (m n : ℕ) (Q : ℝ → ℂ) (Z Zp Zm : ℝ → V₄)
    (R₀ L c : ℝ) (hR₀ : 0 < R₀) (hL : Real.log R₀ ≤ L) (hc : 0 < c)
    (hν : νp.re = νm.re)
    (hbeta : -6 ≤ (n : ℝ) - (11 + νp.re))
    (hgap : 0 < ((n + 1 : ℕ) : ℝ) + n - (11 + νp.re))
    (hQ : ContinuousOn Q (Ici R₀))
    (hZ : ∀ r, R₀ ≤ r → HasDerivAt Z
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Z r)) r)
    (hZp : ∀ r, R₀ ≤ r → HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zp r)) r)
    (hZm : ∀ r, R₀ ≤ r → HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zm r)) r)
    (hU : ContDiffOn ℝ ∞ (fun r => spectralPhysicalValueMap (Z r)) (Ioi 0))
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖spectralPhysicalValueMap (Z r)‖ ≤ M)
    (hL2p : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (n + 1) (fun s => spectralPhysicalValueMap (Z s)) r).1‖ ^ 2) (Ioi 0))
    (hL2m : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (n + 1) (fun s => spectralPhysicalValueMap (Z s)) r).2‖ ^ 2) (Ioi 0))
    (hB : ContDiffOn ℝ ∞ homogeneousLogRadialDamping (Ioi L))
    (hC : ContDiffOn ℝ ∞
      (homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))) (Ioi L))
    (hrow : ∀ᶠ t in atTop, ∀ w : V,
      c * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤
      ‖(homogeneousEulerRows homogeneousLogRadialDamping
        (homogeneousLogRadialStiffness νp νm eta m (fun s => Q (Real.exp s)))
        (n + 1)).2 t w‖)
    (hrem : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (spectralPhysicalValueMap (Zp (Real.exp t)))
        (spectralPhysicalValueMap (Zm (Real.exp t))) ≠ 0 ∧
      ‖spectralTwoColumns
        (homogeneousEulerDeriv (fun s => spectralPhysicalValueMap (Zp (Real.exp s))) (n + 1) t)
        (homogeneousEulerDeriv (fun s => spectralPhysicalValueMap (Zm (Real.exp s))) (n + 1) t) *
        spectralValueInverse (spectralPhysicalValueMap (Zp (Real.exp t)))
          (spectralPhysicalValueMap (Zm (Real.exp t)))‖ ≤ K)
    (herr : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in atTop,
      ‖spectralJetRobin (Zp r) (Zm r) - r⁻¹ • homogeneousDiagonal νp νm‖ ≤ M / r ^ 3)
    (R : ℝ) (hR : R₀ ≤ R) :
    ∃ a : V, Z R = a.1 • Zp R + a.2 • Zm R := by
  let U := fun r => spectralPhysicalValueMap (Z r)
  let Vd := fun r => spectralPhysicalDerivativeMap (Z r)
  let A := fun r => spectralJetRobin (Zp r) (Zm r)
  let W := homogeneousRadialDefect A U Vd
  let logU := fun t => U (Real.exp t)
  let logV := fun t => Real.exp t • Vd (Real.exp t)
  let up := fun t => spectralPhysicalValueMap (Zp (Real.exp t))
  let um := fun t => spectralPhysicalValueMap (Zm (Real.exp t))
  let dp := fun t => Real.exp t • spectralPhysicalDerivativeMap (Zp (Real.exp t))
  let dm := fun t => Real.exp t • spectralPhysicalDerivativeMap (Zm (Real.exp t))
  let C := homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))
  have hrad (t : ℝ) (ht : L < t) : R₀ ≤ Real.exp t := by
    rw [← Real.exp_log hR₀]
    exact Real.exp_le_exp.mpr (hL.trans ht.le)
  have hlogs (S : ℝ → V₄)
      (hS : ∀ r, R₀ ≤ r → HasDerivAt S
        (spectralPhysicalCircularField νp νm eta m (Q r) r (S r)) r)
      (t : ℝ) (ht : L < t) :=
    homogeneousPhysicalRadial_logEquation νp νm eta m Q
      (fun r => spectralPhysicalValueMap (S r))
      (fun r => spectralPhysicalDerivativeMap (S r)) t
      (homogeneousPhysicalState_pair_derivatives νp νm eta m _ S _ (hS _ (hrad t ht))).1
      (homogeneousPhysicalState_pair_derivatives νp νm eta m _ S _ (hS _ (hrad t ht))).2
  have hAscale (t : ℝ) : spectralRobinOperator (up t) (um t) (dp t) (dm t) =
      Real.exp t • A (Real.exp t) :=
    homogeneousRobin_smul_derivatives _ _ _ _ _
  obtain ⟨K, hK, hremK⟩ := hrem
  obtain ⟨M, hM, hMbound⟩ := hbounded
  let T := (homogeneousEulerRows homogeneousLogRadialDamping C (n + 1)).2
  let Rem := fun t => spectralTwoColumns (homogeneousEulerDeriv up (n + 1) t)
    (homogeneousEulerDeriv um (n + 1) t) * spectralValueInverse (up t) (um t)
  have hid : ∀ᶠ t in atTop, homogeneousEulerDeriv logU (n + 1) t =
      T t (Real.exp t • W (Real.exp t)) + Rem t (U (Real.exp t)) := by
    filter_upwards [hremK, eventually_gt_atTop L] with t ht hLt
    have hh := homogeneousEulerRows_defect_identity homogeneousLogRadialDamping C
      up um dp dm logU logV L hB hC
      (fun t ht => (hlogs Zp hZp t ht).1) (fun t ht => (hlogs Zm hZm t ht).1)
      (fun t ht => (hlogs Zp hZp t ht).2) (fun t ht => (hlogs Zm hZm t ht).2)
      (fun t ht => (hlogs Z hZ t ht).1) (fun t ht => (hlogs Z hZ t ht).2)
      (n + 1) t hLt ht.1
    have hw : logV t - spectralRobinOperator (up t) (um t) (dp t) (dm t) (logU t) =
        Real.exp t • W (Real.exp t) := by
      rw [hAscale]
      simp only [logV, logU, W, homogeneousRadialDefect, smul_apply, smul_sub]
    simpa only [hw] using hh
  have hcomp := homogeneousOutgoingRows_physical_comparison U W T Rem n c K M
    hU hc hK hM hMbound hrow (hremK.mono fun _ h => h.2) hid
  have hd : ∀ᶠ r in atTop, spectralValueDet (spectralPhysicalValueMap (Zp r))
      (spectralPhysicalValueMap (Zm r)) ≠ 0 := by
    filter_upwards [Real.tendsto_log_atTop.eventually hremK,
      eventually_gt_atTop (0 : ℝ)] with r hr hr0
    simpa only [Real.exp_log hr0] using hr.1
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hd
  let R₂ := max R₀ R₁
  have hW (r : ℝ) (hr : R₂ ≤ r) : HasDerivAt W
      (-(homogeneousRadialDamping r + A r) (W r)) r := by
    have hr₀ := (le_max_left R₀ R₁).trans hr
    have hp := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Zp r (hZp r hr₀)
    have hm := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Zm r (hZm r hr₀)
    have hu := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Z r (hZ r hr₀)
    exact homogeneousRadialDefect_from_columns _ _ _ _ _ _ U Vd r hp.1 hm.1 hp.2 hm.2
      (hR₁ r ((le_max_right R₀ R₁).trans hr)) hu.1 hu.2
  have hwzero := homogeneousOutgoingDefect_eventually_zero νp νm hν A W
    (fun r => (iteratedDeriv (n + 1) U r).1)
    (fun r => (iteratedDeriv (n + 1) U r).2) R₂ n (4 / c ^ 2)
    ((4 / c ^ 2) * (K * M) ^ 2) (n + 1)
    (hR₀.trans_le (le_max_left _ _)) (by positivity) hbeta hgap hW herr hcomp
    (hL2p.mono_set (Ioi_subset_Ioi (by positivity : 0 ≤ R₂)))
    (hL2m.mono_set (Ioi_subset_Ioi (by positivity : 0 ≤ R₂)))
  have hout : ∀ᶠ r in atTop, ∃ a : V, Z r = a.1 • Zp r + a.2 • Zm r := by
    filter_upwards [hwzero, hd] with r hw hd'
    apply (spectralJetRobin_plane _ _ _ hd').1
    exact sub_eq_zero.mp hw
  obtain ⟨T', ⟨a, ha⟩, hT'⟩ := (hout.and (eventually_ge_atTop R)).exists
  refine ⟨a, homogeneousPhysicalOutgoingPlane_backward νp νm eta m Q Z Zp Zm R T'
    (hR₀.trans_le hR) hT' ?_ ?_ ?_ ?_ a ha⟩
  · exact hQ.mono (fun _ hr => hR.trans hr.1)
  · exact fun _ hr => hZ _ (hR.trans hr.1)
  · exact fun _ hr => hZp _ (hR.trans hr.1)
  · exact fun _ hr => hZm _ (hR.trans hr.1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalProfile
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical odd-power profile supplies the exact coefficient scaling identity. -/

namespace DefocusingNLS

theorem spectralPhysicalFactor_scale (m : ℕ) (hm : 0 < m) (b r : ℝ) (hr : 0 < r) :
    (Complex.exp ((-1/(m : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))*
      star (Complex.exp ((-1/(m : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))))^m=
      1/(r : ℂ)^2 := by
  let A := Complex.exp ((-1/(m : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))
  change (A*star A)^m=1/(r : ℂ)^2
  rw [Complex.star_def,Complex.mul_conj']
  norm_cast
  rw [← pow_mul]
  change ‖A‖^(2*m)=1/r^2
  rw [radialPhysicalFactor_norm_power m hm b r hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousMatchedOutgoing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual weighted-L² eigenchannels belong to the canonical outgoing plane -/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "V" => ℂ × ℂ
local notation "V₄" => V × V
local notation "End" => V →L[ℂ] V

theorem homogeneous_matched_pair_canonical_span
    (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (eta : ℂ) (N : ℕ) (hN : 7 ≤ N)
    (lam : ℂ) (hhalf : -(1 / 32 : ℝ) ≤ lam.re)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) eta lam f g)
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f r, g r)‖ ≤ M)
    (hL2f : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N f r‖ ^ 2) (Ioi 0))
    (hL2g : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N g r‖ ^ 2) (Ioi 0))
    (Yp Ym : ℂ → ℝ → V₄)
    (hYp : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1, 0) Yp)
    (hYm : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0, 1) Ym)
    (R : ℝ) (hR : innerBoundaryRadius < R) :
    ∃ a : V, harmonicRadialState f g R =
      a.1 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) R +
      a.2 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) R := by
  let m := n + radialInnerShootingThreshold
  let ν := radialShootingNu m z
  let νp := ν - 2 * lam
  let νm := star ν - 2 * lam
  let b := radialShootingB (profileMatchingParameter z)
  let q := fun t => (radialExteriorCanonical ν m (radialShootingM z)
    (Real.log innerBoundaryRadius) t).1
  let Q := fun r => Complex.exp (ν * (Real.log r : ℂ)) * q (Real.log r)
  let Zp := spectralPhysicalPair νp νm (Yp lam)
  let Zm := spectralPhysicalPair νp νm (Ym lam)
  let k := N - 1
  let R₀ := (innerBoundaryRadius + R) / 2
  have hm : 1 ≤ m := by
    exact Nat.one_le_iff_ne_zero.mpr (radialShootingInner_power_pos n
      (profileMatchingParameter z)).ne'
  have hkn : k + 1 = N := by dsimp only [k]; omega
  have hinner : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
  have hR₀ : 0 < R₀ := by dsimp only [R₀] <;> linarith
  have hinner₀ : innerBoundaryRadius < R₀ := by dsimp only [R₀] <;> linarith
  have h₀R : R₀ ≤ R := by dsimp only [R₀] <;> linarith
  have hνform : ν = -1 / (m : ℂ) + 2 * Complex.I * (b : ℂ) := by
    dsimp only [ν, b, m]
    unfold radialShootingNu radialShootingQ
    ring
  have hνphysical : ν = -2 * (radialShootingA n : ℂ) + 2 * Complex.I * (b : ℂ) :=
    radialShootingNu_physical n z
  have hνre : ν.re = -2 * radialShootingA n := by
    rw [hνphysical]
    simp [Complex.mul_re, Complex.mul_im]
  have hsame : νp.re = νm.re := by simp [νp, νm, Complex.sub_re]
  have hνweight : 2 * (m : ℝ) * ν.re = -2 := by
    rw [hνre]
    have ha := radialShootingA_power n (profileMatchingParameter z)
    change 2 * radialShootingA n * (m : ℝ) = 1 at ha
    nlinarith
  have hQeq (r : ℝ) (hr : R₀ ≤ r) : Q r = radialMatchedProfile n z r := by
    have hri : innerBoundaryRadius < r := hinner₀.trans_le hr
    simp only [radialMatchedProfile, ite_eq_right hri.not_ge,
      radialShootingExteriorProfile, radialPhysicalExterior, Q, q, ν, m]
  have hQlog (t : ℝ) : Q (Real.exp t) = Complex.exp (ν * (t : ℂ)) * q t := by
    simp only [Q, Real.log_exp]
  have hZ (r : ℝ) (hr : R₀ ≤ r) : HasDerivAt (harmonicRadialState f g)
      (spectralPhysicalCircularField νp νm eta m (Q r) r (harmonicRadialState f g r)) r := by
    have hh := harmonicRadialState_hasDerivAt (radialShootingA n) b m
      (radialMatchedProfile n z) f g eta lam hf hg he r (hR₀.trans_le hr)
    have hs : star ν = -2 * (radialShootingA n : ℂ) - 2 * Complex.I * (b : ℂ) := by
      rw [hνphysical]
      simp only [star_add, star_mul, star_ofNat, star_neg, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    dsimp only [νp, νm]
    rw [hs, hνphysical, hQeq r hr]
    exact hh
  have hZp : ∀ r, R₀ ≤ r → HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zp r)) r := by
    intro r hr
    have hh := spectralPhysicalPair_hasDerivAt ν lam eta m hm q (Yp lam) r (hR₀.trans_le hr)
    apply hh
    · rw [hνform]
      exact spectralPhysicalFactor_scale m (by omega) b r (hR₀.trans_le hr)
    · exact hYp.1 lam (Real.log r) (Real.log_nonneg
        (le_trans (by linarith [innerBoundaryRadius_bounds.1]) (hinner₀.le.trans hr)))
  have hZm : ∀ r, R₀ ≤ r → HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zm r)) r := by
    intro r hr
    apply spectralPhysicalPair_hasDerivAt ν lam eta m hm q (Ym lam) r (hR₀.trans_le hr)
    · rw [hνform]
      exact spectralPhysicalFactor_scale m (by omega) b r (hR₀.trans_le hr)
    · exact hYm.1 lam (Real.log r) (Real.log_nonneg
        (le_trans (by linarith [innerBoundaryRadius_bounds.1]) (hinner₀.le.trans hr)))
  obtain ⟨hfs, hgs⟩ := harmonicRadialEigenpair_contDiffOn (radialShootingA n) b m
    (radialMatchedProfile n z) f g eta lam hf hg he 0 le_rfl
    (radialMatchedProfile_contDiffOn n z hX hz)
  have hUs : ContDiffOn ℝ ∞ (fun r => spectralPhysicalValueMap (harmonicRadialState f g r))
      (Ioi 0) := hfs.prodMk hgs
  have hL2p : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (k + 1) (fun s => spectralPhysicalValueMap (harmonicRadialState f g s)) r).1‖ ^ 2)
      (Ioi 0) := by
    apply hL2f.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change r ^ 11 * ‖iteratedDeriv N f r‖ ^ 2 =
      r ^ 11 * ‖(iteratedDeriv (k + 1) (fun s => (f s, g s)) r).1‖ ^ 2
    rw [homogeneousPair_iteratedDeriv f g hfs hgs (k + 1) r hr, hkn]
  have hL2m : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (k + 1) (fun s => spectralPhysicalValueMap (harmonicRadialState f g s)) r).2‖ ^ 2)
      (Ioi 0) := by
    apply hL2g.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change r ^ 11 * ‖iteratedDeriv N g r‖ ^ 2 =
      r ^ 11 * ‖(iteratedDeriv (k + 1) (fun s => (f s, g s)) r).2‖ ^ 2
    rw [homogeneousPair_iteratedDeriv f g hfs hgs (k + 1) r hr, hkn]
  let C := homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))
  have hCeq : C = homogeneousLogRadialStiffness νp νm eta m
      (fun t => Complex.exp (ν * (t : ℂ)) * q t) := by
    dsimp only [C]
    congr 1
    exact funext hQlog
  have hCb := homogeneousLogRadialStiffness_bound νp νm eta m hm ν.re hνweight _
    (homogeneousPhysicalProfile_logJetBound ν q
      (radialExteriorCanonical_logJetBound ν (radialShootingM z) m
        (Real.log innerBoundaryRadius) hX (radialShootingM_ne_zero z)))
  obtain ⟨LC, hCs⟩ := hCb.smooth
  obtain ⟨LB, hBs⟩ := (((HasLogJetBound.const (10 : End)).mono (by norm_num : (0 : ℝ) ≤ 2)).add
    (HasLogJetBound.exponential 2 homogeneousLogFastDiagonal)).smooth
  let L := max (max LC LB) (Real.log R₀)
  have hB : ContDiffOn ℝ ∞ homogeneousLogRadialDamping (Ioi L) := by
    exact hBs.mono (Ioi_subset_Ioi ((le_max_right LC LB).trans (le_max_left _ _)))
  have hC : ContDiffOn ℝ ∞ C (Ioi L) := by
    rw [hCeq]
    exact hCs.mono (Ioi_subset_Ioi ((le_max_left LC LB).trans (le_max_left _ _)))
  have hrow := homogeneousCanonicalEulerRows_norm_lower ν νp νm eta (radialShootingM z)
    m k hm hνweight (Real.log innerBoundaryRadius) hX (radialShootingM_ne_zero z)
  rw [← hCeq] at hrow
  have hest := homogeneous_canonical_outgoing_log_estimates ν νp νm eta (radialShootingM z)
    m (Real.log innerBoundaryRadius) hX hsame (Yp lam) (Ym lam)
    (hYp.1 lam) (hYm.1 lam) (hYp.2.1 lam) (hYm.2.1 lam)
    (hYp.2.2.2 lam) (hYm.2.2.2 lam)
  let Fp := homogeneousPhysicalLogColumn νp νm (fun t => (Yp lam t).1.1)
    (fun t => (Yp lam t).2.1)
  let Fm := homogeneousPhysicalLogColumn νp νm (fun t => (Ym lam t).1.1)
    (fun t => (Ym lam t).2.1)
  have hvalp : (fun t => spectralPhysicalValueMap (Zp (Real.exp t))) = Fp := by
    funext t
    simp only [Zp, homogeneousPhysicalColumn_logValue, Real.log_exp, Fp]
  have hvalm : (fun t => spectralPhysicalValueMap (Zm (Real.exp t))) = Fm := by
    funext t
    simp only [Zm, homogeneousPhysicalColumn_logValue, Real.log_exp, Fm]
  dsimp only [Fp] at hvalp
  dsimp only [Fm] at hvalm
  have hrem := hest.1 (k + 1)
  rw [← hvalp, ← hvalm] at hrem
  obtain ⟨M, hM, hMb⟩ := hest.2
  have hscaled := homogeneousLogRobin_error_to_radial _ (homogeneousDiagonal νp νm) M hMb
  have herr : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in atTop,
      ‖spectralJetRobin (Zp r) (Zm r) - r⁻¹ • homogeneousDiagonal νp νm‖ ≤ M / r ^ 3 := by
    refine ⟨M, hM, ?_⟩
    filter_upwards [hscaled, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hp := homogeneousCircularValue_derivatives νp νm eta (q (Real.log r)) m
      (Yp lam) (Real.log r) (hYp.1 lam (Real.log r) (Real.log_nonneg hr1))
    have hm' := homogeneousCircularValue_derivatives νp νm eta (q (Real.log r)) m
      (Ym lam) (Real.log r) (hYm.1 lam (Real.log r) (Real.log_nonneg hr1))
    rw [spectralJetRobin, homogeneousPhysicalColumn_robin νp νm (Yp lam) (Ym lam)
      r hp.1 hp.2 hm'.1 hm'.2]
    exact hr
  have hbeta : -6 < (k : ℝ) - (11 + νp.re) := by
    have hh := fast_derivative_exponent (radialShootingA n) lam.re N
      (by unfold radialShootingA; positivity) hhalf hN
    have hkreal : (k : ℝ) + 1 = N := by exact_mod_cast hkn
    have hre : νp.re = -2 * radialShootingA n - 2 * lam.re := by
      change (ν - 2 * lam).re = _
      rw [Complex.sub_re, Complex.mul_re, hνre]
      norm_num
    rw [hre]
    linarith
  apply homogeneousPhysicalOutgoing_selection νp νm eta m k Q
    (harmonicRadialState f g) Zp Zm R₀ L ((1 / 2 : ℝ) ^ k / 2)
    hR₀ (le_max_right _ _) (by positivity) hsame hbeta.le
    (by have hk7 : (7 : ℝ) ≤ N := by exact_mod_cast hN
        have hkreal : (k : ℝ) + 1 = N := by exact_mod_cast hkn
        push_cast
        linarith) _ hZ hZp hZm hUs hbounded hL2p hL2m hB hC hrow hrem herr R h₀R
  exact (radialMatchedProfile_contDiffOn n z hX hz).continuousOn.mono
    (fun _ hr => hR₀.trans_le hr) |>.congr (fun r hr => hQeq r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value and first-derivative bounds for the constructed outgoing spectral columns. -/

open Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circular_expansion_bound (U : ℂ[X] × ℂ[X]) (j : ℕ)
    (v : CircularTailSpace) (Y : ℝ → E₄)
    (hY : ∀ t, 0 ≤ t → Y t=circularPolynomialJet U t+circularUnweight (2*(j : ℝ)) v t)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖Y t‖ ≤ ‖boundedCircularPolynomialJet U‖+‖v‖ := by
  have he : Real.exp (-(2*(j : ℝ))*t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  rw [hY t ht]
  calc
    _ ≤ ‖circularPolynomialJet U t‖+‖circularUnweight (2*(j : ℝ)) v t‖ := norm_add_le _ _
    _ ≤ ‖boundedCircularPolynomialJet U‖+Real.exp (-(2*(j : ℝ))*t)*‖v‖ := by
      apply add_le_add
      · rw [← boundedCircularPolynomialJet_eq U t ht]
        exact circularTailEvaluation_norm _ _
      · exact circularUnweight_norm _ _ _
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) he)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A fixed outgoing combination on the entire far tail -/

open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem outgoingTail_field_sub (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (Z W : V₄) :
    spectralPhysicalCircularField νp νm eta m q r (Z - W) =
      spectralPhysicalCircularField νp νm eta m q r Z -
        spectralPhysicalCircularField νp νm eta m q r W := by
  have h := show spectralPhysicalCircularField νp νm eta m q r (1 • Z + (-1 : ℂ) • W) =
      (1 : ℂ) • spectralPhysicalCircularField νp νm eta m q r Z +
        (-1 : ℂ) • spectralPhysicalCircularField νp νm eta m q r W by
    simp only [spectralPhysicalCircularField_regular, spectralRegularField_add,
      spectralRegularField_smul, one_smul]
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using h

theorem homogeneousPhysicalOutgoingPlane_forward
    (νp νm eta : ℂ) (m : ℕ) (Q : ℝ → ℂ) (Z Zp Zm : ℝ → V₄)
    (R r : ℝ) (hR : 0 < R) (hr : R ≤ r)
    (hQ : ContinuousOn Q (Icc R r))
    (hZ : ∀ t ∈ Icc R r, HasDerivAt Z
      (spectralPhysicalCircularField νp νm eta m (Q t) t (Z t)) t)
    (hZp : ∀ t ∈ Icc R r, HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q t) t (Zp t)) t)
    (hZm : ∀ t ∈ Icc R r, HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q t) t (Zm t)) t)
    (c : ℂ × ℂ) (hc : Z R = c.1 • Zp R + c.2 • Zm R) :
    Z r = c.1 • Zp r + c.2 • Zm r := by
  let D := fun t => Z t - (c.1 • Zp t + c.2 • Zm t)
  have hd (t : ℝ) (ht : t ∈ Icc R r) : HasDerivAt D
      (spectralPhysicalCircularField νp νm eta m (Q t) t (D t)) t := by
    apply ((hZ t ht).sub (((hZp t ht).const_smul c.1).add
      ((hZm t ht).const_smul c.2))).congr_deriv
    dsimp only [D]
    rw [outgoingTail_field_sub]
    simp only [spectralPhysicalCircularField_regular, spectralRegularField_add,
      spectralRegularField_smul]
  obtain ⟨C, hC⟩ := spectralPhysicalCircularField_bounded_on νp νm eta m Q R r hR hQ
  have hz : D R = 0 := by simp only [D, hc, sub_self]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hz
    (fun t ht => hC t ⟨ht.1, ht.2.le⟩ (D t)) r ⟨hr, le_rfl⟩
  exact sub_eq_zero.mp hzero

theorem homogeneous_matched_canonicalColumn_derivative
    (n : ℕ) (z : ProfileMatchingBall) (eta lam : ℂ) (c : ℂ × ℂ)
    (Y : ℂ → ℝ → V₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) c Y)
    (r : ℝ) (hr : innerBoundaryRadius < r) :
    let ν := radialShootingNu (n + radialInnerShootingThreshold) z
    HasDerivAt (spectralPhysicalPair (ν - 2 * lam) (star ν - 2 * lam) (Y lam))
      (spectralPhysicalCircularField (ν - 2 * lam) (star ν - 2 * lam) eta
        (n + radialInnerShootingThreshold) (radialMatchedProfile n z r) r
        (spectralPhysicalPair (ν - 2 * lam) (star ν - 2 * lam) (Y lam) r)) r := by
  intro ν
  have hr0 : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hm := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hν : ν = -1 / ((n + radialInnerShootingThreshold : ℕ) : ℂ) +
      2 * Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ) := by
    dsimp only [ν]
    unfold radialShootingNu radialShootingQ
    ring
  have h := spectralPhysicalPair_hasDerivAt ν lam eta (n + radialInnerShootingThreshold)
    (by omega) (fun t => (radialExteriorCanonical ν (n + radialInnerShootingThreshold)
      (radialShootingM z) (Real.log innerBoundaryRadius) t).1) (Y lam) r hr0
    (by rw [hν]; exact spectralPhysicalFactor_scale _ hm _ r hr0)
    (hY.1 lam (Real.log r) (Real.log_nonneg (by linarith [innerBoundaryRadius_bounds.1])))
  simpa only [radialMatchedProfile, ite_eq_right hr.not_ge,
    radialShootingExteriorProfile, radialPhysicalExterior] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalModeTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed outgoing representation starting at any chosen matching radius. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneous_matched_pair_canonical_tail_from
    (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (eta : ℂ) (N : ℕ) (hN : 7 ≤ N)
    (lam : ℂ) (hhalf : -(1 / 32 : ℝ) ≤ lam.re)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) eta lam f g)
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f r, g r)‖ ≤ M)
    (hL2f : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N f r‖ ^ 2) (Ioi 0))
    (hL2g : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N g r‖ ^ 2) (Ioi 0))
    (Yp Ym : ℂ → ℝ → V₄)
    (hYp : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1, 0) Yp)
    (hYm : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0, 1) Ym)
    (R : ℝ) (hR : innerBoundaryRadius<R)
 :
    ∃ c : ℂ × ℂ, ∀ r, R ≤ r →
      harmonicRadialState f g r =
        c.1 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
          (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) r +
        c.2 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
          (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) r := by
  let R₀ := R
  have hi : innerBoundaryRadius < R₀ := hR
  have hR₀ : 0 < R₀ := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hi
  obtain ⟨c, hc⟩ := homogeneous_matched_pair_canonical_span n z hX hz eta N hN lam hhalf
    f g hf hg he hbounded hL2f hL2g Yp Ym hYp hYm R₀ hi
  refine ⟨c, ?_⟩
  intro r hr
  let ν := radialShootingNu (n + radialInnerShootingThreshold) z
  have hν : -2 * (radialShootingA n : ℂ) +
      2 * Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ) = ν :=
    (radialShootingNu_physical n z).symm
  have hνm : -2 * (radialShootingA n : ℂ) -
      2 * Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ) = star ν := by
    rw [← hν]
    simp only [star_add, star_mul, star_neg, star_ofNat, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  apply homogeneousPhysicalOutgoingPlane_forward (ν - 2 * lam) (star ν - 2 * lam) eta
    (n + radialInnerShootingThreshold) (radialMatchedProfile n z)
    (harmonicRadialState f g) _ _ R₀ r hR₀ hr
  · exact (radialMatchedProfile_contDiffOn n z hX hz).continuousOn.mono
      (fun _ ht => hR₀.trans_le ht.1)
  · intro t ht
    simpa only [hν, hνm] using harmonicRadialState_hasDerivAt (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) f g eta lam hf hg he t (hR₀.trans_le ht.1)
  · exact fun t ht => homogeneous_matched_canonicalColumn_derivative n z eta lam (1, 0)
      Yp hYp t (hi.trans_le ht.1)
  · exact fun t ht => homogeneous_matched_canonicalColumn_derivative n z eta lam (0, 1)
      Ym hYm t (hi.trans_le ht.1)
  · exact hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSymmetryIndependence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonvanishing of the time mode and independence of the two radial symmetries. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingA_positive (n : ℕ) (z : ProfileMatchingBall) :
    0 < radialShootingA n := by
  unfold radialShootingA
  exact one_div_pos.mpr (mul_pos (by norm_num)
    (Nat.cast_pos.mpr (radialShootingInner_power_pos n (profileMatchingParameter z))))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCorrectionParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiating the actual outgoing correction in its weighted Banach
space. This retains the source term needed for generalized eigenvectors. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

local instance instIsBoundedSMulComplexContinuousLinearMapIdCircularTailSpace_1 : IsBoundedSMul ℂ (CircularTailSpace →L[ℂ] CircularTailSpace) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := CircularTailSpace →L[ℂ] CircularTailSpace))

theorem circularFieldParameterSlope_evaluation (νp νm η : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ) (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (circularFieldParameterSlope νp νm η m hm q z v) t =
      ((0, 4 * (circularTailEvaluation v t).1.2 +
        (4 * (νp - 2 * z) + 20) * (circularTailEvaluation v t).1.1),
       (0, 4 * (circularTailEvaluation v t).2.2 +
        (4 * (νm - 2 * z) + 20) * (circularTailEvaluation v t).2.1)) := by
  change (1 / 2 : ℂ) •
      (circularBoundedField (νp - 2) (νm - 2) η m (q t) (circularTailEvaluation v t) -
       circularBoundedField (νp + 2) (νm + 2) η m (q t) (circularTailEvaluation v t)) +
    z • (circularBoundedField (νp - 2) (νm - 2) η m (q t) (circularTailEvaluation v t) +
      circularBoundedField (νp + 2) (νm + 2) η m (q t) (circularTailEvaluation v t) -
      (2 : ℂ) • circularBoundedField νp νm η m (q t) (circularTailEvaluation v t)) = _
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularBoundedField, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

theorem circularFieldOperator_hasParameterDerivAt (νp νm η : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ) :
    HasDerivAt (fun lam => circularFieldOperator (νp - 2 * lam) (νm - 2 * lam) η m hm q)
      (circularFieldParameterSlope νp νm η m hm q z) z := by
  simp_rw [circularFieldOperator_shift_eq]
  have h1 := (hasDerivAt_id z).div_const (2 : ℂ)
  have h2 : HasDerivAt (fun lam : ℂ => lam ^ 2 / 2) z z := by
    apply (((hasDerivAt_id z).pow 2).div_const (2 : ℂ)).congr_deriv
    simp only [id_eq]
    ring
  have hh := ((hasDerivAt_const z (circularFieldOperator νp νm η m hm q)).add
    (h1.smul_const (circularFieldOperator (νp - 2) (νm - 2) η m hm q -
      circularFieldOperator (νp + 2) (νm + 2) η m hm q))).add
    (h2.smul_const (circularFieldOperator (νp - 2) (νm - 2) η m hm q +
      circularFieldOperator (νp + 2) (νm + 2) η m hm q -
      (2 : ℂ) • circularFieldOperator νp νm η m hm q))
  simp only [zero_add, id_eq, one_div] at hh
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [circularFieldParameterSlope, one_div]

theorem circularResolvedCorrection_parameter_equation (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r
    deriv v z = circularTailCLM κ hκ
      (circularFieldOperator (νp - 2 * z) (νm - 2 * z) η m hm q (deriv v z) +
        circularFieldParameterSlope νp νm η m hm q z (v z) + deriv r z) := by
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  have hv : HasDerivAt v (deriv v z) z :=
    (circularResolvedCorrection_analyticAt κ hκ νp νm η m hm q r z hr hgap).differentiableAt.hasDerivAt
  have hf := ((circularFieldOperator_hasParameterDerivAt νp νm η m hm q z).clm_apply hv).add
    hr.differentiableAt.hasDerivAt
  have hk := (circularTailCLM κ hκ).hasFDerivAt.comp_hasDerivAt z hf
  have hg : Continuous (fun lam : ℂ => circularFieldBound (νp - 2 * lam)
      (νm - 2 * lam) η m ‖q‖) := by unfold circularFieldBound; fun_prop
  have he : v =ᶠ[𝓝 z] fun lam => circularTailCLM κ hκ
      (circularFieldOperator (νp - 2 * lam) (νm - 2 * lam) η m hm q (v lam) + r lam) := by
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hgap)] with lam hlam
    exact circularCorrectionResolvent_solve κ hκ νp νm η m hm q lam hlam (r lam)
  have hd := hv.unique (hk.congr_of_eventuallyEq he)
  change deriv v z = circularTailCLM κ hκ
    (circularFieldOperator (νp - 2 * z) (νm - 2 * z) η m hm q (deriv v z) +
      circularFieldParameterSlope νp νm η m hm q z (v z) + deriv r z)
  calc
    deriv v z = circularTailCLM κ hκ
        (circularFieldParameterSlope νp νm η m hm q z (v z) +
          circularFieldOperator (νp - 2 * z) (νm - 2 * z) η m hm q (deriv v z) +
          deriv r z) := by convert! hd using 1
    _ = _ := by congr 1; abel

theorem circularResolvedCorrection_parameter_time_equation (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ) (t : ℝ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r
    let dv := deriv v z
    HasDerivAt (circularTailEvaluation dv)
      (κ • circularTailEvaluation dv t + circularLeadingField t (circularTailEvaluation dv t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t) (circularTailEvaluation dv t) +
        circularTailEvaluation (circularFieldParameterSlope νp νm η m hm q z (v z) +
          deriv r z) t) t := by
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  let dv := deriv v z
  let B := circularFieldOperator (νp - 2 * z) (νm - 2 * z) η m hm q
  let f := circularFieldParameterSlope νp νm η m hm q z (v z) + deriv r z
  have he : circularTail κ hκ (B dv + f) = dv := by
    have hh := circularResolvedCorrection_parameter_equation κ hκ νp νm η m hm q r z hr hgap
    simp only [add_assoc] at hh
    convert! hh.symm using 1
    all_goals try with_reducible_and_instances rfl
  have hd := circularTail_hasDerivAt κ hκ (B dv + f) t
  dsimp only at hd
  rw [he] at hd
  apply hd.congr_deriv
  have hB := circularFieldOperator_evaluation (νp - 2 * z) (νm - 2 * z) η m hm q dv t
  change circularTailEvaluation (B dv) t = _ at hB
  rw [← hB]
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [v, dv, f, circularTailEvaluation, circularLeadingField, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, BoundedContinuousFunction.add_apply]
    abel

theorem circularUnweight_hasParameterDerivAt (κ t : ℝ)
    (v : ℂ → CircularTailSpace) (dv : CircularTailSpace) (z : ℂ)
    (hv : HasDerivAt v dv z) :
    HasDerivAt (fun lam => circularUnweight κ (v lam) t) (circularUnweight κ dv t) z := by
  have he := (circularTailEvaluationCLM t).hasFDerivAt.comp_hasDerivAt z hv
  have hh := he.const_smul (Real.exp (-κ * t) : ℂ)
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl

theorem circularResolvedCorrection_parameter_unweight_equation (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ) (t : ℝ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r
    let dv := deriv v z
    HasDerivAt (circularUnweight κ dv)
      (circularLeadingField t (circularUnweight κ dv t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t) (circularUnweight κ dv t) +
        Real.exp (-κ * t) • circularTailEvaluation
          (circularFieldParameterSlope νp νm η m hm q z (v z) + deriv r z) t) t := by
  exact circularUnweight_hasDerivAt κ t (νp - 2 * z) (νm - 2 * z) η m (q t) _ _
    (circularResolvedCorrection_parameter_time_equation κ hκ νp νm η m hm q r z hr hgap t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPointFieldParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pointwise parameter derivative of the normalized spectral equation. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPointFieldCLM_hasParameterDerivAt (νp νm η : ℂ) (m : ℕ)
    (q z : ℂ) :
    HasDerivAt (fun lam => circularPointFieldCLM (νp - 2 * lam) (νm - 2 * lam) η m q)
      (circularPointSlopeCLM νp νm z) z := by
  have he (lam : ℂ) :
      circularPointFieldCLM (νp - 2 * lam) (νm - 2 * lam) η m q =
        circularPointFieldCLM νp νm η m q +
          (lam / 2) • (circularPointFieldCLM (νp - 2) (νm - 2) η m q -
            circularPointFieldCLM (νp + 2) (νm + 2) η m q) +
          (lam ^ 2 / 2) • (circularPointFieldCLM (νp - 2) (νm - 2) η m q +
            circularPointFieldCLM (νp + 2) (νm + 2) η m q -
            (2 : ℂ) • circularPointFieldCLM νp νm η m q) := by
    apply ContinuousLinearMap.ext
    intro v
    exact circularBoundedField_shift_eq νp νm η lam m q v
  simp_rw [he]
  have h1 := (hasDerivAt_id z).div_const (2 : ℂ)
  have h2 : HasDerivAt (fun lam : ℂ => lam ^ 2 / 2) z z := by
    apply (((hasDerivAt_id z).pow 2).div_const (2 : ℂ)).congr_deriv
    simp only [id_eq]
    ring
  have hh := ((hasDerivAt_const z (circularPointFieldCLM νp νm η m q)).add
    (h1.smul_const (circularPointFieldCLM (νp - 2) (νm - 2) η m q -
      circularPointFieldCLM (νp + 2) (νm + 2) η m q))).add
    (h2.smul_const (circularPointFieldCLM (νp - 2) (νm - 2) η m q +
      circularPointFieldCLM (νp + 2) (νm + 2) η m q -
      (2 : ℂ) • circularPointFieldCLM νp νm η m q))
  apply hh.congr_deriv
  apply ContinuousLinearMap.ext
  intro v
  change (0 : E₄) + (1 / 2 : ℂ) •
      (circularBoundedField (νp - 2) (νm - 2) η m q v -
        circularBoundedField (νp + 2) (νm + 2) η m q v) +
      z • (circularBoundedField (νp - 2) (νm - 2) η m q v +
        circularBoundedField (νp + 2) (νm + 2) η m q v -
        (2 : ℂ) • circularBoundedField νp νm η m q v) =
      ((0, 4 * v.1.2 + (4 * (νp - 2 * z) + 20) * v.1.1),
       (0, 4 * v.2.2 + (4 * (νm - 2 * z) + 20) * v.2.1))
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularBoundedField, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

theorem circularPointField_hasParameterDerivAt (νp νm η : ℂ) (m : ℕ)
    (q z : ℂ) (v : ℂ → E₄) (dv : E₄) (hv : HasDerivAt v dv z) :
    HasDerivAt (fun lam => circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η m q (v lam))
      (circularBoundedField (νp - 2 * z) (νm - 2 * z) η m q dv +
        circularPointSlopeCLM νp νm z (v z)) z := by
  have hh := (circularPointFieldCLM_hasParameterDerivAt νp νm η m q z).clm_apply hv
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  exact add_comm _ _

theorem circularPointLeading_hasParameterDerivAt (t : ℝ) (v : ℂ → E₄)
    (dv : E₄) (z : ℂ) (hv : HasDerivAt v dv z) :
    HasDerivAt (fun lam => circularLeadingField t (v lam)) (circularLeadingField t dv) z := by
  exact (circularPointLeadingCLM t).hasFDerivAt.comp_hasDerivAt z hv

theorem circularPointSlope_tail (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (z : ℂ) (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (circularFieldParameterSlope νp νm η m hm q z v) t =
      circularPointSlopeCLM νp νm z (circularTailEvaluation v t) :=
  circularFieldParameterSlope_evaluation νp νm η m hm q z v t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coefficientwise parameter derivatives of the finite outgoing expansions. -/

open Polynomial
namespace DefocusingNLS

theorem polynomialParameterDerivative_coeff (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ) (k : ℕ) :
    (polynomialParameterDerivative P d z).coeff k =
      if k < d + 1 then deriv (fun lam => (P lam).coeff k) z else 0 := by
  simp [polynomialParameterDerivative, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]

theorem polynomial_eval_hasParameterDerivAt (P : ℂ → ℂ[X]) (d : ℕ) (z x : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    HasDerivAt (fun lam => (P lam).eval x) (polynomialParameterDerivative P d z |>.eval x) z := by
  have he : (fun lam => (P lam).eval x) =
      fun lam => ∑ k ∈ Finset.range (d + 1), (P lam).coeff k * x ^ k := by
    funext lam
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hd lam)) x
  rw [he]
  have hh := HasDerivAt.fun_sum (u := Finset.range (d + 1))
    (fun k _ => (hP k).differentiableAt.hasDerivAt.mul_const (x ^ k))
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [polynomialParameterDerivative, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem polynomialParameterDerivative_euler (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    polynomialParameterDerivative (fun lam => radialPolynomialEuler (P lam)) d z =
      radialPolynomialEuler (polynomialParameterDerivative P d z) := by
  ext k
  rw [polynomialParameterDerivative_coeff, radialPolynomialEuler_coeff,
    polynomialParameterDerivative_coeff]
  by_cases hk : k < d + 1
  · simp only [hk, ite_true, if_true]
    simp_rw [radialPolynomialEuler_coeff]
    exact ((hP k).differentiableAt.hasDerivAt.const_mul _).deriv
  · simp only [hk, ite_false, if_false, mul_zero]

theorem circularPolynomialJet_hasParameterDerivAt (P Q : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hPd : ∀ lam, (P lam).natDegree ≤ d) (hQd : ∀ lam, (Q lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z)
    (hQ : ∀ k, AnalyticAt ℂ (fun lam => (Q lam).coeff k) z) (t : ℝ) :
    HasDerivAt (fun lam => circularPolynomialJet (P lam, Q lam) t)
      (circularPolynomialJet (polynomialParameterDerivative P d z,
        polynomialParameterDerivative Q d z) t) z := by
  have hEd (A : ℂ[X]) (hA : A.natDegree ≤ d) : (radialPolynomialEuler A).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [radialPolynomialEuler_coeff, coeff_eq_zero_of_natDegree_lt (hA.trans_lt hk), mul_zero]
  have hPe (k : ℕ) : AnalyticAt ℂ (fun lam => (radialPolynomialEuler (P lam)).coeff k) z := by
    simp only [radialPolynomialEuler_coeff]
    exact analyticAt_const.mul (hP k)
  have hQe (k : ℕ) : AnalyticAt ℂ (fun lam => (radialPolynomialEuler (Q lam)).coeff k) z := by
    simp only [radialPolynomialEuler_coeff]
    exact analyticAt_const.mul (hQ k)
  have hp := polynomial_eval_hasParameterDerivAt P d z (Real.exp (-2 * t)) hPd hP
  have hq := polynomial_eval_hasParameterDerivAt Q d z (Real.exp (-2 * t)) hQd hQ
  have hpe := polynomial_eval_hasParameterDerivAt (fun lam => radialPolynomialEuler (P lam))
    d z (Real.exp (-2 * t)) (fun lam => hEd _ (hPd lam)) hPe
  have hqe := polynomial_eval_hasParameterDerivAt (fun lam => radialPolynomialEuler (Q lam))
    d z (Real.exp (-2 * t)) (fun lam => hEd _ (hQd lam)) hQe
  rw [polynomialParameterDerivative_euler P d z hP] at hpe
  rw [polynomialParameterDerivative_euler Q d z hQ] at hqe
  exact (hp.prodMk hpe).prodMk (hq.prodMk hqe)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialMixedDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Mixed derivatives of the finite outgoing expansion commute by the finite
coefficient formula, before adding the weighted correction. -/

open Polynomial
namespace DefocusingNLS

theorem circularPolynomialJet_time_hasDerivAt (P Q : ℂ[X]) (t : ℝ) :
    HasDerivAt (circularPolynomialJet (P, Q))
      (circularPolynomialJet (radialPolynomialEuler P, radialPolynomialEuler Q) t) t :=
  ((radialExteriorPolynomialFunction_hasDerivAt P t).prodMk
    (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler P) t)).prodMk
    ((radialExteriorPolynomialFunction_hasDerivAt Q t).prodMk
      (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler Q) t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingParameterBalance
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The differentiated polynomial and correction sources cancel in the actual
outgoing construction. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularPolynomial_source_balance (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (q : ℂ) (κ t : ℝ)
    (r : CircularTailSpace)
    (hr : circularUnweight κ r t =
      (circularBoundedField νp νm η m q (circularPolynomialJet U t) -
        circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
          (circularPolynomialJet U t)) - circularPolynomialResidualJet νp νm η m P U t) :
    circularUnweight κ r t +
        circularPolynomialJet (radialPolynomialEuler U.1, radialPolynomialEuler U.2) t =
      circularLeadingField t (circularPolynomialJet U t) +
        circularBoundedField νp νm η m q (circularPolynomialJet U t) := by
  have hd := (circularPolynomialJet_time_hasDerivAt U.1 U.2 t).unique
    (circularPolynomialJet_hasDerivAt νp νm η m P U t)
  rw [hr, hd]
  abel

theorem circularPolynomial_source_parameter_balance (νp νm η : ℂ) (m : ℕ)
    (q z : ℂ) (κ t : ℝ) (P Q : ℂ → ℂ[X]) (d : ℕ)
    (hPd : ∀ lam, (P lam).natDegree ≤ d) (hQd : ∀ lam, (Q lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z)
    (hQ : ∀ k, AnalyticAt ℂ (fun lam => (Q lam).coeff k) z)
    (r : ℂ → CircularTailSpace) (hr : AnalyticAt ℂ r z)
    (hsource : ∀ lam, circularUnweight κ (r lam) t +
        circularPolynomialJet (radialPolynomialEuler (P lam), radialPolynomialEuler (Q lam)) t =
      circularLeadingField t (circularPolynomialJet (P lam, Q lam) t) +
        circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η m q
          (circularPolynomialJet (P lam, Q lam) t)) :
    let D := (polynomialParameterDerivative P d z, polynomialParameterDerivative Q d z)
    circularUnweight κ (deriv r z) t +
        circularPolynomialJet (radialPolynomialEuler D.1, radialPolynomialEuler D.2) t =
      circularLeadingField t (circularPolynomialJet D t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m q (circularPolynomialJet D t) +
        circularPointSlopeCLM νp νm z (circularPolynomialJet (P z, Q z) t) := by
  let D := (polynomialParameterDerivative P d z, polynomialParameterDerivative Q d z)
  have hEd (A : ℂ[X]) (hA : A.natDegree ≤ d) : (radialPolynomialEuler A).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [radialPolynomialEuler_coeff, coeff_eq_zero_of_natDegree_lt (hA.trans_lt hk), mul_zero]
  have hPe (k : ℕ) : AnalyticAt ℂ (fun lam => (radialPolynomialEuler (P lam)).coeff k) z := by
    simp only [radialPolynomialEuler_coeff]
    exact analyticAt_const.mul (hP k)
  have hQe (k : ℕ) : AnalyticAt ℂ (fun lam => (radialPolynomialEuler (Q lam)).coeff k) z := by
    simp only [radialPolynomialEuler_coeff]
    exact analyticAt_const.mul (hQ k)
  have hu := circularPolynomialJet_hasParameterDerivAt P Q d z hPd hQd hP hQ t
  have he := circularPolynomialJet_hasParameterDerivAt
    (fun lam => radialPolynomialEuler (P lam)) (fun lam => radialPolynomialEuler (Q lam))
    d z (fun lam => hEd _ (hPd lam)) (fun lam => hEd _ (hQd lam)) hPe hQe t
  rw [polynomialParameterDerivative_euler P d z hP, polynomialParameterDerivative_euler Q d z hQ] at he
  have hl := (circularUnweight_hasParameterDerivAt κ t r (deriv r z) z
    hr.differentiableAt.hasDerivAt).add he
  have hright := (circularPointLeading_hasParameterDerivAt t _ _ z hu).add
    (circularPointField_hasParameterDerivAt νp νm η m q z _ _ hu)
  have hleft := hl.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun lam => (hsource lam).symm))
  have hh := hleft.unique hright
  change circularUnweight κ (deriv r z) t +
        circularPolynomialJet (radialPolynomialEuler D.1, radialPolynomialEuler D.2) t = _
  simpa only [add_assoc] using hh

theorem circularCorrection_parameter_source (κ : ℝ) (νp νm η : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ) (v r : CircularTailSpace) (t : ℝ) :
    Real.exp (-κ * t) • circularTailEvaluation
        (circularFieldParameterSlope νp νm η m hm q z v + r) t =
      circularPointSlopeCLM νp νm z (circularUnweight κ v t) + circularUnweight κ r t := by
  change Real.exp (-κ * t) •
      (circularTailEvaluation (circularFieldParameterSlope νp νm η m hm q z v) t +
        circularTailEvaluation r t) = _
  rw [smul_add, circularPointSlope_tail]
  change Real.exp (-κ * t) • circularPointSlopeCLM νp νm z (circularTailEvaluation v t) +
      circularUnweight κ r t =
    circularPointSlopeCLM νp νm z (Real.exp (-κ * t) • circularTailEvaluation v t) +
      circularUnweight κ r t
  exact congrArg (fun w => w + circularUnweight κ r t)
    (((circularPointSlopeCLM νp νm z).restrictScalars ℝ).map_smul
      (Real.exp (-κ * t)) (circularTailEvaluation v t)).symm

theorem circularOutgoing_parameter_equation (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (P Q : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hPd : ∀ lam, (P lam).natDegree ≤ d) (hQd : ∀ lam, (Q lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z)
    (hQ : ∀ k, AnalyticAt ℂ (fun lam => (Q lam).coeff k) z)
    (r : ℂ → CircularTailSpace) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ)
    (t : ℝ)
    (hsource : ∀ lam, circularUnweight κ (r lam) t +
        circularPolynomialJet (radialPolynomialEuler (P lam), radialPolynomialEuler (Q lam)) t =
      circularLeadingField t (circularPolynomialJet (P lam, Q lam) t) +
        circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η m (q t)
          (circularPolynomialJet (P lam, Q lam) t)) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r
    let D := (polynomialParameterDerivative P d z, polynomialParameterDerivative Q d z)
    let dY := fun s => circularPolynomialJet D s + circularUnweight κ (deriv v z) s
    let Y := circularPolynomialJet (P z, Q z) t + circularUnweight κ (v z) t
    HasDerivAt dY
      (circularLeadingField t (dY t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t) (dY t) +
        circularPointSlopeCLM νp νm z Y) t := by
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  let D := (polynomialParameterDerivative P d z, polynomialParameterDerivative Q d z)
  have hb := circularPolynomial_source_parameter_balance νp νm η m (q t) z κ t
    P Q d hPd hQd hP hQ r hr hsource
  have hc := circularResolvedCorrection_parameter_unweight_equation κ hκ
    νp νm η m hm q r z hr hgap t
  dsimp only at hc
  rw [circularCorrection_parameter_source] at hc
  have hp := circularPolynomialJet_time_hasDerivAt D.1 D.2 t
  apply (hp.add hc).congr_deriv
  dsimp only
  rw [circularLeadingField_add, circularBoundedField_add, map_add]
  change circularPolynomialJet (radialPolynomialEuler D.1, radialPolynomialEuler D.2) t +
      (circularLeadingField t (circularUnweight κ (deriv v z) t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t)
          (circularUnweight κ (deriv v z) t) +
        (circularPointSlopeCLM νp νm z (circularUnweight κ (v z) t) +
          circularUnweight κ (deriv r z) t)) = _
  calc
    _ = (circularUnweight κ (deriv r z) t +
        circularPolynomialJet (radialPolynomialEuler D.1, radialPolynomialEuler D.2) t) +
        (circularLeadingField t (circularUnweight κ (deriv v z) t) +
          circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t)
            (circularUnweight κ (deriv v z) t) +
          circularPointSlopeCLM νp νm z (circularUnweight κ (v z) t)) := by abel
    _ = _ := by rw [hb]; abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDifferentiatedOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing construction solves the differentiated spectral
equation on its open contraction region. -/

open Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_differentiated_circular_outgoing (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (hj : 0 < j)
    (q e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t - radialExteriorPolynomialFunction P t =
      (Real.exp (-(2 * (j : ℝ)) * t) : ℂ) * e t) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ z, circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < 2 * (j : ℝ) →
        ∀ t, AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      (∀ lam, circularFieldBound (νp - 2 * lam) (νm - 2 * lam) η m ‖q‖ < 2 * (j : ℝ) →
        ∀ t, 0 ≤ t → HasDerivAt (Y lam)
          (circularLeadingField t (Y lam t) +
            circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η m (q t) (Y lam t)) t) ∧
      (∀ lam, Tendsto (Y lam) atTop (nhds ((c.1, 0), (c.2, 0)))) ∧
      (∀ lam, ∃ v : CircularTailSpace, ∀ t,
        Y lam t = circularPolynomialJet
          (spectralOutgoingPolynomial (νp - 2 * lam) (νm - 2 * lam) η m P c j) t +
          circularUnweight (2 * (j : ℝ)) v t) ∧
      (∀ z, circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < 2 * (j : ℝ) →
        ∀ t, 0 ≤ t → HasDerivAt (fun s => deriv (fun lam => Y lam s) z)
          (circularLeadingField t (deriv (fun lam => Y lam t) z) +
            circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t)
              (deriv (fun lam => Y lam t) z) + circularPointSlopeCLM νp νm z (Y z t)) t) := by
  let κ : ℝ := 2 * (j : ℝ)
  have hκ : 0 < κ := by dsimp [κ] <;> positivity
  obtain ⟨A, B, hAB⟩ := exists_bounded_normalized_coefficients m κ q (boundedRadialPolynomial P) e (by
    intro t ht
    simpa only [boundedRadialPolynomial_nonneg P t ht] using hqe t ht)
  let r := spectralAnalyticTailData νp νm η m P c j A B
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  let U := fun lam => spectralOutgoingPolynomial (νp - 2 * lam) (νm - 2 * lam) η m P c j
  let Y := fun lam t => circularPolynomialJet (U lam) t + circularUnweight κ (v lam) t
  have hr (z : ℂ) : AnalyticAt ℂ r z := spectralAnalyticTailData_analyticAt νp νm η m P c j A B z
  have hcoef (z : ℂ) (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic
    (fun lam => νp - 2 * lam) (fun lam => νm - 2 * lam) η m P c z
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) j k
  have hdeg (lam : ℂ) := spectralOutgoingPolynomial_degree
    (νp - 2 * lam) (νm - 2 * lam) η m P c j
  have hpoly (z : ℂ) (t : ℝ) := circularPolynomialJet_hasParameterDerivAt
    (fun lam => (U lam).1) (fun lam => (U lam).2) j z
    (fun lam => (hdeg lam).1) (fun lam => (hdeg lam).2)
    (fun k => (hcoef z k).1) (fun k => (hcoef z k).2) t
  have hvan (z : ℂ) (hz : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ) :
      AnalyticAt ℂ v z := circularResolvedCorrection_analyticAt κ hκ νp νm η m hm q r z (hr z) hz
  refine ⟨Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz t
    have hp : AnalyticAt ℂ (fun lam : ℂ => νp - 2 * lam) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hm' : AnalyticAt ℂ (fun lam : ℂ => νm - 2 * lam) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact (spectralPolynomialJet_analyticAt _ _ η m P c j z t hp hm').add
      (circularUnweight_analyticAt κ t v z (hvan z hz))
  · intro lam hlam t ht
    apply circularPolynomial_corrected (νp - 2 * lam) (νm - 2 * lam) η m P (U lam)
      (circularUnweight κ (v lam)) (q t) t
    have hd := circularResolvedCorrection_hasDerivAt κ hκ νp νm η m hm q r lam hlam t
    have hu := circularUnweight_hasDerivAt κ t (νp - 2 * lam) (νm - 2 * lam) η m (q t)
      (v lam) (circularTailEvaluation (r lam) t) hd
    have he := spectralAnalyticTailData_normalized νp νm η m P c j A B q hAB lam t ht
    change Real.exp (-κ * t) • circularTailEvaluation (r lam) t = _ at he
    simpa only [he, add_sub_assoc] using hu
  · intro lam
    have hc := spectralOutgoingPolynomial_constant (νp - 2 * lam) (νm - 2 * lam) η m P c j
    have he := (circularPolynomialJet_tendsto (U lam)).add (circularUnweight_tendsto κ hκ (v lam))
    simpa only [U, hc.1, hc.2, add_zero] using he
  · intro lam
    exact ⟨v lam, fun _ => rfl⟩
  · intro z hz t ht
    have heq : (fun s => deriv (fun lam => Y lam s) z) =
        fun s => circularPolynomialJet
          (polynomialParameterDerivative (fun lam => (U lam).1) j z,
            polynomialParameterDerivative (fun lam => (U lam).2) j z) s +
          circularUnweight κ (deriv v z) s := by
      funext s
      exact ((hpoly z s).add (circularUnweight_hasParameterDerivAt κ s v (deriv v z) z
        (hvan z hz).differentiableAt.hasDerivAt)).deriv
    have hs (lam : ℂ) := circularPolynomial_source_balance (νp - 2 * lam) (νm - 2 * lam)
      η m P (U lam) (q t) κ t (r lam)
      (spectralAnalyticTailData_normalized νp νm η m P c j A B q hAB lam t ht)
    have hd := circularOutgoing_parameter_equation κ hκ νp νm η m hm q
      (fun lam => (U lam).1) (fun lam => (U lam).2) j z
      (fun lam => (hdeg lam).1) (fun lam => (hdeg lam).2)
      (fun k => (hcoef z k).1) (fun k => (hcoef z k).2) r (hr z) hz t hs
    simp only [heq, congrFun heq t]
    simpa only [Y] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalParameterEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical all-orders column inherits the differentiated equation from
the local weighted-resolvent construction, by outgoing uniqueness. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_circular_parameter_equation (ν η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => deriv (fun lam => Y lam s) z)
      (circularLeadingField t (deriv (fun lam => Y lam t) z) +
        circularBoundedField (ν - 2 * z) (star ν - 2 * z) η n
          (radialExteriorCanonical ν n b L t).1 (deriv (fun lam => Y lam t) z) +
        circularPointSlopeCLM ν (star ν) z (Y z t)) t := by
  obtain ⟨q, hq, hP⟩ := canonical_circular_expansion_data ν b n L hX hb
  let C := circularFieldBound (ν - 2 * z) (star ν - 2 * z) η n ‖q‖
  have hC : 0 ≤ C := circularFieldBound_nonneg _ _ _ _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (C + 1)
  obtain ⟨j, hNj, e, he⟩ := hP N
  have hNj' : (N : ℝ) ≤ j := by exact_mod_cast hNj
  have hj : 0 < j := by
    have hj' : (0 : ℝ) < j := by linarith
    exact_mod_cast hj'
  have hgap : C < 2 * (j : ℝ) := by linarith
  obtain ⟨W, _hWa, hWd, _hWlim, hWe, hWp⟩ := exists_differentiated_circular_outgoing
    ν (star ν) η n hn (radialExteriorExpansion ν n b j) c j hj q e he
  have hcont : Continuous (fun lam : ℂ =>
      circularFieldBound (ν - 2 * lam) (star ν - 2 * lam) η n ‖q‖) := by
    unfold circularFieldBound
    fun_prop
  have hnear : ∀ᶠ lam in 𝓝 z,
      circularFieldBound (ν - 2 * lam) (star ν - 2 * lam) η n ‖q‖ < 2 * (j : ℝ) :=
    hcont.continuousAt.eventually (gt_mem_nhds hgap)
  have hsame (s : ℝ) (hs : 0 ≤ s) :
      (fun lam => Y lam s) =ᶠ[𝓝 z] (fun lam => W lam s) := by
    filter_upwards [hnear] with lam hlam
    obtain ⟨k, hjk, w, hw⟩ := hY.2.2.2 lam j
    obtain ⟨v, hv⟩ := hWe lam
    have heq := circular_outgoing_orders_unique ν (ν - 2 * lam) (star ν - 2 * lam)
      η b n hn c j k hjk v w ‖q‖ 0 q (W lam) (Y lam)
      (fun r _ => q.norm_coe_le_norm r) (hWd lam hlam)
      (fun r hr => by simpa only [hq r hr] using hY.1 lam r hr)
      (fun r _ => hv r) hw hlam
    exact (heq s (by simpa only [max_self] using hs)).symm
  have hderiv (s : ℝ) (hs : 0 ≤ s) :
      deriv (fun lam => Y lam s) z = deriv (fun lam => W lam s) z :=
    (hsame s hs).deriv_eq
  have htime : (fun s => deriv (fun lam => Y lam s) z) =ᶠ[𝓝 t]
      (fun s => deriv (fun lam => W lam s) z) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact hderiv s hs.le
  have hd := (hWp z hgap t ht.le).congr_of_eventuallyEq htime
  apply hd.congr_deriv
  rw [hderiv t ht.le, (hsame t ht.le).eq_of_nhds, ← hq t ht.le]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterShear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the parameter derivative of the radial power converts the
normalized source to the physical Jordan source. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularParameterShear_hasDerivAt (νp νm η : ℂ) (m : ℕ) (q : ℂ)
    (Y D : ℝ → E₄) (t : ℝ)
    (hY : HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm η m q (Y t)) t)
    (hD : HasDerivAt D (circularLeadingField t (D t) +
      circularBoundedField νp νm η m q (D t) + circularPointSlopeCLM νp νm 0 (Y t)) t) :
    HasDerivAt (fun s => circularParameterShear s (Y s) (D s))
      (circularLeadingField t (circularParameterShear t (Y t) (D t)) +
        circularBoundedField νp νm η m q (circularParameterShear t (Y t) (D t)) +
        ((0, -Complex.I * (Real.exp (2 * t) : ℂ) * (Y t).1.1),
         (0, Complex.I * (Real.exp (2 * t) : ℂ) * (Y t).2.1))) t := by
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hm := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hp0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  have hm0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hm
  have he := ((hasDerivAt_const t (0 : ℂ)).prodMk (hp0.const_mul 2)).prodMk
    ((hasDerivAt_const t (0 : ℂ)).prodMk (hm0.const_mul 2))
  have hs := (hasDerivAt_id t).ofReal_comp.const_mul (2 : ℂ)
  have hd := (hD.sub (hs.smul hY)).sub he
  apply hd.congr_deriv
  simp only [id_eq, Complex.ofReal_one, mul_one, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  change (circularLeadingField t (D t) + circularBoundedField νp νm η m q (D t) +
      circularPointSlopeCLM νp νm 0 (Y t)) -
      ((2 * (t : ℂ)) •
        (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)) + (2 : ℂ) • Y t) -
      ((0, 2 * (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)).1.1),
       (0, 2 * (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)).2.1)) = _
  change (circularLeadingField t (D t) + circularBoundedField νp νm η m q (D t) +
      ((0, 4 * (Y t).1.2 + (4 * (νp - 2 * 0) + 20) * (Y t).1.1),
       (0, 4 * (Y t).2.2 + (4 * (νm - 2 * 0) + 20) * (Y t).2.1))) -
      ((2 * (t : ℂ)) •
        (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)) + (2 : ℂ) • Y t) -
      ((0, 2 * (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)).1.1),
       (0, 2 * (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)).2.1)) = _
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularParameterShear, circularLeadingField, circularBoundedField,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    push_cast
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The logarithmic correction in differentiating the physical radial power
is exactly the normalized parameter shear. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem physicalJet_parameter (ν z : ℂ) (Y : ℂ → ℝ → ℂ × ℂ)
    (D : ℂ × ℂ) (r : ℝ)
    (hY : HasDerivAt (fun lam => Y lam (Real.log r)) D z) :
    HasDerivAt (fun lam => spectralPhysicalJet (ν - 2 * lam) (Y lam) r)
      (spectralPhysicalJet (ν - 2 * z)
        (fun t => (D.1 - 2 * (t : ℂ) * (Y z t).1,
          D.2 - 2 * (t : ℂ) * (Y z t).2 - 2 * (Y z t).1)) r) z := by
  have hp := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hY
  have hq := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hY
  have hν : HasDerivAt (fun lam : ℂ => ν - 2 * lam) (-2) z := by
    convert! (((hasDerivAt_id z).const_mul 2).const_sub ν) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [mul_one]
  have hA := (hν.mul_const (Real.log r : ℂ)).cexp
  have hh := (hA.mul hp).prodMk
    ((hA.div_const (r : ℂ)).mul ((hν.mul hp).add hq))
  apply hh.congr_deriv
  apply Prod.ext
  all_goals
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      spectralPhysicalJet, div_eq_mul_inv]
    ring

theorem spectralPhysicalPair_hasParameterDerivAt (νp νm z : ℂ)
    (Y : ℂ → ℝ → E₄) (D : ℝ → E₄) (r : ℝ)
    (hY : HasDerivAt (fun lam => Y lam (Real.log r)) (D (Real.log r)) z) :
    HasDerivAt (fun lam => spectralPhysicalPair (νp - 2 * lam) (νm - 2 * lam) (Y lam) r)
      (spectralPhysicalPair (νp - 2 * z) (νm - 2 * z)
        (fun t => circularParameterShear t (Y z t) (D t)) r) z := by
  have hp := (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt z hY
  have hm := (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt z hY
  have hdp := physicalJet_parameter νp z (fun lam t => (Y lam t).1)
    (D (Real.log r)).1 r hp
  have hdm := physicalJet_parameter νm z (fun lam t => (Y lam t).2)
    (D (Real.log r)).2 r hm
  apply (hdp.prodMk hdm).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [spectralPhysicalPair, spectralPhysicalJet, circularParameterShear,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      sub_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical coordinate change with the acceleration sources required
by the differentiated outgoing equation. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalPair_source_hasDerivAt (μ lam η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ → ℂ) (Y : ℝ → E₄) (r : ℝ) (hr : 0 < r) (F G : ℂ)
    (hscale : (Complex.exp (μ*(Real.log r : ℂ))*
      star (Complex.exp (μ*(Real.log r : ℂ))))^m=1/(r : ℂ)^2)
    (hY : HasDerivAt Y (circularLeadingField (Real.log r) (Y (Real.log r))+
      circularBoundedField (μ-2*lam) (star μ-2*lam) η m (q (Real.log r))
        (Y (Real.log r)) + ((0, F), (0, G))) (Real.log r)) :
    HasDerivAt (spectralPhysicalPair (μ-2*lam) (star μ-2*lam) Y)
      (spectralPhysicalCircularField (μ-2*lam) (star μ-2*lam) η m
        (Complex.exp (μ*(Real.log r : ℂ))*q (Real.log r)) r
        (spectralPhysicalPair (μ-2*lam) (star μ-2*lam) Y r) +
        ((0, Complex.exp ((μ-2*lam)*(Real.log r : ℂ))/(r : ℂ)^2*F),
         (0, Complex.exp ((star μ-2*lam)*(Real.log r : ℂ))/(r : ℂ)^2*G))) r := by
  let A := Complex.exp (μ*(Real.log r : ℂ))
  let L := Complex.exp ((-2*lam)*(Real.log r : ℂ))
  have hp : Complex.exp ((μ-2*lam)*(Real.log r : ℂ))=A*L := by
    dsimp only [A,L]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hmexp : Complex.exp ((star μ-2*lam)*(Real.log r : ℂ))=star A*L := by
    dsimp only [A,L]
    rw [Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_ofReal]
    ring
  let Fp := spectralDiagonalCoefficient m (q (Real.log r))*(Y (Real.log r)).1.1+
    spectralCrossCoefficient m (q (Real.log r))*(Y (Real.log r)).2.1+F
  let Fm := star (spectralDiagonalCoefficient m (q (Real.log r)))*(Y (Real.log r)).2.1+
    star (spectralCrossCoefficient m (q (Real.log r)))*(Y (Real.log r)).1.1+G
  have hdP : HasDerivAt (fun t => (Y t).1)
      ((Y (Real.log r)).1.2,-(2*(μ-2*lam)+10)*(Y (Real.log r)).1.2-
      ((μ-2*lam)*((μ-2*lam)+10)-η)*(Y (Real.log r)).1.1-
      (1 : ℂ)*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).1.2+Fp)
      (Real.log r) := by
    apply ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt
      (Real.log r) hY).congr_deriv
    rw [ContinuousLinearMap.coe_fst']
    apply Prod.ext
    · simp [circularLeadingField, circularBoundedField]
    · dsimp only [Fp, circularLeadingField, circularBoundedField, Prod.fst_add, Prod.snd_add]
      ring
  have hdM : HasDerivAt (fun t => (Y t).2)
      ((Y (Real.log r)).2.2,-(2*(star μ-2*lam)+10)*(Y (Real.log r)).2.2-
      ((star μ-2*lam)*((star μ-2*lam)+10)-η)*(Y (Real.log r)).2.1-
      (-1 : ℂ)*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2.2+Fm)
      (Real.log r) := by
    apply ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt
      (Real.log r) hY).congr_deriv
    rw [ContinuousLinearMap.coe_snd']
    apply Prod.ext
    · simp [circularLeadingField, circularBoundedField]
    · dsimp only [Fm, circularLeadingField, circularBoundedField, Prod.fst_add, Prod.snd_add]
      ring
  have hsp := spectralCircularCoefficient_scale m hm A L (q (Real.log r))
    (Y (Real.log r)).1.1 (Y (Real.log r)).2.1 (1/(r : ℂ)^2) hscale
  have hsm := congrArg star (spectralCircularCoefficient_scale m hm A (star L)
    (q (Real.log r)) (star (Y (Real.log r)).2.1) (star (Y (Real.log r)).1.1)
    (1/(r : ℂ)^2) hscale)
  have hrs : star (1/(r : ℂ)^2)=1/(r : ℂ)^2 := by simp
  simp only [star_add,star_mul,star_star,hrs] at hsm
  apply ((spectralPhysicalJet_hasDerivAt 1 (μ-2*lam) η _ r hr Fp hdP).prodMk
    (spectralPhysicalJet_hasDerivAt (-1) (star μ-2*lam) η _ r hr Fm hdM)).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · simp only [Prod.fst_add, add_zero]
    rfl
  · dsimp only [spectralPhysicalPair,spectralPhysicalCircularField,spectralPhysicalJet,Fp,Prod.fst_add,Prod.snd_add]
    rw [hp,hmexp]
    dsimp only [A] at hsp ⊢
    simp only [one_mul]
    linear_combination -hsp
  · simp only [Prod.fst_add, Prod.snd_add, add_zero]
    rfl
  · dsimp only [spectralPhysicalPair,spectralPhysicalCircularField,spectralPhysicalJet,Fm,Prod.fst_add,Prod.snd_add]
    rw [hp,hmexp]
    dsimp only [A] at hsm ⊢
    linear_combination -hsm


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalParameterEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical outgoing parameter derivative has precisely the Jordan
source, including the logarithmic derivative of the radial power. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalShear_hasDerivAt (μ lam η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ → ℂ) (Y D : ℝ → E₄) (r : ℝ) (hr : 0 < r)
    (hscale : (Complex.exp (μ * (Real.log r : ℂ)) *
      star (Complex.exp (μ * (Real.log r : ℂ)))) ^ m = 1 / (r : ℂ) ^ 2)
    (hY : HasDerivAt Y (circularLeadingField (Real.log r) (Y (Real.log r)) +
      circularBoundedField (μ - 2 * lam) (star μ - 2 * lam) η m (q (Real.log r))
        (Y (Real.log r))) (Real.log r))
    (hD : HasDerivAt D (circularLeadingField (Real.log r) (D (Real.log r)) +
      circularBoundedField (μ - 2 * lam) (star μ - 2 * lam) η m (q (Real.log r))
        (D (Real.log r)) + circularPointSlopeCLM μ (star μ) lam (Y (Real.log r))) (Real.log r)) :
    let Z := fun t => circularParameterShear t (Y t) (D t)
    let V := spectralPhysicalPair (μ - 2 * lam) (star μ - 2 * lam) Y r
    HasDerivAt (spectralPhysicalPair (μ - 2 * lam) (star μ - 2 * lam) Z)
      (spectralPhysicalCircularField (μ - 2 * lam) (star μ - 2 * lam) η m
        (Complex.exp (μ * (Real.log r : ℂ)) * q (Real.log r)) r
        (spectralPhysicalPair (μ - 2 * lam) (star μ - 2 * lam) Z r) +
        ((0, -Complex.I * V.1.1), (0, Complex.I * V.2.1))) r := by
  have hs : circularPointSlopeCLM (μ - 2 * lam) (star μ - 2 * lam) 0 (Y (Real.log r)) =
      circularPointSlopeCLM μ (star μ) lam (Y (Real.log r)) := by
    change ((0, 4 * (Y (Real.log r)).1.2 +
        (4 * ((μ - 2 * lam) - 2 * 0) + 20) * (Y (Real.log r)).1.1),
      (0, 4 * (Y (Real.log r)).2.2 +
        (4 * ((star μ - 2 * lam) - 2 * 0) + 20) * (Y (Real.log r)).2.1)) = _
    simp only [mul_zero, sub_zero]
    rfl
  have hd := circularParameterShear_hasDerivAt (μ - 2 * lam) (star μ - 2 * lam) η m
    (q (Real.log r)) Y D (Real.log r) hY (by simpa only [hs] using hD)
  have hp := spectralPhysicalPair_source_hasDerivAt μ lam η m hm q _ r hr
    (-Complex.I * (Real.exp (2 * Real.log r) : ℂ) * (Y (Real.log r)).1.1)
    (Complex.I * (Real.exp (2 * Real.log r) : ℂ) * (Y (Real.log r)).2.1) hscale hd
  apply hp.congr_deriv
  have he : Real.exp (2 * Real.log r) = r ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hr]
    ring
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  congr 1
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · dsimp only [spectralPhysicalPair, spectralPhysicalJet]
    rw [he]
    push_cast
    field_simp
  · rfl
  · dsimp only [spectralPhysicalPair, spectralPhysicalJet]
    rw [he]
    push_cast
    field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalPhysicalParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Canonical physical outgoing columns satisfy the differentiated equation
used in matching generalized eigenvectors. -/

open Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_physical_parameter_equation (ν η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ)
    (r : ℝ) (hr : 1 < r)
    (hscale : (Complex.exp (ν * (Real.log r : ℂ)) *
      star (Complex.exp (ν * (Real.log r : ℂ)))) ^ n = 1 / (r : ℂ) ^ 2) :
    let V := fun lam => spectralPhysicalPair (ν - 2 * lam) (star ν - 2 * lam) (Y lam)
    HasDerivAt (fun s => deriv (fun lam => V lam s) z)
      (spectralPhysicalCircularField (ν - 2 * z) (star ν - 2 * z) η n
        (Complex.exp (ν * (Real.log r : ℂ)) * (radialExteriorCanonical ν n b L (Real.log r)).1) r
        (deriv (fun lam => V lam r) z) +
        ((0, -Complex.I * (V z r).1.1), (0, Complex.I * (V z r).2.1))) r := by
  let V := fun lam => spectralPhysicalPair (ν - 2 * lam) (star ν - 2 * lam) (Y lam)
  let D := fun t => deriv (fun lam => Y lam t) z
  let W := spectralPhysicalPair (ν - 2 * z) (star ν - 2 * z)
    (fun t => circularParameterShear t (Y z t) (D t))
  have he (s : ℝ) (hs : 1 < s) : deriv (fun lam => V lam s) z = W s := by
    have hp := spectralPhysicalPair_hasParameterDerivAt ν (star ν) z Y D s
      (hY.2.2.1 z (Real.log s) (Real.log_pos hs).le).differentiableAt.hasDerivAt
    exact hp.deriv
  have hd := spectralPhysicalShear_hasDerivAt ν z η n hn
    (fun t => (radialExteriorCanonical ν n b L t).1) (Y z) D r
    (lt_trans zero_lt_one hr) hscale (hY.1 z (Real.log r) (Real.log_pos hr).le)
    (canonical_circular_parameter_equation ν η b n hn L hX hb c Y hY z
      (Real.log r) (Real.log_pos hr))
  have htime : (fun s => deriv (fun lam => V lam s) z) =ᶠ[𝓝 r] W := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact he s hs
  have hnew := hd.congr_of_eventuallyEq htime
  change HasDerivAt (fun s => deriv (fun lam => V lam s) z)
    (spectralPhysicalCircularField (ν - 2 * z) (star ν - 2 * z) η n
      (Complex.exp (ν * (Real.log r : ℂ)) * (radialExteriorCanonical ν n b L (Real.log r)).1) r
      (deriv (fun lam => V lam r) z) +
      ((0, -Complex.I * (V z r).1.1), (0, Complex.I * (V z r).2.1))) r
  rw [he r hr]
  exact hnew

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalParameterExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter derivatives of a canonical column have arbitrarily accurate
finite expansions with a bounded weighted remainder. -/

open Filter Topology Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_circular_local_formula (ν η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ ∃ hκ : 0 < 2 * (j : ℝ), ∃ q : ℝ →ᵇ ℂ,
      ∃ f : ℂ → CircularTailSpace,
        (∀ w, AnalyticAt ℂ f w) ∧
        circularFieldBound (ν - 2 * z) (star ν - 2 * z) η n ‖q‖ < 2 * (j : ℝ) ∧
        ∀ lam, circularFieldBound (ν - 2 * lam) (star ν - 2 * lam) η n ‖q‖ < 2 * (j : ℝ) →
          ∀ t, 0 ≤ t → Y lam t =
            circularPolynomialJet (spectralOutgoingPolynomial (ν - 2 * lam) (star ν - 2 * lam)
              η n (radialExteriorExpansion ν n b j) c j) t +
            circularUnweight (2 * (j : ℝ))
              (circularResolvedCorrection (2 * (j : ℝ)) hκ ν (star ν) η n hn q f lam) t := by
  obtain ⟨q, hq, hP⟩ := canonical_circular_expansion_data ν b n L hX hb
  let C := circularFieldBound (ν - 2 * z) (star ν - 2 * z) η n ‖q‖
  have hC : 0 ≤ C := circularFieldBound_nonneg _ _ _ _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (C + 1)
  obtain ⟨j, hmaxj, e, he⟩ := hP (max J N)
  have hNj : N ≤ j := (le_max_right J N).trans hmaxj
  have hNj' : (N : ℝ) ≤ j := by exact_mod_cast hNj
  have hgap : C < 2 * (j : ℝ) := by linarith
  let κ : ℝ := 2 * (j : ℝ)
  have hκ : 0 < κ := lt_of_le_of_lt hC hgap
  let P := radialExteriorExpansion ν n b j
  obtain ⟨A, B, hAB⟩ := exists_bounded_normalized_coefficients n κ q (boundedRadialPolynomial P) e (by
    intro t ht
    simpa only [boundedRadialPolynomial_nonneg P t ht] using he t ht)
  let f := spectralAnalyticTailData ν (star ν) η n P c j A B
  let v := circularResolvedCorrection κ hκ ν (star ν) η n hn q f
  let U := fun lam => spectralOutgoingPolynomial (ν - 2 * lam) (star ν - 2 * lam) η n P c j
  let W := fun lam t => circularPolynomialJet (U lam) t + circularUnweight κ (v lam) t
  have hWd (lam : ℂ)
      (hlam : circularFieldBound (ν - 2 * lam) (star ν - 2 * lam) η n ‖q‖ < κ)
      (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (W lam) (circularLeadingField t (W lam t) +
        circularBoundedField (ν - 2 * lam) (star ν - 2 * lam) η n (q t) (W lam t)) t := by
    apply circularPolynomial_corrected (ν - 2 * lam) (star ν - 2 * lam) η n P (U lam)
      (circularUnweight κ (v lam)) (q t) t
    have hd := circularResolvedCorrection_hasDerivAt κ hκ ν (star ν) η n hn q f lam hlam t
    have hu := circularUnweight_hasDerivAt κ t (ν - 2 * lam) (star ν - 2 * lam) η n (q t)
      (v lam) (circularTailEvaluation (f lam) t) hd
    have hf := spectralAnalyticTailData_normalized ν (star ν) η n P c j A B q hAB lam t ht
    change Real.exp (-κ * t) • circularTailEvaluation (f lam) t = _ at hf
    simpa only [hf, add_sub_assoc] using hu
  refine ⟨j, (le_max_left J N).trans hmaxj, hκ, q, f, ?_, hgap, ?_⟩
  · intro w
    exact spectralAnalyticTailData_analyticAt ν (star ν) η n P c j A B w
  · intro lam hlam t ht
    obtain ⟨k, hjk, w, hw⟩ := hY.2.2.2 lam j
    have heq := circular_outgoing_orders_unique ν (ν - 2 * lam) (star ν - 2 * lam)
      η b n hn c j k hjk (v lam) w ‖q‖ 0 q (W lam) (Y lam)
      (fun s _ => q.norm_coe_le_norm s) (hWd lam hlam)
      (fun s hs => by simpa only [hq s hs] using hY.1 lam s hs)
      (fun _ _ => rfl) hw hlam
    exact (heq t (by simpa only [max_self] using ht)).symm

theorem canonical_circular_parameter_expansion (ν η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ ∃ U : ℂ[X] × ℂ[X], ∃ v : CircularTailSpace,
      ∀ t, 0 ≤ t → deriv (fun lam => Y lam t) z =
        circularPolynomialJet U t + circularUnweight (2 * (j : ℝ)) v t := by
  obtain ⟨j, hJj, hκ, q, f, hf, hgap, heq⟩ :=
    canonical_circular_local_formula ν η b n hn L hX hb c Y hY z J
  let P := radialExteriorExpansion ν n b j
  let U := fun lam => spectralOutgoingPolynomial (ν - 2 * lam) (star ν - 2 * lam) η n P c j
  let v := circularResolvedCorrection (2 * (j : ℝ)) hκ ν (star ν) η n hn q f
  have hcoef (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic
    (fun lam => ν - 2 * lam) (fun lam => star ν - 2 * lam) η n P c z
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) j k
  have hdeg (lam : ℂ) := spectralOutgoingPolynomial_degree
    (ν - 2 * lam) (star ν - 2 * lam) η n P c j
  refine ⟨j, hJj, (polynomialParameterDerivative (fun lam => (U lam).1) j z,
    polynomialParameterDerivative (fun lam => (U lam).2) j z), deriv v z, ?_⟩
  intro t ht
  have hnear : ∀ᶠ lam in 𝓝 z,
      circularFieldBound (ν - 2 * lam) (star ν - 2 * lam) η n ‖q‖ < 2 * (j : ℝ) := by
    have hc : Continuous (fun lam : ℂ =>
        circularFieldBound (ν - 2 * lam) (star ν - 2 * lam) η n ‖q‖) := by
      unfold circularFieldBound
      fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds hgap)
  have he : (fun lam => Y lam t) =ᶠ[𝓝 z]
      (fun lam => circularPolynomialJet (U lam) t + circularUnweight (2 * (j : ℝ)) (v lam) t) := by
    filter_upwards [hnear] with lam hlam
    exact heq lam hlam t ht
  rw [he.deriv_eq]
  exact ((circularPolynomialJet_hasParameterDerivAt (fun lam => (U lam).1)
    (fun lam => (U lam).2) j z (fun lam => (hdeg lam).1) (fun lam => (hdeg lam).2)
    (fun k => (hcoef k).1) (fun k => (hcoef k).2) t).add
    (circularUnweight_hasParameterDerivAt (2 * (j : ℝ)) t v (deriv v z) z
      (circularResolvedCorrection_analyticAt (2 * (j : ℝ)) hκ ν (star ν) η n hn q f z
        (hf z) hgap).differentiableAt.hasDerivAt)).deriv

theorem canonical_circular_parameter_bounded (ν η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → ‖deriv (fun lam => Y lam t) z‖ ≤ C := by
  obtain ⟨j, _, U, v, he⟩ := canonical_circular_parameter_expansion ν η b n hn L hX hb c Y hY z 0
  exact ⟨‖boundedCircularPolynomialJet U‖ + ‖v‖,
    fun t ht => circular_expansion_bound U j v (fun s => deriv (fun lam => Y lam s) z) he t ht⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterApproximation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed polynomial families approximate the parameter derivative to arbitrary order. -/

open Filter Topology Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_parameter_polynomial_approximation (ν η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ) :
    ∃ P : ℕ → ℂ[X] × ℂ[X], ∀ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, 0 ≤ t →
      ‖(deriv (fun lam => Y lam t) z).1.1-radialExteriorPolynomialFunction (P J).1 t‖ ≤
        A*Real.exp (-(2*(J : ℝ))*t) ∧
      ‖(deriv (fun lam => Y lam t) z).2.1-radialExteriorPolynomialFunction (P J).2 t‖ ≤
        A*Real.exp (-(2*(J : ℝ))*t) := by
  classical
  choose j hj U v hv using fun J => canonical_circular_parameter_expansion
    ν η b n hn L hX hb c Y hY z J
  refine ⟨U,?_⟩
  intro J
  refine ⟨‖v J‖,norm_nonneg _,?_⟩
  intro t ht
  have hrate : Real.exp (-(2*(j J : ℝ))*t) ≤ Real.exp (-(2*(J : ℝ))*t) := by
    apply Real.exp_le_exp.mpr
    have hj' : (J : ℝ) ≤ j J := by exact_mod_cast hj J
    nlinarith
  have hbnd : ‖circularUnweight (2*(j J : ℝ)) (v J) t‖ ≤
      ‖v J‖*Real.exp (-(2*(J : ℝ))*t) := by
    exact (circularUnweight_norm (2*(j J : ℝ)) t (v J)).trans
      ((mul_le_mul_of_nonneg_right hrate (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hp : (deriv (fun lam => Y lam t) z).1.1-
      radialExteriorPolynomialFunction (U J).1 t=
      (circularUnweight (2*(j J : ℝ)) (v J) t).1.1 := by
    rw [hv J t ht]
    simp only [circularPolynomialJet,Prod.fst_add,add_sub_cancel_left]
  have hm : (deriv (fun lam => Y lam t) z).2.1-
      radialExteriorPolynomialFunction (U J).2 t=
      (circularUnweight (2*(j J : ℝ)) (v J) t).2.1 := by
    rw [hv J t ht]
    simp only [circularPolynomialJet,Prod.snd_add,Prod.fst_add,add_sub_cancel_left]
  rw [hp,hm]
  exact ⟨(norm_fst_le _).trans ((norm_fst_le _).trans hbnd),
    (norm_fst_le _).trans ((norm_snd_le _).trans hbnd)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial differentiation for the ten coordinates of the profile,
outgoing column and its parameter derivative. The fixed dimension is exactly
what the generalized-mode outgoing estimate needs. -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

namespace SpectralParameterExpr

theorem eval_pow (F : ℝ → Fin 10 → ℂ) (t : ℝ) (a : SpectralParameterExpr) (n : ℕ) :
    eval F t (pow a n) = eval F t a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, eval, ih, pow_succ]

theorem hasDerivAt_eval (D : Fin 10 → SpectralParameterExpr)
    (F : ℝ → Fin 10 → ℂ) (t : ℝ)
    (hF : ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (a : SpectralParameterExpr) :
    HasDerivAt (fun s => eval F s a) (eval F t (differentiate D a)) t := by
  induction a with
  | constant c => exact hasDerivAt_const t c
  | exponential =>
      convert (((hasDerivAt_id t).const_mul 2).exp).ofReal_comp using 1 <;>
        simp only [eval, differentiate, Complex.ofReal_mul, Complex.ofReal_ofNat, id_eq, mul_one]
      ring
  | coordinate i => exact hF i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | conjugate a ha => exact ha.star

theorem iteratedDeriv_eval (D : Fin 10 → SpectralParameterExpr)
    (F : ℝ → Fin 10 → ℂ) (L : ℝ)
    (hF : ∀ t, L < t → ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (a : SpectralParameterExpr) (k : ℕ) : ∀ t, L < t →
      iteratedDeriv k (fun s => eval F s a) t = eval F t ((differentiate D)^[k] a) := by
  induction k with
  | zero => intro t ht; rfl
  | succ k ih =>
      intro t ht
      have he : iteratedDeriv k (fun s => eval F s a) =ᶠ[𝓝 t]
          (fun s => eval F s ((differentiate D)^[k] a)) := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        exact ih s hs
      rw [iteratedDeriv_succ, he.deriv_eq]
      simpa only [Function.iterate_succ_apply'] using
        (hasDerivAt_eval D F t (hF t ht) ((differentiate D)^[k] a)).deriv

theorem eval_exponential_bound (a : SpectralParameterExpr)
    (F : ℝ → Fin 10 → ℂ) (M U : ℝ) (hM : 0 ≤ M)
    (hF : ∀ t, U ≤ t → ∀ i, ‖F t i‖ ≤ M) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ t, U ≤ t → 0 ≤ t →
      ‖eval F t a‖ ≤ B * Real.exp (C * t) := by
  induction a with
  | constant c =>
      refine ⟨0, ‖c‖, le_rfl, norm_nonneg _, ?_⟩
      intro t ht ht0
      simp only [eval, zero_mul, Real.exp_zero, mul_one, le_refl]
  | exponential =>
      refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
      intro t ht ht0
      simp only [eval, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), one_mul, le_refl]
  | coordinate i =>
      refine ⟨0, M, le_rfl, hM, ?_⟩
      intro t ht ht0
      simpa only [eval, zero_mul, Real.exp_zero, mul_one] using hF t ht i
  | add a b ha hb =>
      obtain ⟨Ca, Ba, hCa, hBa, hba⟩ := ha
      obtain ⟨Cb, Bb, hCb, hBb, hbb⟩ := hb
      refine ⟨Ca + Cb, Ba + Bb, add_nonneg hCa hCb, add_nonneg hBa hBb, ?_⟩
      intro t ht ht0
      have hea : Real.exp (Ca * t) ≤ Real.exp ((Ca + Cb) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have heb : Real.exp (Cb * t) ≤ Real.exp ((Ca + Cb) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        ‖eval F t (add a b)‖ ≤ ‖eval F t a‖ + ‖eval F t b‖ := norm_add_le _ _
        _ ≤ Ba * Real.exp (Ca * t) + Bb * Real.exp (Cb * t) :=
          add_le_add (hba t ht ht0) (hbb t ht ht0)
        _ ≤ Ba * Real.exp ((Ca + Cb) * t) + Bb * Real.exp ((Ca + Cb) * t) :=
          add_le_add (mul_le_mul_of_nonneg_left hea hBa) (mul_le_mul_of_nonneg_left heb hBb)
        _ = _ := by ring
  | mul a b ha hb =>
      obtain ⟨Ca, Ba, hCa, hBa, hba⟩ := ha
      obtain ⟨Cb, Bb, hCb, hBb, hbb⟩ := hb
      refine ⟨Ca + Cb, Ba * Bb, add_nonneg hCa hCb, mul_nonneg hBa hBb, ?_⟩
      intro t ht ht0
      calc
        ‖eval F t (mul a b)‖ = ‖eval F t a‖ * ‖eval F t b‖ := norm_mul _ _
        _ ≤ (Ba * Real.exp (Ca * t)) * (Bb * Real.exp (Cb * t)) :=
          mul_le_mul (hba t ht ht0) (hbb t ht ht0) (norm_nonneg _)
            (mul_nonneg hBa (Real.exp_pos _).le)
        _ = (Ba * Bb) * (Real.exp (Ca * t) * Real.exp (Cb * t)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
  | conjugate a ha =>
      obtain ⟨C, B, hC, hB, hb⟩ := ha
      refine ⟨C, B, hC, hB, ?_⟩
      intro t ht ht0
      simpa only [eval, norm_star] using hb t ht ht0

theorem derivatives_exponential_bound (D : Fin 10 → SpectralParameterExpr)
    (F : ℝ → Fin 10 → ℂ) (L U M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ t, L < t → ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (hB : ∀ t, U ≤ t → ∀ i, ‖F t i‖ ≤ M) (i : Fin 10) (k : ℕ) :
    ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ L < T ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => F s i) t‖ ≤ B * Real.exp (C * t) := by
  obtain ⟨C, B, hC, hB0, hb⟩ := eval_exponential_bound
    ((differentiate D)^[k] (coordinate i)) F M U hM hB
  let T := max U (max 0 (L + 1))
  have hLT : L < T := lt_of_lt_of_le (by linarith : L < L + 1)
    ((le_max_right 0 _).trans (le_max_right U _))
  refine ⟨C, B, T, hC, hB0, hLT, ?_⟩
  intro t ht
  rw [show iteratedDeriv k (fun s => F s i) t =
      eval F t ((differentiate D)^[k] (coordinate i)) from
    iteratedDeriv_eval D F L hF (coordinate i) k t (hLT.trans_le ht)]
  exact hb t ((le_max_left U _).trans ht)
    (((le_max_left 0 _).trans (le_max_right U _)).trans ht)

end SpectralParameterExpr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterGrowthEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coupled profile, outgoing column and differentiated column form a
polynomial ten-coordinate ODE with coarse exponential derivative bounds. -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralParameterDifferential_eval (ν νp νm eta : ℂ) (m : ℕ)
    (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ) (i : Fin 10) :
    SpectralParameterExpr.eval (spectralParameterState q Y Z) t
      (spectralParameterDifferential ν νp νm eta m i) =
      spectralParameterState
        (fun _ => radialExteriorODEField ν m t (q t))
        (fun _ => circularLeadingField t (Y t) +
          circularBoundedField νp νm eta m (q t).1 (Y t))
        (fun _ => circularLeadingField t (Z t) +
          circularBoundedField νp νm eta m (q t).1 (Z t) + circularPointSlopeCLM νp νm 0 (Y t)) t i := by
  fin_cases i <;>
    simp only [spectralParameterDifferential, SpectralParameterExpr.eval,
      SpectralParameterExpr.eval_pow, spectralParameterState_zero,
      spectralParameterState_one, spectralParameterState_two, spectralParameterState_three,
      spectralParameterState_four, spectralParameterState_five,
      spectralParameterState_six, spectralParameterState_seven,
      spectralParameterState_eight, spectralParameterState_nine,
      Matrix.cons_val_zero', Matrix.cons_val_succ',
      radialExteriorODEField, circularLeadingField, circularBoundedField,
      spectralDiagonalCoefficient, spectralCrossCoefficient, oddPowerNonlinearity,
      Complex.ofReal_div, Complex.ofReal_ofNat,
      star_add, star_mul, star_natCast, star_one, Nat.cast_add, Nat.cast_one,
      circularPointSlopeCLM,LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk,AddHom.coe_mk,mul_zero,sub_zero]
  all_goals simp only [spectralParameterState, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Prod.fst_add, Prod.snd_add]
  all_goals ring

theorem spectralParameterState_hasDerivAt (ν νp νm eta : ℂ) (m : ℕ)
    (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t : ℝ)
    (hq : HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t)
    (hZ : HasDerivAt Z (circularLeadingField t (Z t) +
      circularBoundedField νp νm eta m (q t).1 (Z t) + circularPointSlopeCLM νp νm 0 (Y t)) t)
    (i : Fin 10) :
    HasDerivAt (fun s => spectralParameterState q Y Z s i)
      (SpectralParameterExpr.eval (spectralParameterState q Y Z) t
        (spectralParameterDifferential ν νp νm eta m i)) t := by
  rw [spectralParameterDifferential_eval]
  have hq₀ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq
  have hq₁ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hn := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hv := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hZ
  have hw := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hZ
  fin_cases i
  · exact hq₀
  · exact hq₁
  · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hn
  · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hn
  · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hv
  · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hv
  · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hw
  · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hw

theorem spectralParameterState_bound (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄) (t M : ℝ)
    (hq : ‖q t‖ ≤ M) (hY : ‖Y t‖ ≤ M) (hZ : ‖Z t‖ ≤ M) (i : Fin 10) :
    ‖spectralParameterState q Y Z t i‖ ≤ M := by
  fin_cases i
  · exact (norm_fst_le _).trans hq
  · exact (norm_snd_le _).trans hq
  · exact (norm_fst_le _).trans ((norm_fst_le _).trans hY)
  · exact (norm_snd_le _).trans ((norm_fst_le _).trans hY)
  · exact (norm_fst_le _).trans ((norm_snd_le _).trans hY)
  · exact (norm_snd_le _).trans ((norm_snd_le _).trans hY)
  · exact (norm_fst_le _).trans ((norm_fst_le _).trans hZ)
  · exact (norm_snd_le _).trans ((norm_fst_le _).trans hZ)
  · exact (norm_fst_le _).trans ((norm_snd_le _).trans hZ)
  · exact (norm_snd_le _).trans ((norm_snd_le _).trans hZ)

theorem spectralParameter_derivatives_exponential_bound
    (ν νp νm eta : ℂ) (m : ℕ) (q : ℝ → ℂ × ℂ) (Y Z : ℝ → V₄)
    (L U M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ t, L < t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L < t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t)
    (hZ : ∀ t, L < t → HasDerivAt Z (circularLeadingField t (Z t) +
      circularBoundedField νp νm eta m (q t).1 (Z t) + circularPointSlopeCLM νp νm 0 (Y t)) t)
    (hbq : ∀ t, U ≤ t → ‖q t‖ ≤ M) (hbY : ∀ t, U ≤ t → ‖Y t‖ ≤ M)
    (hbZ : ∀ t, U ≤ t → ‖Z t‖ ≤ M)
    (i : Fin 10) (k : ℕ) :
    ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ L < T ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => spectralParameterState q Y Z s i) t‖ ≤
        B * Real.exp (C * t) := by
  exact SpectralParameterExpr.derivatives_exponential_bound
    (spectralParameterDifferential ν νp νm eta m) (spectralParameterState q Y Z) L U M hM
    (fun t ht => spectralParameterState_hasDerivAt ν νp νm eta m q Y Z t
      (hq t ht) (hY t ht) (hZ t ht))
    (fun t ht i => spectralParameterState_bound q Y Z t M (hbq t ht) (hbY t ht) (hbZ t ht) i) i k

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smoothness of the actual inhomogeneous circular parameter equation. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralCoupledParameterField_contDiff (ν νp νm eta : ℂ) (m : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (spectralCoupledParameterField ν νp νm eta m)) := by
  have he : ContDiff ℝ ∞ (fun z : ℝ × ((ℂ × ℂ) × (E₄ × E₄)) =>
      ((Real.exp (2*z.1)/2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).div_const 2)
  have hstar : ContDiff ℝ ∞ (star : ℂ → ℂ) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
  unfold Function.uncurry spectralCoupledParameterField radialExteriorODEField
    circularLeadingField circularBoundedField spectralDiagonalCoefficient
    spectralCrossCoefficient oddPowerNonlinearity circularPointSlopeCLM
  simp only [LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk]
  fun_prop

theorem spectralParameter_solution_contDiffOn (ν νp νm eta : ℂ) (m : ℕ)
    (q : ℝ → ℂ × ℂ) (Y Z : ℝ → E₄) (L : ℝ)
    (hq : ∀ t, L<t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L<t → HasDerivAt Y (circularLeadingField t (Y t)+
      circularBoundedField νp νm eta m (q t).1 (Y t)) t)
    (hZ : ∀ t, L<t → HasDerivAt Z (circularLeadingField t (Z t)+
      circularBoundedField νp νm eta m (q t).1 (Z t)+circularPointSlopeCLM νp νm 0 (Y t)) t) :
    ContDiffOn ℝ ∞ Z (Ioi L) := by
  have hs : ContDiffOn ℝ ∞ (fun t => (q t,(Y t,Z t))) (Ioi L) := by
    intro r hr
    change L < r at hr
    have hI : Icc ((r+L)/2) (r+1) ⊆ Ioi L := fun t ht => by
      change L<t
      linarith [ht.1]
    have hF := (spectralCoupledParameterField_contDiff ν νp νm eta m).contDiffOn
      (s := Icc ((r+L)/2) (r+1) ×ˢ (univ : Set ((ℂ × ℂ) × (E₄ × E₄))))
    have hh := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) hF
      (fun t ht => ((hq t (hI ht)).prodMk ((hY t (hI ht)).prodMk (hZ t (hI ht)))).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
    exact (hh r ⟨by linarith,by linarith⟩).contDiffAt
      (Icc_mem_nhds (by linarith) (by linarith)) |>.contDiffWithinAt
  exact hs.snd.snd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterLogJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The parameter derivative has bounded normalized spatial jets of every order. -/

open Set Filter Topology Polynomial
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPointSlope_shift (νp νm z : ℂ) :
    circularPointSlopeCLM νp νm z=circularPointSlopeCLM (νp-2*z) (νm-2*z) 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change ((0,4*v.1.2+(4*(νp-2*z)+20)*v.1.1),
      (0,4*v.2.2+(4*(νm-2*z)+20)*v.2.1))=_
  simp only [circularPointSlopeCLM,LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk,AddHom.coe_mk,mul_zero,sub_zero]

theorem spectralParameter_positive_derivatives
    (ν νp νm eta : ℂ) (m : ℕ) (q : ℝ → ℂ × ℂ) (Y Z : ℝ → E₄)
    (L U M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ t, L<t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L<t → HasDerivAt Y (circularLeadingField t (Y t)+
      circularBoundedField νp νm eta m (q t).1 (Y t)) t)
    (hZ : ∀ t, L<t → HasDerivAt Z (circularLeadingField t (Z t)+
      circularBoundedField νp νm eta m (q t).1 (Z t)+circularPointSlopeCLM νp νm 0 (Y t)) t)
    (hbq : ∀ t, U≤t → ‖q t‖≤M) (hbY : ∀ t, U≤t → ‖Y t‖≤M)
    (hbZ : ∀ t, U≤t → ‖Z t‖≤M) (P : ℕ → ℂ[X] × ℂ[X])
    (happrox : ∀ J : ℕ, ∃ A T : ℝ, 0≤A ∧ ∀ t, T≤t →
      ‖(Z t).1.1-radialExteriorPolynomialFunction (P J).1 t‖≤A*Real.exp (-(2*(J : ℝ))*t) ∧
      ‖(Z t).2.1-radialExteriorPolynomialFunction (P J).2 t‖≤A*Real.exp (-(2*(J : ℝ))*t)) :
    (∀ k : ℕ, 0<k → ∃ A : ℝ, 0≤A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun t => (Z t).1.1) t‖≤A*Real.exp (-2*t)) ∧
    (∀ k : ℕ, 0<k → ∃ A : ℝ, 0≤A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun t => (Z t).2.1) t‖≤A*Real.exp (-2*t)) := by
  have hs := spectralParameter_solution_contDiffOn ν νp νm eta m q Y Z L hq hY hZ
  have hg (i : Fin 10) (k : ℕ) : ∃ C B T : ℝ, 0≤C ∧ 0≤B ∧ ∀ t, T≤t →
      ‖iteratedDeriv k (fun t => spectralParameterState q Y Z t i) t‖≤B*Real.exp (C*t) := by
    obtain ⟨C,B,T,hC,hB,_,hh⟩ := spectralParameter_derivatives_exponential_bound
      ν νp νm eta m q Y Z L U M hM hq hY hZ hbq hbY hbZ i k
    exact ⟨C,B,T,hC,hB,hh⟩
  constructor
  · intro k hk
    apply radial_arbitrary_approximation_positive_derivative_decay
      (fun t => (Z t).1.1) (fun j => (P j).1) L hs.fst.fst _ _ k hk
    · intro j
      simpa only [spectralParameterState_six] using hg 6 j
    · intro J
      obtain ⟨A,T,hA,hAT⟩ := happrox J
      exact ⟨J,le_rfl,A,T,hA,fun t ht => (hAT t ht).1⟩
  · intro k hk
    apply radial_arbitrary_approximation_positive_derivative_decay
      (fun t => (Z t).2.1) (fun j => (P j).2) L hs.snd.fst _ _ k hk
    · intro j
      simpa only [spectralParameterState_eight] using hg 8 j
    · intro J
      obtain ⟨A,T,hA,hAT⟩ := happrox J
      exact ⟨J,le_rfl,A,T,hA,fun t ht => (hAT t ht).2⟩

theorem HasLogJetBound.of_bounded_positive_decay (f : ℝ → ℂ) (L U M : ℝ)
    (hM : 0≤M) (hf : ContDiffOn ℝ ∞ f (Ioi L))
    (hb : ∀ t, U≤t → ‖f t‖≤M)
    (hd : ∀ k : ℕ, 0<k → ∃ A : ℝ, 0≤A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k f t‖≤A*Real.exp (-2*t)) : HasLogJetBound 0 f := by
  refine ⟨⟨L,hf⟩,?_⟩
  intro k
  cases k with
  | zero =>
      refine ⟨M,hM,?_⟩
      filter_upwards [eventually_ge_atTop U] with t ht
      simpa only [iteratedDeriv_zero,zero_mul,Real.exp_zero,mul_one] using hb t ht
  | succ k =>
      obtain ⟨A,hA,hh⟩ := hd (k+1) (by omega)
      refine ⟨A,hA,?_⟩
      filter_upwards [hh,eventually_ge_atTop (0 : ℝ)] with t ht ht₀
      simpa only [zero_mul,Real.exp_zero,mul_one] using ht.trans
        (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (by linarith)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalParameterLogJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual canonical parameter derivative has bounded normalized jets. -/

open Set Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_circular_parameter_logJets (ν η b : ℂ) (n : ℕ) (hn : 1≤n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ) :
    HasLogJetBound 0 (fun t => (deriv (fun lam => Y lam t) z).1.1) ∧
    HasLogJetBound 0 (fun t => (deriv (fun lam => Y lam t) z).2.1) := by
  let q := radialExteriorCanonical ν n b L
  let D := fun t => deriv (fun lam => Y lam t) z
  let νp := ν-2*z
  let νm := star ν-2*z
  let L₀ := max L 0
  have hq (t : ℝ) (ht : L₀<t) : HasDerivAt q (radialExteriorODEField ν n t (q t)) t :=
    ((radialExteriorCanonical_spec hX).2.2 t ((le_max_left L 0).trans ht.le)).2
  have hYe (t : ℝ) (ht : L₀<t) : HasDerivAt (Y z)
      (circularLeadingField t (Y z t)+circularBoundedField νp νm η n (q t).1 (Y z t)) t :=
    hY.1 z t ((le_max_right L 0).trans ht.le)
  have hDe (t : ℝ) (ht : L₀<t) : HasDerivAt D
      (circularLeadingField t (D t)+circularBoundedField νp νm η n (q t).1 (D t)+
        circularPointSlopeCLM νp νm 0 (Y z t)) t := by
    have h := canonical_circular_parameter_equation ν η b n hn L hX hb c Y hY z t
      ((le_max_right L 0).trans_lt ht)
    rw [circularPointSlope_shift] at h
    exact h
  let Mq := ‖(b,(0 : ℂ))‖+1
  let MY := ‖((c.1,(0 : ℂ)),(c.2,(0 : ℂ)))‖+1
  obtain ⟨Uq,hUq⟩ := eventually_atTop.mp
    ((radialExteriorCanonical_spec hX).2.1.tendsto.norm.eventually
      (gt_mem_nhds (show ‖(b,(0 : ℂ))‖<Mq by dsimp only [Mq] <;> linarith)))
  obtain ⟨UY,hUY⟩ := eventually_atTop.mp
    ((hY.2.1 z).norm.eventually
      (gt_mem_nhds (show ‖((c.1,(0 : ℂ)),(c.2,(0 : ℂ)))‖<MY by dsimp only [MY] <;> linarith)))
  obtain ⟨C,hC⟩ := canonical_circular_parameter_bounded ν η b n hn L hX hb c Y hY z
  let M := max Mq (max MY C)
  let U := max 0 (max Uq UY)
  have hM : 0≤M := (by dsimp only [Mq]; positivity : 0≤Mq).trans (le_max_left _ _)
  have hbq (t : ℝ) (ht : U≤t) : ‖q t‖≤M :=
    (hUq t (((le_max_left Uq UY).trans (le_max_right 0 _)).trans ht)).le.trans (le_max_left _ _)
  have hbY (t : ℝ) (ht : U≤t) : ‖Y z t‖≤M :=
    (hUY t (((le_max_right Uq UY).trans (le_max_right 0 _)).trans ht)).le.trans
      ((le_max_left MY C).trans (le_max_right _ _))
  have hbD (t : ℝ) (ht : U≤t) : ‖D t‖≤M :=
    (hC t ((le_max_left 0 _).trans ht)).trans
      ((le_max_right MY C).trans (le_max_right _ _))
  obtain ⟨P,hP⟩ := canonical_parameter_polynomial_approximation ν η b n hn L hX hb c Y hY z
  have hpos := spectralParameter_positive_derivatives ν νp νm η n q (Y z) D L₀ U M hM
    hq hYe hDe hbq hbY hbD P (by
      intro J
      obtain ⟨A,hA,hAT⟩ := hP J
      exact ⟨A,0,hA,hAT⟩)
  have hs := spectralParameter_solution_contDiffOn ν νp νm η n q (Y z) D L₀ hq hYe hDe
  exact ⟨HasLogJetBound.of_bounded_positive_decay _ L₀ U M hM hs.fst.fst
      (fun t ht => (norm_fst_le _).trans ((norm_fst_le _).trans (hbD t ht))) hpos.1,
    HasLogJetBound.of_bounded_positive_decay _ L₀ U M hM hs.snd.fst
      (fun t ht => (norm_fst_le _).trans ((norm_snd_le _).trans (hbD t ht))) hpos.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterShearLogJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical parameter shear costs an arbitrarily small positive exponent. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem HasLogJetBound.identity (σ : ℝ) (hσ : 0 < σ) :
    HasLogJetBound σ (fun t : ℝ => t) := by
  refine ⟨⟨0,contDiffOn_id⟩,?_⟩
  intro k
  by_cases hk : k=0
  · subst k
    refine ⟨σ⁻¹,inv_nonneg.mpr hσ.le,?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [iteratedDeriv_zero,Real.norm_eq_abs,abs_of_nonneg ht]
    have hh : σ*t ≤ Real.exp (σ*t) := by linarith [Real.add_one_le_exp (σ*t)]
    calc
      t = σ⁻¹*(σ*t) := by field_simp
      _ ≤ σ⁻¹*Real.exp (σ*t) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hσ.le)
  · by_cases hk₁ : k=1
    · subst k
      refine ⟨1,zero_le_one,?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa only [iteratedDeriv_fun_id,ite_false, if_false,ite_true, if_true,one_ne_zero,norm_one,one_mul] using
        (Real.one_le_exp_iff.mpr (mul_nonneg hσ.le ht))
    · refine ⟨0,le_rfl,Filter.Eventually.of_forall ?_⟩
      intro t
      simp only [iteratedDeriv_fun_id,hk,hk₁,ite_false, if_false,norm_zero,zero_mul,le_refl]

theorem HasLogJetBound.parameterShear {f g : ℝ → ℂ}
    (hf : HasLogJetBound 0 f) (hg : HasLogJetBound 0 g)
    (σ : ℝ) (hσ : 0 < σ) :
    HasLogJetBound σ (fun t => f t-2*(t : ℂ)*g t) := by
  have hid : HasLogJetBound σ (fun t : ℝ => (t : ℂ)) :=
    (HasLogJetBound.identity σ hσ).map Complex.ofRealCLM
  have hmul : HasLogJetBound σ (fun t => 2*(t : ℂ)*g t) := by
    simpa only [add_zero] using (hid.const_mul 2).mul hg
  exact (hf.mono hσ.le).sub hmul

theorem homogeneousNormalizedEuler_bound_order (ν : ℂ) (f : ℝ → ℂ) (σ : ℝ)
    (hf : HasLogJetBound σ f) (n : ℕ) :
    HasLogJetBound σ (homogeneousNormalizedEuler ν f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.deriv.add (ih.const_mul _)

theorem canonical_parameterShear_value_logJets (ν η b : ℂ) (n : ℕ) (hn : 1≤n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ)
    (σ : ℝ) (hσ : 0 < σ) :
    HasLogJetBound σ (fun t =>
      (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).1.1) ∧
    HasLogJetBound σ (fun t =>
      (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).2.1) := by
  have hD := canonical_circular_parameter_logJets ν η b n hn L hX hb c Y hY z
  have hV := homogeneous_canonical_circular_value_logJets ν (ν-2*z) (star ν-2*z)
    η b n L hX (Y z) c (hY.1 z) (hY.2.1 z) (hY.2.2.2 z)
  simpa only [circularParameterShear,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,sub_zero] using
    And.intro (hD.1.parameterShear hV.1 σ hσ) (hD.2.parameterShear hV.2 σ hσ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailEulerPhysical
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Falling Euler derivatives on a tail only require smoothness on that tail. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "V" => ℂ × ℂ

theorem homogeneousPair_iteratedDeriv_smooth_tail (U : ℝ → V) (R : ℝ)
    (hU : ContDiffOn ℝ ∞ U (Ioi R)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n U) (Ioi R) := by
  induction n with
  | zero => simpa using hU
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

theorem homogeneousEulerDeriv_physical_tail (U : ℝ → V) (L : ℝ)
    (hU : ContDiffOn ℝ ∞ U (Ioi (Real.exp L))) (n : ℕ) (t : ℝ) (ht : L<t) :
    homogeneousEulerDeriv (fun s => U (Real.exp s)) n t =
      Real.exp ((n : ℝ)*t) • iteratedDeriv n U (Real.exp t) := by
  induction n generalizing t with
  | zero => simp [homogeneousEulerDeriv]
  | succ n ih =>
      have heq : homogeneousEulerDeriv (fun s => U (Real.exp s)) n =ᶠ[𝓝 t]
          (fun s => Real.exp ((n : ℝ)*s) • iteratedDeriv n U (Real.exp s)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih s hs
      have het : Real.exp L < Real.exp t := Real.exp_lt_exp.mpr ht
      have hUn : HasDerivAt (iteratedDeriv n U) (iteratedDeriv (n+1) U (Real.exp t))
          (Real.exp t) := by
        rw [iteratedDeriv_succ]
        exact (((homogeneousPair_iteratedDeriv_smooth_tail U (Real.exp L) hU n) _ het).contDiffAt
          (Ioi_mem_nhds het)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hUt : HasDerivAt (fun s => iteratedDeriv n U (Real.exp s))
          (Real.exp t • iteratedDeriv (n+1) U (Real.exp t)) t :=
        hUn.scomp t (Real.hasDerivAt_exp t)
      have hweight : HasDerivAt (fun s : ℝ => Real.exp ((n : ℝ)*s))
          ((n : ℝ)*Real.exp ((n : ℝ)*t)) t := by
        convert ((hasDerivAt_id t).const_mul (n : ℝ)).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
      have hh := hweight.smul hUt
      have hd := hh.congr_of_eventuallyEq heq
      change deriv (homogeneousEulerDeriv (fun s => U (Real.exp s)) n) t -
        (n : ℝ) • homogeneousEulerDeriv (fun s => U (Real.exp s)) n t = _
      rw [hd.deriv,ih t ht]
      simp only [smul_smul]
      have hexp : Real.exp ((n : ℝ)*t)*Real.exp t=Real.exp (((n+1 : ℕ) : ℝ)*t) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailPowerBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounds for every physical radial derivative from the normalized logarithmic jets. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralPowerValues_smooth (νp νm : ℂ) (f g : ℝ → ℂ) (L : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ioi L)) (hg : ContDiffOn ℝ ∞ g (Ioi L)) :
    ContDiffOn ℝ ∞ (spectralPowerValues νp νm f g) (Ioi (Real.exp L)) := by
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi (Real.exp L)) :=
    Real.contDiffOn_log.mono (fun r hr => (lt_trans (Real.exp_pos L) hr).ne')
  have hmap : MapsTo Real.log (Ioi (Real.exp L)) (Ioi L) := by
    intro r hr
    simpa only [mem_Ioi,Real.log_exp] using
      Real.log_lt_log (Real.exp_pos L) hr
  have hfp := hf.comp hlog hmap
  have hgp := hg.comp hlog hmap
  have hEp : ContDiffOn ℝ ∞ (fun r : ℝ => Complex.exp (νp*(Real.log r : ℂ)))
      (Ioi (Real.exp L)) :=
    Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog))
  have hEm : ContDiffOn ℝ ∞ (fun r : ℝ => Complex.exp (νm*(Real.log r : ℂ)))
      (Ioi (Real.exp L)) :=
    Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog))
  exact (hEp.mul hfp).prodMk (hEm.mul hgp)

theorem spectralPowerValues_derivative_bound (νp νm : ℂ) (hsame : νp.re=νm.re)
    (f g : ℝ → ℂ) (σ : ℝ) (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g)
    (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ r in atTop,
      ‖iteratedDeriv n (spectralPowerValues νp νm f g) r‖ ≤
        C*r^(νp.re+σ-(n : ℝ)) := by
  obtain ⟨Lf,hfs⟩ := hf.smooth
  obtain ⟨Lg,hgs⟩ := hg.smooth
  let L := max Lf Lg
  have hfl := hfs.mono (Ioi_subset_Ioi (le_max_left Lf Lg))
  have hgl := hgs.mono (Ioi_subset_Ioi (le_max_right Lf Lg))
  have hU := spectralPowerValues_smooth νp νm f g L hfl hgl
  have hE := (homogeneousNormalizedEuler_bound_order νp f σ hf n).pair
    (homogeneousNormalizedEuler_bound_order νm g σ hg n)
  obtain ⟨C,hC,hbound⟩ := hE.bound 0
  refine ⟨C,hC,?_⟩
  have hlogbound := Real.tendsto_log_atTop.eventually hbound
  filter_upwards [hlogbound,eventually_gt_atTop (Real.exp L)] with r hr hrL
  have hr₀ : 0 < r := (Real.exp_pos L).trans hrL
  have ht : L<Real.log r := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos L) hrL
  let t := Real.log r
  have hphys := homogeneousEulerDeriv_physical_tail (spectralPowerValues νp νm f g) L hU n t ht
  have heq : (fun s => spectralPowerValues νp νm f g (Real.exp s))=
      homogeneousPhysicalLogColumn νp νm f g := by
    funext s
    simp only [spectralPowerValues,Real.log_exp]
  rw [heq,homogeneousPhysicalLogColumn_euler νp νm f g L hfl hgl n t ht] at hphys
  have hnp : ‖Complex.exp (νp*(t : ℂ))‖=Real.exp (νp.re*t) := by
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hnm : ‖Complex.exp (νm*(t : ℂ))‖=Real.exp (νp.re*t) := by
    simpa only [hsame] using (show ‖Complex.exp (νm*(t : ℂ))‖=Real.exp (νm.re*t) by
      simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero])
  have hn := congrArg norm hphys
  rw [homogeneousDiagonal_norm _ _ _ (Real.exp_pos _).le hnp hnm,norm_smul,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hn
  simp only [iteratedDeriv_zero] at hr
  have hr' : ‖homogeneousNormalizedEulerColumn νp νm f g n t‖≤C*Real.exp (σ*t) := hr
  have hprod : Real.exp ((n : ℝ)*t)*
      ‖iteratedDeriv n (spectralPowerValues νp νm f g) (Real.exp t)‖ ≤
      C*Real.exp ((νp.re+σ)*t) := by
    rw [← hn]
    calc
      _ ≤ Real.exp (νp.re*t)*(C*Real.exp (σ*t)) :=
        mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le
      _ = _ := by rw [add_mul,Real.exp_add]; ring
  have hout : ‖iteratedDeriv n (spectralPowerValues νp νm f g) (Real.exp t)‖ ≤
      C*Real.exp ((νp.re+σ-(n : ℝ))*t) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos ((n : ℝ)*t))).mp
    calc
      _ ≤ C*Real.exp ((νp.re+σ)*t) := by simpa only [mul_comm] using hprod
      _ = _ := by
        calc
          C*Real.exp ((νp.re+σ)*t) =
              C*Real.exp ((n : ℝ)*t+(νp.re+σ-(n : ℝ))*t) := by congr 2; ring
          _ = _ := by rw [Real.exp_add]; ring
  simpa only [t,Real.exp_log hr₀,Real.rpow_def_of_pos hr₀,mul_comm] using hout

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalParameterPower
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual parameter derivatives of the outgoing values have the required radial powers. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonicalPhysicalParameterValues_eq (ν η b : ℂ) (n : ℕ) (L : ℝ)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ)
    (r : ℝ) (hr : 1 < r) :
    canonicalPhysicalParameterValues ν Y z r =
      spectralPowerValues (ν-2*z) (star ν-2*z)
        (fun t => (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).1.1)
        (fun t => (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).2.1) r := by
  have hp := spectralPhysicalPair_hasParameterDerivAt ν (star ν) z Y
    (fun t => deriv (fun lam => Y lam t) z) r
    (hY.2.2.1 z (Real.log r) (Real.log_pos hr).le).differentiableAt.hasDerivAt
  rw [canonicalPhysicalParameterValues,hp.deriv]
  rfl

theorem canonicalPhysicalParameterValues_derivative_bound (ν η b : ℂ) (n : ℕ) (hn : 1≤n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ)
    (σ : ℝ) (hσ : 0<σ) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ r in atTop,
      ‖iteratedDeriv N (canonicalPhysicalParameterValues ν Y z) r‖ ≤
        C*r^(ν.re-2*z.re+σ-(N : ℝ)) := by
  let f := fun t => (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).1.1
  let g := fun t => (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).2.1
  have hj := canonical_parameterShear_value_logJets ν η b n hn L hX hb c Y hY z σ hσ
  have hsame : (ν-2*z).re=(star ν-2*z).re := by simp
  obtain ⟨C,hC,hbd⟩ := spectralPowerValues_derivative_bound (ν-2*z) (star ν-2*z)
    hsame f g σ hj.1 hj.2 N
  refine ⟨C,hC,?_⟩
  filter_upwards [hbd,eventually_gt_atTop (1 : ℝ)] with r hr hr₁
  have heq : canonicalPhysicalParameterValues ν Y z =ᶠ[𝓝 r]
      spectralPowerValues (ν-2*z) (star ν-2*z) f g := by
    filter_upwards [Ioi_mem_nhds hr₁] with s hs
    exact canonicalPhysicalParameterValues_eq ν η b n L c Y hY z s hs
  rw [heq.iteratedDeriv_eq N]
  simpa only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero] using hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailWeightedL2
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A strict physical power bound gives finite weighted top energy on a tail. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
local notation "V" => ℂ × ℂ

theorem spectral_tail_top_integrable (U : ℝ → V) (N : ℕ) (R s : ℝ)
    (hU : ContDiffOn ℝ ∞ U (Ioi R)) (hs : 11+2*s < -1)
    (hb : ∃ C : ℝ, 0≤C ∧ ∀ᶠ r in atTop, ‖iteratedDeriv N U r‖≤C*r^s) :
    ∃ T : ℝ, R<T ∧ 1<T ∧
      IntegrableOn (fun r => r^11*‖iteratedDeriv N U r‖^2) (Ioi T) := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨B,hB⟩ := eventually_atTop.mp hb
  let T := max R (max B 1)+1
  have hRT : R<T := by dsimp only [T] <;> linarith [le_max_left R (max B 1)]
  have hBT : B<T := by dsimp only [T] <;> linarith [(le_max_left B 1).trans (le_max_right R (max B 1))]
  have hT : 1<T := by dsimp only [T] <;> linarith [(le_max_right B 1).trans (le_max_right R (max B 1))]
  have hT₀ : 0<T := lt_trans zero_lt_one hT
  have hc := (homogeneousPair_iteratedDeriv_smooth_tail U R hU N).continuousOn
  have hcT : ContinuousOn (fun r : ℝ => r^11*‖iteratedDeriv N U r‖^2) (Ioi T) :=
    (continuousOn_id.pow 11).mul
      (((hc.mono (Ioi_subset_Ioi hRT.le)).norm).pow 2)
  refine ⟨T,hRT,hT,?_⟩
  have hi := (integrableOn_Ioi_rpow_of_lt hs hT₀).const_mul (C^2)
  apply hi.mono' (hcT.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ : 0 < r := hT₀.trans hr
  have hp : r^(11+2*s)=r^11*(r^s)^2 := by
    rw [Real.rpow_add hr₀,show (2 : ℝ)*s=s*2 by ring,Real.rpow_mul hr₀.le]
    norm_num
  have hsq := pow_le_pow_left₀ (norm_nonneg (iteratedDeriv N U r))
    (hB r (hBT.le.trans hr.le)) 2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hp]
  calc
    _ ≤ r^11*(C*r^s)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

theorem spectralPowerValues_top_integrable (νp νm : ℂ) (hsame : νp.re=νm.re)
    (f g : ℝ → ℂ) (σ : ℝ) (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g)
    (N : ℕ) (hs : 11+2*(νp.re+σ-(N : ℝ)) < -1) :
    ∃ T : ℝ, 1<T ∧
      IntegrableOn (fun r => r^11*‖iteratedDeriv N (spectralPowerValues νp νm f g) r‖^2)
        (Ioi T) := by
  obtain ⟨Lf,hfs⟩ := hf.smooth
  obtain ⟨Lg,hgs⟩ := hg.smooth
  have hU := spectralPowerValues_smooth νp νm f g (max Lf Lg)
    (hfs.mono (Ioi_subset_Ioi (le_max_left _ _)))
    (hgs.mono (Ioi_subset_Ioi (le_max_right _ _)))
  obtain ⟨T,_,hT,hi⟩ := spectral_tail_top_integrable _ N _ _ hU hs
    (spectralPowerValues_derivative_bound νp νm hsame f g σ hf hg N)
  exact ⟨T,hT,hi⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalParameterL2
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The differentiated canonical outgoing values have finite weighted top energy. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonicalPhysicalParameterValues_top_integrable (ν η b : ℂ) (n : ℕ) (hn : 1≤n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ)
    (σ : ℝ) (hσ : 0<σ) (N : ℕ)
    (hs : 11+2*(ν.re-2*z.re+σ-(N : ℝ)) < -1) :
    ∃ T : ℝ, 1<T ∧ IntegrableOn
      (fun r => r^11*‖iteratedDeriv N (canonicalPhysicalParameterValues ν Y z) r‖^2) (Ioi T) := by
  let f := fun t => (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).1.1
  let g := fun t => (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).2.1
  have hj := canonical_parameterShear_value_logJets ν η b n hn L hX hb c Y hY z σ hσ
  have hsame : (ν-2*z).re=(star ν-2*z).re := by simp
  have hs' : 11+2*((ν-2*z).re+σ-(N : ℝ)) < -1 := by
    simpa only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
      zero_mul,sub_zero] using hs
  obtain ⟨T,hT,hi⟩ := spectralPowerValues_top_integrable (ν-2*z) (star ν-2*z)
    hsame f g σ hj.1 hj.2 N hs'
  refine ⟨T,hT,hi.congr_fun ?_ measurableSet_Ioi⟩
  intro r hr
  have hr₁ : 1 < r := hT.trans hr
  have heq : canonicalPhysicalParameterValues ν Y z =ᶠ[𝓝 r]
      spectralPowerValues (ν-2*z) (star ν-2*z) f g := by
    filter_upwards [Ioi_mem_nhds hr₁] with s hs
    exact canonicalPhysicalParameterValues_eq ν η b n L c Y hY z s hs
  dsimp only
  rw [heq.iteratedDeriv_eq N]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalParameterL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing parameter derivative has finite top energy in the counting half-plane. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialCanonicalParameter_top_integrable (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta : ℂ) (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) c Y)
    (lam : ℂ) (hhalf : -(1/32 : ℝ)≤lam.re) (N : ℕ) (hN : 7≤N) :
    ∃ T : ℝ, 1<T ∧ IntegrableOn
      (fun r => r^11*‖iteratedDeriv N
        (canonicalPhysicalParameterValues (radialShootingNu (n+radialInnerShootingThreshold) z) Y lam) r‖^2)
      (Ioi T) := by
  have ha := radialShootingA_positive n z
  have hν : (radialShootingNu (n+radialInnerShootingThreshold) z).re =
      -2*radialShootingA n := by
    rw [radialShootingNu_physical]
    simp only [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,Complex.I_re,Complex.I_im]
    ring
  have hNr : (7 : ℝ)≤N := by exact_mod_cast hN
  have hexp : 11+2*((radialShootingNu (n+radialInnerShootingThreshold) z).re-
      2*lam.re+1/4-(N : ℝ)) < -1 := by rw [hν]; linarith
  exact canonicalPhysicalParameterValues_top_integrable _ eta _ _
    (by have h := radialShootingInner_power_pos n (profileMatchingParameter z); omega)
    _ hX (radialShootingM_ne_zero z) c Y hY lam (1/4) (by norm_num) N hexp

theorem radialCanonicalParameter_eventually_bounded (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta : ℂ) (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) c Y)
    (lam : ℂ) (hlam : 0≤lam.re) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ r in atTop,
      ‖canonicalPhysicalParameterValues (radialShootingNu (n+radialInnerShootingThreshold) z) Y lam r‖≤C := by
  have ha := radialShootingA_positive n z
  have hν : (radialShootingNu (n+radialInnerShootingThreshold) z).re =
      -2*radialShootingA n := by
    rw [radialShootingNu_physical]
    simp only [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,Complex.I_re,Complex.I_im]
    ring
  obtain ⟨C,hC,hbound⟩ := canonicalPhysicalParameterValues_derivative_bound _ eta _ _
    (by have h := radialShootingInner_power_pos n (profileMatchingParameter z); omega)
    _ hX (radialShootingM_ne_zero z) c Y hY lam (radialShootingA n) ha 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1 : ℝ)] with r hr hr₁
  simp only [iteratedDeriv_zero,Nat.cast_zero,sub_zero,hν] at hr
  exact hr.trans (mul_le_of_le_one_right hC
    (Real.rpow_le_one_of_one_le_of_nonpos hr₁ (by linarith)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalParameterSmooth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smoothness of the physical parameter values on a sufficiently large exterior interval. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonicalPhysicalParameterValues_smooth_tail (ν η b : ℂ) (n : ℕ) (hn : 1≤n)
    (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn ν η b n L c Y) (z : ℂ) :
    ∃ R : ℝ, 1<R ∧ ContDiffOn ℝ ∞ (canonicalPhysicalParameterValues ν Y z) (Ioi R) := by
  let f := fun t => (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).1.1
  let g := fun t => (circularParameterShear t (Y z t) (deriv (fun lam => Y lam t) z)).2.1
  have hj := canonical_parameterShear_value_logJets ν η b n hn L hX hb c Y hY z 1 zero_lt_one
  obtain ⟨Lf,hfs⟩ := hj.1.smooth
  obtain ⟨Lg,hgs⟩ := hj.2.smooth
  let T := max Lf Lg
  let R := max (Real.exp T) 1+1
  have hR : 1<R := by dsimp only [R] <;> linarith [le_max_right (Real.exp T) 1]
  have hER : Real.exp T≤R := by dsimp only [R] <;> linarith [le_max_left (Real.exp T) 1]
  have hp := spectralPowerValues_smooth (ν-2*z) (star ν-2*z) f g T
    (hfs.mono (Ioi_subset_Ioi (le_max_left _ _)))
    (hgs.mono (Ioi_subset_Ioi (le_max_right _ _)))
  refine ⟨R,hR,(hp.mono (Ioi_subset_Ioi hER)).congr ?_⟩
  intro r hr
  exact canonicalPhysicalParameterValues_eq ν η b n L c Y hY z r (hR.trans hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailEnergyOperations
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted top energy is preserved by subtracting an outgoing parameter correction. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
local notation "V" => ℂ × ℂ

theorem spectralWeighted_square_sub_integrable (u v : ℝ → V) (R : ℝ) (hR : 0≤R)
    (hcU : ContinuousOn u (Ioi R)) (hcV : ContinuousOn v (Ioi R))
    (hu : IntegrableOn (fun r => r^11*‖u r‖^2) (Ioi R))
    (hv : IntegrableOn (fun r => r^11*‖v r‖^2) (Ioi R)) :
    IntegrableOn (fun r => r^11*‖u r-v r‖^2) (Ioi R) := by
  have hmajor := (hu.add hv).const_mul (2 : ℝ)
  apply hmajor.mono'
    (((continuousOn_id.pow 11).mul ((hcU.sub hcV).norm.pow 2)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ : 0 ≤ r := hR.trans hr.le
  have hsq : ‖u r-v r‖^2 ≤ 2*(‖u r‖^2+‖v r‖^2) := by
    have h := norm_sub_le (u r) (v r)
    have hnorm := norm_nonneg (u r-v r)
    nlinarith [sq_nonneg (‖u r‖-‖v r‖)]
  change ‖(r^11*‖u r-v r‖^2 : ℝ)‖ ≤ 2*(r^11*‖u r‖^2+r^11*‖v r‖^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hr₀ 11) (sq_nonneg ‖u r-v r‖))]
  calc
    _ ≤ r^11*(2*(‖u r‖^2+‖v r‖^2)) :=
      mul_le_mul_of_nonneg_left hsq (pow_nonneg hr₀ _)
    _ = _ := by ring

theorem spectralWeighted_square_smul_integrable (u : ℝ → V) (R : ℝ) (c : ℂ)
    (hu : IntegrableOn (fun r => r^11*‖u r‖^2) (Ioi R)) :
    IntegrableOn (fun r => r^11*‖c • u r‖^2) (Ioi R) := by
  have hi : IntegrableOn (fun r => ‖c‖^2*(r^11*‖u r‖^2)) (Ioi R) := hu.const_mul _
  apply hi.congr_fun _ measurableSet_Ioi
  intro r _
  dsimp only
  rw [norm_smul,mul_pow]
  ring

theorem spectralWeighted_top_sub_integrable (u v : ℝ → V) (R : ℝ) (hR : 0≤R) (N : ℕ)
    (hcU : ContDiffOn ℝ ∞ u (Ioi R)) (hcV : ContDiffOn ℝ ∞ v (Ioi R))
    (hu : IntegrableOn (fun r => r^11*‖iteratedDeriv N u r‖^2) (Ioi R))
    (hv : IntegrableOn (fun r => r^11*‖iteratedDeriv N v r‖^2) (Ioi R)) :
    IntegrableOn (fun r => r^11*‖iteratedDeriv N (fun s => u s-v s) r‖^2) (Ioi R) := by
  have hi := spectralWeighted_square_sub_integrable (iteratedDeriv N u) (iteratedDeriv N v) R hR
    (homogeneousPair_iteratedDeriv_smooth_tail u R hcU N).continuousOn
    (homogeneousPair_iteratedDeriv_smooth_tail v R hcV N).continuousOn hu hv
  apply hi.congr_fun _ measurableSet_Ioi
  intro r hr
  dsimp only
  rw [iteratedDeriv_fun_sub
    (((hcU r hr).contDiffAt (Ioi_mem_nhds hr)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (((hcV r hr).contDiffAt (Ioi_mem_nhds hr)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailEnergyLinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite linear combinations preserve the weighted top energy on a tail. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
local notation "V" => ℂ × ℂ

theorem spectralWeighted_top_smul_integrable (u : ℝ → V) (R : ℝ) (N : ℕ) (c : ℂ)
    (hu : IntegrableOn (fun r => r^11*‖iteratedDeriv N u r‖^2) (Ioi R)) :
    IntegrableOn (fun r => r^11*‖iteratedDeriv N (fun s => c • u s) r‖^2) (Ioi R) := by
  simpa only [iteratedDeriv_fun_const_smul_field] using
    spectralWeighted_square_smul_integrable (iteratedDeriv N u) R c hu

theorem spectralWeighted_top_add_integrable (u v : ℝ → V) (R : ℝ) (hR : 0≤R) (N : ℕ)
    (hcU : ContDiffOn ℝ ∞ u (Ioi R)) (hcV : ContDiffOn ℝ ∞ v (Ioi R))
    (hu : IntegrableOn (fun r => r^11*‖iteratedDeriv N u r‖^2) (Ioi R))
    (hv : IntegrableOn (fun r => r^11*‖iteratedDeriv N v r‖^2) (Ioi R)) :
    IntegrableOn (fun r => r^11*‖iteratedDeriv N (fun s => u s+v s) r‖^2) (Ioi R) := by
  have hn := spectralWeighted_top_smul_integrable v R N (-1) hv
  have hh := spectralWeighted_top_sub_integrable u (fun s => (-1 : ℂ) • v s) R hR N
    hcU (hcV.const_smul (-1 : ℂ)) hu hn
  simpa only [neg_one_smul,sub_neg_eq_add] using hh

theorem spectralWeighted_top_combination_integrable (u v : ℝ → V)
    (R : ℝ) (hR : 0≤R) (N : ℕ) (a b : ℂ)
    (hcU : ContDiffOn ℝ ∞ u (Ioi R)) (hcV : ContDiffOn ℝ ∞ v (Ioi R))
    (hu : IntegrableOn (fun r => r^11*‖iteratedDeriv N u r‖^2) (Ioi R))
    (hv : IntegrableOn (fun r => r^11*‖iteratedDeriv N v r‖^2) (Ioi R)) :
    IntegrableOn (fun r => r^11*‖iteratedDeriv N (fun s => a • u s+b • v s) r‖^2) (Ioi R) :=
  spectralWeighted_top_add_integrable _ _ R hR N (hcU.const_smul a) (hcV.const_smul b)
    (spectralWeighted_top_smul_integrable u R N a hu)
    (spectralWeighted_top_smul_integrable v R N b hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalParameterCombination
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed combination of the actual parameter columns is an admissible tail correction. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonicalParameterStateCombination_value (ν : ℂ)
    (Y Z : ℂ → ℝ → E₄) (lam : ℂ) (c : ℂ × ℂ) (r : ℝ) :
    spectralPhysicalValueMap (canonicalParameterStateCombination ν Y Z lam c r)=
      canonicalParameterValueCombination ν Y Z lam c r := by
  simp only [canonicalParameterStateCombination,map_add,map_smul]
  rfl

theorem radialCanonicalParameter_combination_tail (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta : ℂ) (Y Z : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1,0) Y)
    (hZ : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0,1) Z)
    (lam : ℂ) (hlam : 0≤lam.re) (N : ℕ) (hN : 7≤N) (c : ℂ × ℂ) (R : ℝ) :
    let W := canonicalParameterValueCombination
      (radialShootingNu (n+radialInnerShootingThreshold) z) Y Z lam c
    ∃ T : ℝ, R<T ∧ innerBoundaryRadius<T ∧ ContDiffOn ℝ ∞ W (Ioi T) ∧
      (∃ M : ℝ, 0≤M ∧ ∀ r, T ≤ r → ‖W r‖≤M) ∧
      IntegrableOn (fun r => r^11*‖iteratedDeriv N W r‖^2) (Ioi T) := by
  intro W
  let ν := radialShootingNu (n+radialInnerShootingThreshold) z
  have hn : 1≤n+radialInnerShootingThreshold := by
    have h := radialShootingInner_power_pos n (profileMatchingParameter z)
    omega
  have hhalf : -(1/32 : ℝ)≤lam.re := by linarith
  obtain ⟨Sy,_,hYs⟩ := canonicalPhysicalParameterValues_smooth_tail ν eta _ _ hn _ hX
    (radialShootingM_ne_zero z) (1,0) Y hY lam
  obtain ⟨Sz,_,hZs⟩ := canonicalPhysicalParameterValues_smooth_tail ν eta _ _ hn _ hX
    (radialShootingM_ne_zero z) (0,1) Z hZ lam
  obtain ⟨Ey,_,hYi⟩ := radialCanonicalParameter_top_integrable n z hX eta (1,0) Y hY lam hhalf N hN
  obtain ⟨Ez,_,hZi⟩ := radialCanonicalParameter_top_integrable n z hX eta (0,1) Z hZ lam hhalf N hN
  obtain ⟨Cy,hCy,hYb⟩ := radialCanonicalParameter_eventually_bounded n z hX eta (1,0) Y hY lam hlam
  obtain ⟨Cz,hCz,hZb⟩ := radialCanonicalParameter_eventually_bounded n z hX eta (0,1) Z hZ lam hlam
  have hall : ∀ᶠ r in atTop, R < r ∧ innerBoundaryRadius < r ∧ Sy ≤ r ∧ Sz ≤ r ∧ Ey ≤ r ∧ Ez ≤ r ∧
      ‖canonicalPhysicalParameterValues ν Y lam r‖≤Cy ∧
      ‖canonicalPhysicalParameterValues ν Z lam r‖≤Cz := by
    filter_upwards [eventually_gt_atTop R,eventually_gt_atTop innerBoundaryRadius,
      eventually_ge_atTop Sy,eventually_ge_atTop Sz,eventually_ge_atTop Ey,eventually_ge_atTop Ez,
      hYb,hZb] with r hr hi hsy hsz hey hez hy hz
    exact ⟨hr,hi,hsy,hsz,hey,hez,hy,hz⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp hall
  obtain ⟨hRT,hiT,hsy,hsz,hey,hez,_,_⟩ := hT T le_rfl
  have hYsT := hYs.mono (Ioi_subset_Ioi hsy)
  have hZsT := hZs.mono (Ioi_subset_Ioi hsz)
  have hi₀ : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
  have hT₀ : 0≤T := hi₀.le.trans hiT.le
  refine ⟨T,hRT,hiT,(hYsT.const_smul c.1).add (hZsT.const_smul c.2),?_,?_⟩
  · refine ⟨‖c.1‖*Cy+‖c.2‖*Cz,by positivity,?_⟩
    intro r hr
    obtain ⟨_,_,_,_,_,_,hy,hz⟩ := hT r hr
    change ‖c.1 • canonicalPhysicalParameterValues ν Y lam r+
      c.2 • canonicalPhysicalParameterValues ν Z lam r‖ ≤ _
    apply (norm_add_le _ _).trans
    simp only [norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  · exact spectralWeighted_top_combination_integrable _ _ T hT₀ N c.1 c.2 hYsT hZsT
      (hYi.mono_set (Ioi_subset_Ioi hey)) (hZi.mono_set (Ioi_subset_Ioi hez))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailEnergyPair
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Conversion between the two radial channel energies and the pair norm. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
local notation "V" => ℂ × ℂ

theorem spectralWeighted_pair_integrable (U : ℝ → V) (R : ℝ) (hR : 0≤R)
    (hU : ContinuousOn U (Ioi R))
    (hp : IntegrableOn (fun r => r^11*‖(U r).1‖^2) (Ioi R))
    (hm : IntegrableOn (fun r => r^11*‖(U r).2‖^2) (Ioi R)) :
    IntegrableOn (fun r => r^11*‖U r‖^2) (Ioi R) := by
  have hi := radial_pair_energy_integrable (fun r => (U r).1) (fun r => (U r).2) R hp hm
  apply hi.mono' (((continuousOn_id.pow 11).mul (hU.norm.pow 2)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ : 0 ≤ r := hR.trans hr.le
  change ‖(r^11*‖U r‖^2 : ℝ)‖ ≤ r^11*homogeneousPairEnergy ((U r).1,(U r).2)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hr₀ 11) (sq_nonneg ‖U r‖))]
  exact mul_le_mul_of_nonneg_left (homogeneousPairEnergy_lower (U r)) (pow_nonneg hr₀ 11)

theorem spectralWeighted_scalar_of_pair (U : ℝ → V) (f : ℝ → ℂ) (R : ℝ) (hR : 0≤R)
    (hf : ContinuousOn f (Ioi R)) (hb : ∀ r, R < r → ‖f r‖≤‖U r‖)
    (hU : IntegrableOn (fun r => r^11*‖U r‖^2) (Ioi R)) :
    IntegrableOn (fun r => r^11*‖f r‖^2) (Ioi R) := by
  apply hU.mono' (((continuousOn_id.pow 11).mul (hf.norm.pow 2)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ : 0 ≤ r := hR.trans hr.le
  change ‖(r^11*‖f r‖^2 : ℝ)‖ ≤ r^11*‖U r‖^2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hr₀ 11) (sq_nonneg ‖f r‖))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hb r hr) 2) (pow_nonneg hr₀ 11)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalRemainderEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Subtracting the parameter correction preserves the generalized mode's tail energy. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialCanonicalParameter_remainder_energy (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta : ℂ) (Y Z : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1,0) Y)
    (hZ : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0,1) Z)
    (lam : ℂ) (hlam : 0≤lam.re) (N : ℕ) (hN : 7≤N) (c : ℂ × ℂ) (R : ℝ)
    (v w : ℝ → ℂ) (hv : ContDiffOn ℝ ∞ v (Ioi 0)) (hw : ContDiffOn ℝ ∞ w (Ioi 0))
    (hvt : IntegrableOn (fun r => r^11*‖iteratedDeriv N v r‖^2) (Ioi 0))
    (hwt : IntegrableOn (fun r => r^11*‖iteratedDeriv N w r‖^2) (Ioi 0))
    (hb : ∃ M : ℝ, 0≤M ∧ ∀ r, ‖(v r,w r)‖≤M) :
    let H := fun r => (v r,w r)-canonicalParameterValueCombination
      (radialShootingNu (n+radialInnerShootingThreshold) z) Y Z lam c r
    ∃ T : ℝ, R<T ∧ innerBoundaryRadius<T ∧ ContDiffOn ℝ ∞ H (Ioi T) ∧
      (∃ M : ℝ, 0≤M ∧ ∀ r, T ≤ r → ‖H r‖≤M) ∧
      IntegrableOn (fun r => r^11*‖(iteratedDeriv N H r).1‖^2) (Ioi T) ∧
      IntegrableOn (fun r => r^11*‖(iteratedDeriv N H r).2‖^2) (Ioi T) := by
  intro H
  let U := fun r => (v r,w r)
  have hUs : ContDiffOn ℝ ∞ U (Ioi 0) := hv.prodMk hw
  have hUd := (homogeneousPair_iteratedDeriv_smooth_tail U 0 hUs N).continuousOn
  have hUp : IntegrableOn (fun r => r^11*‖(iteratedDeriv N U r).1‖^2) (Ioi 0) := by
    apply hvt.congr_fun _ measurableSet_Ioi
    intro r hr
    dsimp only [U]
    rw [homogeneousPair_iteratedDeriv v w hv hw N r hr]
  have hUm : IntegrableOn (fun r => r^11*‖(iteratedDeriv N U r).2‖^2) (Ioi 0) := by
    apply hwt.congr_fun _ measurableSet_Ioi
    intro r hr
    dsimp only [U]
    rw [homogeneousPair_iteratedDeriv v w hv hw N r hr]
  have hUi := spectralWeighted_pair_integrable (iteratedDeriv N U) 0 le_rfl hUd hUp hUm
  obtain ⟨T,hRT,hiT,hDs,⟨MD,hMD,hDb⟩,hDi⟩ :=
    radialCanonicalParameter_combination_tail n z hX eta Y Z hY hZ lam hlam N hN c R
  have hi₀ : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
  have hT₀ : 0≤T := hi₀.le.trans hiT.le
  have hUsT := hUs.mono (Ioi_subset_Ioi hT₀)
  have hHs : ContDiffOn ℝ ∞ H (Ioi T) := hUsT.sub hDs
  have hHi := spectralWeighted_top_sub_integrable U _ T hT₀ N hUsT hDs
    (hUi.mono_set (Ioi_subset_Ioi hT₀)) hDi
  have hHd := (homogeneousPair_iteratedDeriv_smooth_tail H T hHs N).continuousOn
  refine ⟨T,hRT,hiT,hHs,?_,?_,?_⟩
  · obtain ⟨M,hM,hUb⟩ := hb
    refine ⟨M+MD,add_nonneg hM hMD,?_⟩
    intro r hr
    exact (norm_sub_le _ _).trans (add_le_add (hUb r) (hDb r hr))
  · exact spectralWeighted_scalar_of_pair (iteratedDeriv N H) _ T hT₀ hHd.fst
      (fun r _ => norm_fst_le _) hHi
  · exact spectralWeighted_scalar_of_pair (iteratedDeriv N H) _ T hT₀ hHd.snd
      (fun r _ => norm_snd_le _) hHi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalSourceSubtraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Subtraction of two solutions with the same physical source yields the homogeneous equation. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalCircularField_sub (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (Z W : E₄) :
    spectralPhysicalCircularField νp νm eta m q r (Z-W)=
      spectralPhysicalCircularField νp νm eta m q r Z-
        spectralPhysicalCircularField νp νm eta m q r W := by
  have hh := show spectralPhysicalCircularField νp νm eta m q r (1 • Z+(-1 : ℂ) • W)=
      (1 : ℂ) • spectralPhysicalCircularField νp νm eta m q r Z+
        (-1 : ℂ) • spectralPhysicalCircularField νp νm eta m q r W by
    simp only [spectralPhysicalCircularField_regular,spectralRegularField_add,
      spectralRegularField_smul,one_smul]
  simpa only [one_smul,neg_one_smul,sub_eq_add_neg] using hh

theorem spectralPhysicalSource_subtraction (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (Z W : ℝ → E₄) (S : E₄) (r : ℝ)
    (hZ : HasDerivAt Z (spectralPhysicalCircularField νp νm eta m q r (Z r)+S) r)
    (hW : HasDerivAt W (spectralPhysicalCircularField νp νm eta m q r (W r)+S) r) :
    HasDerivAt (fun s => Z s-W s)
      (spectralPhysicalCircularField νp νm eta m q r (Z r-W r)) r := by
  apply (hZ.sub hW).congr_deriv
  rw [spectralPhysicalCircularField_sub]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalSourceCombination
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Linearity of the actual physical source under outgoing column combinations. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalJordanSource_add (U V : E₄) :
    spectralPhysicalJordanSource (U+V)=spectralPhysicalJordanSource U+spectralPhysicalJordanSource V := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralPhysicalJordanSource,Prod.fst_add,Prod.snd_add,mul_add,zero_add]

theorem spectralPhysicalJordanSource_smul (a : ℂ) (U : E₄) :
    spectralPhysicalJordanSource (a • U)=a • spectralPhysicalJordanSource U := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralPhysicalJordanSource,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero]
  all_goals ring

theorem spectralPhysicalCircularField_add (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (U V : E₄) :
    spectralPhysicalCircularField νp νm eta m q r (U+V)=
      spectralPhysicalCircularField νp νm eta m q r U+
        spectralPhysicalCircularField νp νm eta m q r V := by
  simp only [spectralPhysicalCircularField_regular,spectralRegularField_add]

theorem spectralPhysicalCircularField_smul (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (a : ℂ) (U : E₄) :
    spectralPhysicalCircularField νp νm eta m q r (a • U)=
      a • spectralPhysicalCircularField νp νm eta m q r U := by
  simp only [spectralPhysicalCircularField_regular,spectralRegularField_smul]

theorem spectralPhysicalSource_combination (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (D₁ D₂ : ℝ → E₄) (U₁ U₂ : E₄) (a b : ℂ) (r : ℝ)
    (hD₁ : HasDerivAt D₁ (spectralPhysicalCircularField νp νm eta m q r (D₁ r)+
      spectralPhysicalJordanSource U₁) r)
    (hD₂ : HasDerivAt D₂ (spectralPhysicalCircularField νp νm eta m q r (D₂ r)+
      spectralPhysicalJordanSource U₂) r) :
    HasDerivAt (fun s => a • D₁ s+b • D₂ s)
      (spectralPhysicalCircularField νp νm eta m q r (a • D₁ r+b • D₂ r)+
        spectralPhysicalJordanSource (a • U₁+b • U₂)) r := by
  apply ((hD₁.const_smul a).add (hD₂.const_smul b)).congr_deriv
  simp only [spectralPhysicalCircularField_add,spectralPhysicalCircularField_smul,
    spectralPhysicalJordanSource_add,spectralPhysicalJordanSource_smul,smul_add]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalParameterEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual canonical parameter columns solve the physical inhomogeneous equation. -/

namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialCanonicalParameter_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta lam : ℂ) (c : ℂ × ℂ) (Y : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) c Y)
    (r : ℝ) (hr : innerBoundaryRadius < r) :
    let ν := radialShootingNu (n+radialInnerShootingThreshold) z
    let V := fun la => spectralPhysicalPair (ν-2*la) (star ν-2*la) (Y la)
    HasDerivAt (fun s => deriv (fun la => V la s) lam)
      (spectralPhysicalCircularField (ν-2*lam) (star ν-2*lam) eta
        (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r
        (deriv (fun la => V la r) lam)+spectralPhysicalJordanSource (V lam r)) r := by
  intro ν V
  have hm := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hr₁ : 1 < r := lt_of_le_of_lt innerBoundaryRadius_bounds.1 hr
  have hν : ν = -1/((n+radialInnerShootingThreshold : ℕ) : ℂ)+
      2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
    dsimp only [ν]
    unfold radialShootingNu radialShootingQ
    ring
  have hs : (Complex.exp (ν*(Real.log r : ℂ))*star (Complex.exp (ν*(Real.log r : ℂ))))^
      (n+radialInnerShootingThreshold)=1/(r : ℂ)^2 := by
    rw [hν]
    exact spectralPhysicalFactor_scale _ hm _ r (lt_trans zero_lt_one hr₁)
  have hh := canonical_physical_parameter_equation ν eta (radialShootingM z)
    (n+radialInnerShootingThreshold) (by omega) (Real.log innerBoundaryRadius)
    hX (radialShootingM_ne_zero z) c Y hY lam r hr₁ hs
  simpa only [V,spectralPhysicalJordanSource,radialMatchedProfile,ite_eq_right hr.not_ge,
    radialShootingExteriorProfile,radialPhysicalExterior] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalRemainderEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Subtracting the canonical parameter correction removes the physical Jordan source. -/

namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialCanonicalParameter_combination_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta lam : ℂ) (Y Z : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1,0) Y)
    (hZ : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0,1) Z)
    (c : ℂ × ℂ) (r : ℝ) (hr : innerBoundaryRadius < r) :
    let ν := radialShootingNu (n+radialInnerShootingThreshold) z
    HasDerivAt (canonicalParameterStateCombination ν Y Z lam c)
      (spectralPhysicalCircularField (ν-2*lam) (star ν-2*lam) eta
        (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r
        (canonicalParameterStateCombination ν Y Z lam c r)+spectralPhysicalJordanSource
          (c.1 • spectralPhysicalPair (ν-2*lam) (star ν-2*lam) (Y lam) r+
           c.2 • spectralPhysicalPair (ν-2*lam) (star ν-2*lam) (Z lam) r)) r := by
  intro ν
  have hDp := radialCanonicalParameter_hasDerivAt n z hX eta lam (1,0) Y hY r hr
  have hDm := radialCanonicalParameter_hasDerivAt n z hX eta lam (0,1) Z hZ r hr
  exact spectralPhysicalSource_combination (ν-2*lam) (star ν-2*lam) eta
    (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) _ _ _ _ c.1 c.2 r hDp hDm

theorem radialCanonicalParameter_remainder_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta lam : ℂ) (Y Z : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1,0) Y)
    (hZ : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0,1) Z)
    (c : ℂ × ℂ) (V : ℝ → E₄) (U : E₄) (r : ℝ) (hr : innerBoundaryRadius < r)
    (hU : U=c.1 • spectralPhysicalPair
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Y lam) r+
      c.2 • spectralPhysicalPair (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Z lam) r)
    (hV : HasDerivAt V (spectralPhysicalCircularField
      (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
      (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) eta
      (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r (V r)+
        spectralPhysicalJordanSource U) r) :
    let ν := radialShootingNu (n+radialInnerShootingThreshold) z
    HasDerivAt (fun s => V s-canonicalParameterStateCombination ν Y Z lam c s)
      (spectralPhysicalCircularField (ν-2*lam) (star ν-2*lam) eta
        (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r
        (V r-canonicalParameterStateCombination ν Y Z lam c r)) r := by
  intro ν
  have hD := radialCanonicalParameter_combination_hasDerivAt n z hX eta lam Y Z hY hZ c r hr
  dsimp only at hD
  rw [← hU] at hD
  exact spectralPhysicalSource_subtraction (ν-2*lam) (star ν-2*lam) eta
    (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) V
    (canonicalParameterStateCombination ν Y Z lam c) (spectralPhysicalJordanSource U) r hV hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialJordanState
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical first-order equation of a radial Jordan chain. -/

open scoped ContDiff
namespace DefocusingNLS

theorem harmonicRadialSourcePair_hasDerivAt (a b : ℝ) (m : ℕ)
    (Q f g F G : ℝ → ℂ) (eta lam : ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (heq : IsHarmonicRadialSourcePair a b m Q eta lam f g F G)
    (r : ℝ) (hr : 0 < r) :
    HasDerivAt (harmonicRadialState f g)
      (spectralPhysicalCircularField (-2 * (a : ℂ) + 2 * Complex.I * (b : ℂ) - 2 * lam)
        (-2 * (a : ℂ) - 2 * Complex.I * (b : ℂ) - 2 * lam) eta m (Q r) r
        (harmonicRadialState f g r) +
          ((0, -Complex.I * F r), (0, Complex.I * G r))) r := by
  have hfd := ((hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable one_ne_zero r).hasDerivAt
  have hgd := ((hg.deriv' : ContDiff ℝ 1 (deriv g)).differentiable one_ne_zero r).hasDerivAt
  have hd := (((hf.differentiable (by norm_num) r).hasDerivAt.prodMk hfd).prodMk
    ((hg.differentiable (by norm_num) r).hasDerivAt.prodMk hgd))
  apply hd.congr_deriv
  obtain ⟨hp, hm⟩ := heq r hr
  apply Prod.ext <;> apply Prod.ext
  · simp only [Prod.fst_add, add_zero, harmonicRadialState, spectralPhysicalCircularField]
  · dsimp only [harmonicRadialState, spectralPhysicalCircularField,
      spectralDiagonalCoefficient, spectralCrossCoefficient, Prod.fst_add, Prod.snd_add]
    push_cast at hp ⊢
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) Complex.I * hp
  · simp only [Prod.snd_add, Prod.fst_add, add_zero, harmonicRadialState,
      spectralPhysicalCircularField]
  · dsimp only [harmonicRadialState, spectralPhysicalCircularField,
      spectralDiagonalCoefficient, spectralCrossCoefficient, Prod.fst_add, Prod.snd_add]
    push_cast at hm ⊢
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) -Complex.I * hm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialJordanSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smooth radial sources give smooth generalized modes away from the origin. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem harmonicRadialSourcePair_contDiffOn (a b : ℝ) (m : ℕ)
    (Q f g F G : ℝ → ℂ) (eta lam : ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (heq : IsHarmonicRadialSourcePair a b m Q eta lam f g F G)
    (R : ℝ) (hR : 0≤R) (hQ : ContDiffOn ℝ ∞ Q (Ioi R))
    (hF : ContDiffOn ℝ ∞ F (Ioi R)) (hG : ContDiffOn ℝ ∞ G (Ioi R)) :
    ContDiffOn ℝ ∞ f (Ioi R) ∧ ContDiffOn ℝ ∞ g (Ioi R) := by
  have hstate : ContDiffOn ℝ ∞ (harmonicRadialState f g) (Ioi R) := by
    intro r hr
    change R < r at hr
    let α := (R+r)/2
    let β := r+1
    have hα : R<α := by dsimp only [α] <;> linarith [hr]
    have hαr : α < r := by dsimp only [α] <;> linarith [hr]
    have hrβ : r<β := by dsimp only [β] <;> linarith
    have hsub : Icc α β ⊆ Ioi R := fun t ht => hα.trans_le ht.1
    have hbase := spectralPhysicalCircularField_contDiffOn
      (-2*(a : ℂ)+2*Complex.I*(b : ℂ)-2*lam)
      (-2*(a : ℂ)-2*Complex.I*(b : ℂ)-2*lam) eta m Q (Icc α β)
      (hQ.mono hsub) (fun t ht => (hR.trans_lt (hsub ht)).ne')
    have hFc : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => F p.1) (Icc α β ×ˢ univ) :=
      (hF.mono hsub).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
    have hGc : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => G p.1) (Icc α β ×ˢ univ) :=
      (hG.mono hsub).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
    have hsource : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ =>
        (((0 : ℂ),-Complex.I*F p.1),((0 : ℂ),Complex.I*G p.1))) (Icc α β ×ˢ univ) :=
      (contDiffOn_const.prodMk (contDiffOn_const.mul hFc)).prodMk
        (contDiffOn_const.prodMk (contDiffOn_const.mul hGc))
    have hv : ContDiffOn ℝ ∞ (harmonicRadialState f g) (Icc α β) := by
      apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
        (f := fun t U => spectralPhysicalCircularField
          (-2*(a : ℂ)+2*Complex.I*(b : ℂ)-2*lam)
          (-2*(a : ℂ)-2*Complex.I*(b : ℂ)-2*lam) eta m (Q t) t U+
            ((0,-Complex.I*F t),(0,Complex.I*G t)))
        (u := (univ : Set E₄)) (hbase.add hsource)
      · exact fun t ht => (harmonicRadialSourcePair_hasDerivAt a b m Q f g F G eta lam
          hf hg heq t (hR.trans_lt (hsub ht))).hasDerivWithinAt
      · exact fun _ _ => mem_univ _
    exact (hv.contDiffAt (Icc_mem_nhds hαr hrβ)).contDiffWithinAt
  exact ⟨hstate.fst.fst,hstate.snd.fst⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalJordanResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The residual of an actual radial Jordan pair is homogeneous and retains finite tail energy. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialCanonicalJordan_residual (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta lam : ℂ) (hlam : 0≤lam.re) (N : ℕ) (hN : 7≤N)
    (u : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) eta lam)
    (v w : ℝ → ℂ) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (he : IsHarmonicRadialSourcePair (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) (radialMatchedProfile n z) eta lam v w u.first u.second)
    (hvt : IntegrableOn (fun r => r^11*‖iteratedDeriv N v r‖^2) (Ioi 0))
    (hwt : IntegrableOn (fun r => r^11*‖iteratedDeriv N w r‖^2) (Ioi 0))
    (hb : ∃ M : ℝ, 0≤M ∧ ∀ r, ‖(v r,w r)‖≤M)
    (Y Z : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1,0) Y)
    (hZ : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0,1) Z)
    (R : ℝ) (hR : innerBoundaryRadius<R) :
    let ν := radialShootingNu (n+radialInnerShootingThreshold) z
    ∃ c : ℂ × ℂ,
      (∀ r, R ≤ r → harmonicRadialState u.first u.second r=
        c.1 • spectralPhysicalPair (ν-2*lam) (star ν-2*lam) (Y lam) r+
        c.2 • spectralPhysicalPair (ν-2*lam) (star ν-2*lam) (Z lam) r) ∧
      let W := canonicalParameterResidualState ν Y Z lam c (harmonicRadialState v w)
      (∀ r, R ≤ r → HasDerivAt W (spectralPhysicalCircularField (ν-2*lam) (star ν-2*lam) eta
        (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r (W r)) r) ∧
      ∃ T : ℝ, R<T ∧ innerBoundaryRadius<T ∧
        ContDiffOn ℝ ∞ (fun r => spectralPhysicalValueMap (W r)) (Ioi T) ∧
        (∃ M : ℝ, 0≤M ∧ ∀ r, T ≤ r → ‖spectralPhysicalValueMap (W r)‖≤M) ∧
        IntegrableOn (fun r => r^11*‖(iteratedDeriv N (fun s => spectralPhysicalValueMap (W s)) r).1‖^2) (Ioi T) ∧
        IntegrableOn (fun r => r^11*‖(iteratedDeriv N (fun s => spectralPhysicalValueMap (W s)) r).2‖^2) (Ioi T) := by
  intro ν
  have hhalf : -(1/32 : ℝ)≤lam.re := by linarith
  obtain ⟨c,hc⟩ := homogeneous_matched_pair_canonical_tail_from n z hX hz eta N hN lam hhalf
    u.first u.second u.first_c2 u.second_c2 u.equation u.bounded u.first_top u.second_top
    Y Z hY hZ R hR
  refine ⟨c,hc,?_⟩
  let W := canonicalParameterResidualState ν Y Z lam c (harmonicRadialState v w)
  have hν : -2*(radialShootingA n : ℂ)+
      2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)=ν :=
    (radialShootingNu_physical n z).symm
  have hνm : -2*(radialShootingA n : ℂ)-
      2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)=star ν := by
    rw [←hν]
    simp only [star_add,star_mul,star_neg,star_ofNat,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hWe (r : ℝ) (hr : R ≤ r) : HasDerivAt W
      (spectralPhysicalCircularField (ν-2*lam) (star ν-2*lam) eta
        (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r (W r)) r := by
    have hri : innerBoundaryRadius < r := hR.trans_le hr
    have hr₀ : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hri
    have hs := harmonicRadialSourcePair_hasDerivAt (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) v w u.first u.second eta lam hv hw he r hr₀
    simp only [hν,hνm] at hs
    exact radialCanonicalParameter_remainder_hasDerivAt n z hX eta lam Y Z hY hZ c
      (harmonicRadialState v w) (harmonicRadialState u.first u.second r) r hri (hc r hr) hs
  have hvw := harmonicRadialSourcePair_contDiffOn (radialShootingA n)
    (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
    (radialMatchedProfile n z) v w u.first u.second eta lam hv hw he 0 le_rfl
    (radialMatchedProfile_contDiffOn n z hX hz) u.first_smooth u.second_smooth
  obtain ⟨T,hRT,hiT,hWs,hWb,hWp,hWm⟩ := radialCanonicalParameter_remainder_energy n z hX eta
    Y Z hY hZ lam hlam N hN c R v w hvw.1 hvw.2 hvt hwt hb
  have hvalue : (fun r => spectralPhysicalValueMap (W r))=
      fun r => (v r,w r)-canonicalParameterValueCombination ν Y Z lam c r := by
    funext r
    change spectralPhysicalValueMap
      (harmonicRadialState v w r-canonicalParameterStateCombination ν Y Z lam c r)=_
    rw [map_sub,canonicalParameterStateCombination_value]
    rfl
  rw [←hvalue] at hWs hWb hWp hWm
  exact ⟨hWe,T,hRT,hiT,hWs,hWb,hWp,hWm⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailRows
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical row comparison only needs smoothness and boundedness on a tail. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousOutgoingRows_tail_comparison
    (U W : ℝ → V) (T R : ℝ → End) (n : ℕ) (c K M : ℝ)
    (R₀ : ℝ) (hR₀ : 0<R₀) (hU : ContDiffOn ℝ ∞ U (Ioi R₀)) (hc : 0 < c) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hbound : ∀ r, R₀ ≤ r → ‖U r‖ ≤ M)
    (hrow : ∀ᶠ t in atTop, ∀ w : V,
      c * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤ ‖T t w‖)
    (hR : ∀ᶠ t in atTop, ‖R t‖ ≤ K)
    (hid : ∀ᶠ t in atTop,
      homogeneousEulerDeriv (fun s => U (Real.exp s)) (n + 1) t =
        T t (Real.exp t • W (Real.exp t)) + R t (U (Real.exp t))) :
    ∀ᶠ r in atTop, r ^ (2 * (n : ℝ)) * homogeneousPairEnergy (W r) ≤
      (4 / c ^ 2) * homogeneousPairEnergy (iteratedDeriv (n + 1) U r) +
        (4 / c ^ 2) * (K * M) ^ 2 * r ^ (-2 * ((n + 1 : ℕ) : ℝ)) := by
  have hall := hrow.and (hR.and hid)
  have hlog := Real.tendsto_log_atTop.eventually hall
  filter_upwards [hlog, eventually_gt_atTop R₀] with r h hr₁
  have hr : 0 < r := hR₀.trans hr₁
  have hlogr : Real.log R₀<Real.log r := Real.log_lt_log hR₀ hr₁
  have hUt : ContDiffOn ℝ ∞ U (Ioi (Real.exp (Real.log R₀))) := by
    simpa only [Real.exp_log hR₀] using hU
  have he2 : Real.exp (2 * (n : ℝ) * Real.log r) = r ^ (2 * n) := by
    rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hr]
  have heN : Real.exp (((n + 1 : ℕ) : ℝ) * Real.log r) = r ^ (n + 1) := by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  have hident := h.2.2
  rw [homogeneousEulerDeriv_physical_tail U (Real.log R₀) hUt (n+1) (Real.log r) hlogr,
    heN,Real.exp_log hr] at hident
  apply homogeneousLogRow_energy_comparison (U r) (W r)
    (iteratedDeriv (n + 1) U r) (T (Real.log r)) (R (Real.log r))
    r c K M n hr hc hK hM
  · simpa only [he2, Real.exp_log hr] using h.1 (r • W r)
  · exact hident
  · exact h.2.1
  · exact hbound r hr₁.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailOutgoingSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Selection of the outgoing plane from regularity and finite energy on a tail. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "V₄" => V × V

theorem homogeneousPhysicalOutgoing_tail_selection
    (νp νm eta : ℂ) (m n : ℕ) (Q : ℝ → ℂ) (Z Zp Zm : ℝ → V₄)
    (R₀ L c : ℝ) (hR₀ : 0 < R₀) (hL : Real.log R₀ ≤ L) (hc : 0 < c)
    (hν : νp.re = νm.re)
    (hbeta : -6 ≤ (n : ℝ) - (11 + νp.re))
    (hgap : 0 < ((n + 1 : ℕ) : ℝ) + n - (11 + νp.re))
    (hQ : ContinuousOn Q (Ici R₀))
    (hZ : ∀ r, R₀ ≤ r → HasDerivAt Z
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Z r)) r)
    (hZp : ∀ r, R₀ ≤ r → HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zp r)) r)
    (hZm : ∀ r, R₀ ≤ r → HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zm r)) r)
    (hU : ContDiffOn ℝ ∞ (fun r => spectralPhysicalValueMap (Z r)) (Ioi R₀))
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, R₀ ≤ r → ‖spectralPhysicalValueMap (Z r)‖ ≤ M)
    (hL2p : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (n + 1) (fun s => spectralPhysicalValueMap (Z s)) r).1‖ ^ 2) (Ioi R₀))
    (hL2m : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (n + 1) (fun s => spectralPhysicalValueMap (Z s)) r).2‖ ^ 2) (Ioi R₀))
    (hB : ContDiffOn ℝ ∞ homogeneousLogRadialDamping (Ioi L))
    (hC : ContDiffOn ℝ ∞
      (homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))) (Ioi L))
    (hrow : ∀ᶠ t in atTop, ∀ w : V,
      c * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤
      ‖(homogeneousEulerRows homogeneousLogRadialDamping
        (homogeneousLogRadialStiffness νp νm eta m (fun s => Q (Real.exp s)))
        (n + 1)).2 t w‖)
    (hrem : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (spectralPhysicalValueMap (Zp (Real.exp t)))
        (spectralPhysicalValueMap (Zm (Real.exp t))) ≠ 0 ∧
      ‖spectralTwoColumns
        (homogeneousEulerDeriv (fun s => spectralPhysicalValueMap (Zp (Real.exp s))) (n + 1) t)
        (homogeneousEulerDeriv (fun s => spectralPhysicalValueMap (Zm (Real.exp s))) (n + 1) t) *
        spectralValueInverse (spectralPhysicalValueMap (Zp (Real.exp t)))
          (spectralPhysicalValueMap (Zm (Real.exp t)))‖ ≤ K)
    (herr : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in atTop,
      ‖spectralJetRobin (Zp r) (Zm r) - r⁻¹ • homogeneousDiagonal νp νm‖ ≤ M / r ^ 3)
    (R : ℝ) (hR : R₀ ≤ R) :
    ∃ a : V, Z R = a.1 • Zp R + a.2 • Zm R := by
  let U := fun r => spectralPhysicalValueMap (Z r)
  let Vd := fun r => spectralPhysicalDerivativeMap (Z r)
  let A := fun r => spectralJetRobin (Zp r) (Zm r)
  let W := homogeneousRadialDefect A U Vd
  let logU := fun t => U (Real.exp t)
  let logV := fun t => Real.exp t • Vd (Real.exp t)
  let up := fun t => spectralPhysicalValueMap (Zp (Real.exp t))
  let um := fun t => spectralPhysicalValueMap (Zm (Real.exp t))
  let dp := fun t => Real.exp t • spectralPhysicalDerivativeMap (Zp (Real.exp t))
  let dm := fun t => Real.exp t • spectralPhysicalDerivativeMap (Zm (Real.exp t))
  let C := homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))
  have hrad (t : ℝ) (ht : L < t) : R₀ ≤ Real.exp t := by
    rw [← Real.exp_log hR₀]
    exact Real.exp_le_exp.mpr (hL.trans ht.le)
  have hlogs (S : ℝ → V₄)
      (hS : ∀ r, R₀ ≤ r → HasDerivAt S
        (spectralPhysicalCircularField νp νm eta m (Q r) r (S r)) r)
      (t : ℝ) (ht : L < t) :=
    homogeneousPhysicalRadial_logEquation νp νm eta m Q
      (fun r => spectralPhysicalValueMap (S r))
      (fun r => spectralPhysicalDerivativeMap (S r)) t
      (homogeneousPhysicalState_pair_derivatives νp νm eta m _ S _ (hS _ (hrad t ht))).1
      (homogeneousPhysicalState_pair_derivatives νp νm eta m _ S _ (hS _ (hrad t ht))).2
  have hAscale (t : ℝ) : spectralRobinOperator (up t) (um t) (dp t) (dm t) =
      Real.exp t • A (Real.exp t) :=
    homogeneousRobin_smul_derivatives _ _ _ _ _
  obtain ⟨K, hK, hremK⟩ := hrem
  obtain ⟨M, hM, hMbound⟩ := hbounded
  let T := (homogeneousEulerRows homogeneousLogRadialDamping C (n + 1)).2
  let Rem := fun t => spectralTwoColumns (homogeneousEulerDeriv up (n + 1) t)
    (homogeneousEulerDeriv um (n + 1) t) * spectralValueInverse (up t) (um t)
  have hid : ∀ᶠ t in atTop, homogeneousEulerDeriv logU (n + 1) t =
      T t (Real.exp t • W (Real.exp t)) + Rem t (U (Real.exp t)) := by
    filter_upwards [hremK, eventually_gt_atTop L] with t ht hLt
    have hh := homogeneousEulerRows_defect_identity homogeneousLogRadialDamping C
      up um dp dm logU logV L hB hC
      (fun t ht => (hlogs Zp hZp t ht).1) (fun t ht => (hlogs Zm hZm t ht).1)
      (fun t ht => (hlogs Zp hZp t ht).2) (fun t ht => (hlogs Zm hZm t ht).2)
      (fun t ht => (hlogs Z hZ t ht).1) (fun t ht => (hlogs Z hZ t ht).2)
      (n + 1) t hLt ht.1
    have hw : logV t - spectralRobinOperator (up t) (um t) (dp t) (dm t) (logU t) =
        Real.exp t • W (Real.exp t) := by
      rw [hAscale]
      simp only [logV, logU, W, homogeneousRadialDefect, smul_apply, smul_sub]
    simpa only [hw] using hh
  have hcomp := homogeneousOutgoingRows_tail_comparison U W T Rem n c K M R₀ hR₀
    hU hc hK hM hMbound hrow (hremK.mono fun _ h => h.2) hid
  have hd : ∀ᶠ r in atTop, spectralValueDet (spectralPhysicalValueMap (Zp r))
      (spectralPhysicalValueMap (Zm r)) ≠ 0 := by
    filter_upwards [Real.tendsto_log_atTop.eventually hremK,
      eventually_gt_atTop (0 : ℝ)] with r hr hr0
    simpa only [Real.exp_log hr0] using hr.1
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hd
  let R₂ := max R₀ R₁
  have hW (r : ℝ) (hr : R₂ ≤ r) : HasDerivAt W
      (-(homogeneousRadialDamping r + A r) (W r)) r := by
    have hr₀ := (le_max_left R₀ R₁).trans hr
    have hp := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Zp r (hZp r hr₀)
    have hm := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Zm r (hZm r hr₀)
    have hu := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Z r (hZ r hr₀)
    exact homogeneousRadialDefect_from_columns _ _ _ _ _ _ U Vd r hp.1 hm.1 hp.2 hm.2
      (hR₁ r ((le_max_right R₀ R₁).trans hr)) hu.1 hu.2
  have hwzero := homogeneousOutgoingDefect_eventually_zero νp νm hν A W
    (fun r => (iteratedDeriv (n + 1) U r).1)
    (fun r => (iteratedDeriv (n + 1) U r).2) R₂ n (4 / c ^ 2)
    ((4 / c ^ 2) * (K * M) ^ 2) (n + 1)
    (hR₀.trans_le (le_max_left _ _)) (by positivity) hbeta hgap hW herr hcomp
    (hL2p.mono_set (Ioi_subset_Ioi (le_max_left R₀ R₁)))
    (hL2m.mono_set (Ioi_subset_Ioi (le_max_left R₀ R₁)))
  have hout : ∀ᶠ r in atTop, ∃ a : V, Z r = a.1 • Zp r + a.2 • Zm r := by
    filter_upwards [hwzero, hd] with r hw hd'
    apply (spectralJetRobin_plane _ _ _ hd').1
    exact sub_eq_zero.mp hw
  obtain ⟨T', ⟨a, ha⟩, hT'⟩ := (hout.and (eventually_ge_atTop R)).exists
  refine ⟨a, homogeneousPhysicalOutgoingPlane_backward νp νm eta m Q Z Zp Zm R T'
    (hR₀.trans_le hR) hT' ?_ ?_ ?_ ?_ a ha⟩
  · exact hQ.mono (fun _ hr => hR.trans hr.1)
  · exact fun _ hr => hZ _ (hR.trans hr.1)
  · exact fun _ hr => hZp _ (hR.trans hr.1)
  · exact fun _ hr => hZm _ (hR.trans hr.1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedTailSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual canonical outgoing plane is selected using only regularity and energy on a tail. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "V" => ℂ × ℂ
local notation "V₄" => V × V
local notation "End" => V →L[ℂ] V

theorem radialMatched_state_canonical_tail_span
    (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (eta : ℂ) (N : ℕ) (hN : 7 ≤ N)
    (lam : ℂ) (hhalf : -(1 / 32 : ℝ) ≤ lam.re)
    (Z : ℝ → V₄) (R₀ : ℝ) (hinner₀ : innerBoundaryRadius<R₀)
    (hZeq : ∀ r, R₀ ≤ r → HasDerivAt Z
      (spectralPhysicalCircularField
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam)
        eta (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r (Z r)) r)
    (hUs : ContDiffOn ℝ ∞ (fun r => spectralPhysicalValueMap (Z r)) (Ioi R₀))
    (hbounded : ∃ M : ℝ, 0≤M ∧ ∀ r, R₀ ≤ r → ‖spectralPhysicalValueMap (Z r)‖≤M)
    (hL2p : IntegrableOn (fun r => r^11*
      ‖(iteratedDeriv N (fun s => spectralPhysicalValueMap (Z s)) r).1‖^2) (Ioi R₀))
    (hL2m : IntegrableOn (fun r => r^11*
      ‖(iteratedDeriv N (fun s => spectralPhysicalValueMap (Z s)) r).2‖^2) (Ioi R₀))
    (Yp Ym : ℂ → ℝ → V₄)
    (hYp : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1, 0) Yp)
    (hYm : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0, 1) Ym)
    (R : ℝ) (hR : R₀ ≤ R) :
    ∃ a : V, Z R =
      a.1 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) R +
      a.2 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) R := by
  let m := n + radialInnerShootingThreshold
  let ν := radialShootingNu m z
  let νp := ν - 2 * lam
  let νm := star ν - 2 * lam
  let b := radialShootingB (profileMatchingParameter z)
  let q := fun t => (radialExteriorCanonical ν m (radialShootingM z)
    (Real.log innerBoundaryRadius) t).1
  let Q := fun r => Complex.exp (ν * (Real.log r : ℂ)) * q (Real.log r)
  let Zp := spectralPhysicalPair νp νm (Yp lam)
  let Zm := spectralPhysicalPair νp νm (Ym lam)
  let k := N - 1
  have hm : 1 ≤ m := by
    exact Nat.one_le_iff_ne_zero.mpr (radialShootingInner_power_pos n
      (profileMatchingParameter z)).ne'
  have hkn : k + 1 = N := by dsimp only [k]; omega
  have hinner : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
  have hR₀ : 0 < R₀ := lt_trans hinner hinner₀
  have h₀R : R₀ ≤ R := hR
  have hνform : ν = -1 / (m : ℂ) + 2 * Complex.I * (b : ℂ) := by
    dsimp only [ν, b, m]
    unfold radialShootingNu radialShootingQ
    ring
  have hνphysical : ν = -2 * (radialShootingA n : ℂ) + 2 * Complex.I * (b : ℂ) :=
    radialShootingNu_physical n z
  have hνre : ν.re = -2 * radialShootingA n := by
    rw [hνphysical]
    simp [Complex.mul_re, Complex.mul_im]
  have hsame : νp.re = νm.re := by simp [νp, νm, Complex.sub_re]
  have hνweight : 2 * (m : ℝ) * ν.re = -2 := by
    rw [hνre]
    have ha := radialShootingA_power n (profileMatchingParameter z)
    change 2 * radialShootingA n * (m : ℝ) = 1 at ha
    nlinarith
  have hQeq (r : ℝ) (hr : R₀ ≤ r) : Q r = radialMatchedProfile n z r := by
    have hri : innerBoundaryRadius < r := hinner₀.trans_le hr
    simp only [radialMatchedProfile, ite_eq_right hri.not_ge,
      radialShootingExteriorProfile, radialPhysicalExterior, Q, q, ν, m]
  have hQlog (t : ℝ) : Q (Real.exp t) = Complex.exp (ν * (t : ℂ)) * q t := by
    simp only [Q, Real.log_exp]
  have hZ (r : ℝ) (hr : R₀ ≤ r) : HasDerivAt Z
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Z r)) r := by
    rw [hQeq r hr]
    exact hZeq r hr
  have hZp : ∀ r, R₀ ≤ r → HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zp r)) r := by
    intro r hr
    have hh := spectralPhysicalPair_hasDerivAt ν lam eta m hm q (Yp lam) r (hR₀.trans_le hr)
    apply hh
    · rw [hνform]
      exact spectralPhysicalFactor_scale m (by omega) b r (hR₀.trans_le hr)
    · exact hYp.1 lam (Real.log r) (Real.log_nonneg
        (le_trans (by linarith [innerBoundaryRadius_bounds.1]) (hinner₀.le.trans hr)))
  have hZm : ∀ r, R₀ ≤ r → HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zm r)) r := by
    intro r hr
    apply spectralPhysicalPair_hasDerivAt ν lam eta m hm q (Ym lam) r (hR₀.trans_le hr)
    · rw [hνform]
      exact spectralPhysicalFactor_scale m (by omega) b r (hR₀.trans_le hr)
    · exact hYm.1 lam (Real.log r) (Real.log_nonneg
        (le_trans (by linarith [innerBoundaryRadius_bounds.1]) (hinner₀.le.trans hr)))
  let C := homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))
  have hCeq : C = homogeneousLogRadialStiffness νp νm eta m
      (fun t => Complex.exp (ν * (t : ℂ)) * q t) := by
    dsimp only [C]
    congr 1
    exact funext hQlog
  have hCb := homogeneousLogRadialStiffness_bound νp νm eta m hm ν.re hνweight _
    (homogeneousPhysicalProfile_logJetBound ν q
      (radialExteriorCanonical_logJetBound ν (radialShootingM z) m
        (Real.log innerBoundaryRadius) hX (radialShootingM_ne_zero z)))
  obtain ⟨LC, hCs⟩ := hCb.smooth
  obtain ⟨LB, hBs⟩ := (((HasLogJetBound.const (10 : End)).mono (by norm_num : (0 : ℝ) ≤ 2)).add
    (HasLogJetBound.exponential 2 homogeneousLogFastDiagonal)).smooth
  let L := max (max LC LB) (Real.log R₀)
  have hB : ContDiffOn ℝ ∞ homogeneousLogRadialDamping (Ioi L) := by
    exact hBs.mono (Ioi_subset_Ioi ((le_max_right LC LB).trans (le_max_left _ _)))
  have hC : ContDiffOn ℝ ∞ C (Ioi L) := by
    rw [hCeq]
    exact hCs.mono (Ioi_subset_Ioi ((le_max_left LC LB).trans (le_max_left _ _)))
  have hrow := homogeneousCanonicalEulerRows_norm_lower ν νp νm eta (radialShootingM z)
    m k hm hνweight (Real.log innerBoundaryRadius) hX (radialShootingM_ne_zero z)
  rw [← hCeq] at hrow
  have hest := homogeneous_canonical_outgoing_log_estimates ν νp νm eta (radialShootingM z)
    m (Real.log innerBoundaryRadius) hX hsame (Yp lam) (Ym lam)
    (hYp.1 lam) (hYm.1 lam) (hYp.2.1 lam) (hYm.2.1 lam)
    (hYp.2.2.2 lam) (hYm.2.2.2 lam)
  let Fp := homogeneousPhysicalLogColumn νp νm (fun t => (Yp lam t).1.1)
    (fun t => (Yp lam t).2.1)
  let Fm := homogeneousPhysicalLogColumn νp νm (fun t => (Ym lam t).1.1)
    (fun t => (Ym lam t).2.1)
  have hvalp : (fun t => spectralPhysicalValueMap (Zp (Real.exp t))) = Fp := by
    funext t
    simp only [Zp, homogeneousPhysicalColumn_logValue, Real.log_exp, Fp]
  have hvalm : (fun t => spectralPhysicalValueMap (Zm (Real.exp t))) = Fm := by
    funext t
    simp only [Zm, homogeneousPhysicalColumn_logValue, Real.log_exp, Fm]
  dsimp only [Fp] at hvalp
  dsimp only [Fm] at hvalm
  have hrem := hest.1 (k + 1)
  rw [← hvalp, ← hvalm] at hrem
  obtain ⟨M, hM, hMb⟩ := hest.2
  have hscaled := homogeneousLogRobin_error_to_radial _ (homogeneousDiagonal νp νm) M hMb
  have herr : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in atTop,
      ‖spectralJetRobin (Zp r) (Zm r) - r⁻¹ • homogeneousDiagonal νp νm‖ ≤ M / r ^ 3 := by
    refine ⟨M, hM, ?_⟩
    filter_upwards [hscaled, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hp := homogeneousCircularValue_derivatives νp νm eta (q (Real.log r)) m
      (Yp lam) (Real.log r) (hYp.1 lam (Real.log r) (Real.log_nonneg hr1))
    have hm' := homogeneousCircularValue_derivatives νp νm eta (q (Real.log r)) m
      (Ym lam) (Real.log r) (hYm.1 lam (Real.log r) (Real.log_nonneg hr1))
    rw [spectralJetRobin, homogeneousPhysicalColumn_robin νp νm (Yp lam) (Ym lam)
      r hp.1 hp.2 hm'.1 hm'.2]
    exact hr
  have hbeta : -6 < (k : ℝ) - (11 + νp.re) := by
    have hh := fast_derivative_exponent (radialShootingA n) lam.re N
      (by unfold radialShootingA; positivity) hhalf hN
    have hkreal : (k : ℝ) + 1 = N := by exact_mod_cast hkn
    have hre : νp.re = -2 * radialShootingA n - 2 * lam.re := by
      change (ν - 2 * lam).re = _
      rw [Complex.sub_re, Complex.mul_re, hνre]
      norm_num
    rw [hre]
    linarith
  have hL2p' : IntegrableOn (fun r => r^11*
      ‖(iteratedDeriv (k+1) (fun s => spectralPhysicalValueMap (Z s)) r).1‖^2) (Ioi R₀) := by
    simpa only [hkn] using hL2p
  have hL2m' : IntegrableOn (fun r => r^11*
      ‖(iteratedDeriv (k+1) (fun s => spectralPhysicalValueMap (Z s)) r).2‖^2) (Ioi R₀) := by
    simpa only [hkn] using hL2m
  apply homogeneousPhysicalOutgoing_tail_selection νp νm eta m k Q
    Z Zp Zm R₀ L ((1 / 2 : ℝ) ^ k / 2)
    hR₀ (le_max_right _ _) (by positivity) hsame hbeta.le
    (by have hk7 : (7 : ℝ) ≤ N := by exact_mod_cast hN
        have hkreal : (k : ℝ) + 1 = N := by exact_mod_cast hkn
        push_cast
        linarith) _ hZ hZp hZm hUs hbounded hL2p' hL2m' hB hC hrow hrem herr R h₀R
  exact (radialMatchedProfile_contDiffOn n z hX hz).continuousOn.mono
    (fun _ hr => hR₀.trans_le hr) |>.congr (fun r hr => hQeq r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedTailBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Tail energy selects the outgoing plane at every earlier matching radius. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "V" => ℂ × ℂ
local notation "V₄" => V × V

theorem radialMatched_state_canonical_tail_span_at
    (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (eta : ℂ) (N : ℕ) (hN : 7 ≤ N)
    (lam : ℂ) (hhalf : -(1 / 32 : ℝ) ≤ lam.re)
    (Z : ℝ → V₄) (R T : ℝ) (hR : innerBoundaryRadius<R) (hRT : R≤T)
    (hZeq : ∀ r, R ≤ r → HasDerivAt Z
      (spectralPhysicalCircularField
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam)
        eta (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r (Z r)) r)
    (hUs : ContDiffOn ℝ ∞ (fun r => spectralPhysicalValueMap (Z r)) (Ioi T))
    (hbounded : ∃ M : ℝ, 0≤M ∧ ∀ r, T ≤ r → ‖spectralPhysicalValueMap (Z r)‖≤M)
    (hL2p : IntegrableOn (fun r => r^11*
      ‖(iteratedDeriv N (fun s => spectralPhysicalValueMap (Z s)) r).1‖^2) (Ioi T))
    (hL2m : IntegrableOn (fun r => r^11*
      ‖(iteratedDeriv N (fun s => spectralPhysicalValueMap (Z s)) r).2‖^2) (Ioi T))
    (Yp Ym : ℂ → ℝ → V₄)
    (hYp : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1, 0) Yp)
    (hYm : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0, 1) Ym)
    :
    ∃ a : V, Z R =
      a.1 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) R +
      a.2 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) R := by
  let ν := radialShootingNu (n+radialInnerShootingThreshold) z
  let Zp := spectralPhysicalPair (ν-2*lam) (star ν-2*lam) (Yp lam)
  let Zm := spectralPhysicalPair (ν-2*lam) (star ν-2*lam) (Ym lam)
  obtain ⟨c,hc⟩ := radialMatched_state_canonical_tail_span n z hX hz eta N hN lam hhalf
    Z T (lt_of_lt_of_le hR hRT) (fun r hr => hZeq r (hRT.trans hr)) hUs hbounded
    hL2p hL2m Yp Ym hYp hYm T le_rfl
  refine ⟨c,?_⟩
  have hR₀ : 0<R := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hR
  exact homogeneousPhysicalOutgoingPlane_backward (ν-2*lam) (star ν-2*lam) eta
    (n+radialInnerShootingThreshold) (radialMatchedProfile n z) Z Zp Zm R T hR₀ hRT
    ((radialMatchedProfile_contDiffOn n z hX hz).continuousOn.mono
      (fun _ hr => hR₀.trans_le hr.1))
    (fun r hr => hZeq r hr.1)
    (fun r hr => homogeneous_matched_canonicalColumn_derivative n z eta lam (1,0)
      Yp hYp r (hR.trans_le hr.1))
    (fun r hr => homogeneous_matched_canonicalColumn_derivative n z eta lam (0,1)
      Ym hYm r (hR.trans_le hr.1)) c hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative of an outgoing plane has exactly the differentiated Robin data. -/

open Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralRobin_parameter_column (U : ℂ → E₄)
    (M : ℂ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (D : E₄) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : ℂ)
    (hU : HasDerivAt U D z) (hM : HasDerivAt M M' z)
    (he : ∀ᶠ lam in 𝓝 z, spectralPhysicalDerivativeMap (U lam) = M lam (spectralPhysicalValueMap (U lam))) :
    spectralPhysicalDerivativeMap D = M z (spectralPhysicalValueMap D) + M' (spectralPhysicalValueMap (U z)) := by
  have hl := spectralPhysicalDerivativeMap.hasFDerivAt.comp_hasDerivAt z hU
  have hr := hM.clm_apply (spectralPhysicalValueMap.hasFDerivAt.comp_hasDerivAt z hU)
  have he' : (spectralPhysicalDerivativeMap ∘ U) =ᶠ[𝓝 z]
      (fun lam => M lam (spectralPhysicalValueMap (U lam))) := he
  have hh := hl.unique (hr.congr_of_eventuallyEq he')
  simpa only [Function.comp_def,add_comm] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinColumnDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Analytic outgoing columns satisfy the derivative of their exact Robin plane. -/

open Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralJetRobin_column_derivatives (U V : ℂ → E₄) (z : ℂ)
    (hU : AnalyticAt ℂ U z) (hV : AnalyticAt ℂ V z)
    (hdet : spectralValueDet (spectralPhysicalValueMap (U z)) (spectralPhysicalValueMap (V z)) ≠ 0) :
    let M := fun lam => spectralJetRobin (U lam) (V lam)
    spectralPhysicalDerivativeMap (deriv U z) = M z (spectralPhysicalValueMap (deriv U z)) +
      deriv M z (spectralPhysicalValueMap (U z)) ∧
    spectralPhysicalDerivativeMap (deriv V z) = M z (spectralPhysicalValueMap (deriv V z)) +
      deriv M z (spectralPhysicalValueMap (V z)) := by
  let M := fun lam => spectralJetRobin (U lam) (V lam)
  have hM : HasDerivAt M (deriv M z) z := (spectralJetRobin_analyticAt U V z hU hV hdet).differentiableAt.hasDerivAt
  have hu := spectralPhysicalValueMap.continuous.continuousAt.comp hU.continuousAt
  have hv := spectralPhysicalValueMap.continuous.continuousAt.comp hV.continuousAt
  have hc : ContinuousAt (fun lam => spectralValueDet (spectralPhysicalValueMap (U lam))
      (spectralPhysicalValueMap (V lam))) z := (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)
  have hn := hc.eventually (eventually_ne_nhds hdet)
  constructor
  · apply spectralRobin_parameter_column U M _ _ z hU.differentiableAt.hasDerivAt hM
    filter_upwards [hn] with lam hlam
    apply (spectralJetRobin_plane (U lam) (V lam) (U lam) hlam).mpr
    exact ⟨(1,0),by simp⟩
  · apply spectralRobin_parameter_column V M _ _ z hV.differentiableAt.hasDerivAt hM
    filter_upwards [hn] with lam hlam
    apply (spectralJetRobin_plane (U lam) (V lam) (V lam) hlam).mpr
    exact ⟨(0,1),by simp⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinSourcePlane
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An outgoing homogeneous residual gives the differentiated outgoing boundary condition. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralJetRobin_chain_of_residual (U V DU DV W₀ W : E₄) (a b : ℂ)
    (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hW₀ : W₀=a • U+b • V)
    (hDU : spectralPhysicalDerivativeMap DU=spectralJetRobin U V (spectralPhysicalValueMap DU)+
      M' (spectralPhysicalValueMap U))
    (hDV : spectralPhysicalDerivativeMap DV=spectralJetRobin U V (spectralPhysicalValueMap DV)+
      M' (spectralPhysicalValueMap V))
    (hres : spectralPhysicalDerivativeMap (W-(a • DU+b • DV))=
      spectralJetRobin U V (spectralPhysicalValueMap (W-(a • DU+b • DV)))) :
    spectralPhysicalDerivativeMap W=spectralJetRobin U V (spectralPhysicalValueMap W)+
      M' (spectralPhysicalValueMap W₀) := by
  rw [map_sub,map_add,map_smul,map_smul,hDU,hDV] at hres
  simp only [map_sub,map_add,map_smul,smul_add] at hres
  rw [hW₀,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  linear_combination hres

theorem spectralJetRobin_parameter_chain_of_residual (U V : ℂ → E₄) (z : ℂ)
    (hU : AnalyticAt ℂ U z) (hV : AnalyticAt ℂ V z)
    (hdet : spectralValueDet (spectralPhysicalValueMap (U z)) (spectralPhysicalValueMap (V z)) ≠ 0)
    (a b : ℂ) (W₀ W : E₄) (hW₀ : W₀=a • U z+b • V z)
    (hres : ∃ c : ℂ × ℂ, W-(a • deriv U z+b • deriv V z)=c.1 • U z+c.2 • V z) :
    spectralPhysicalDerivativeMap W=spectralJetRobin (U z) (V z) (spectralPhysicalValueMap W)+
      deriv (fun lam => spectralJetRobin (U lam) (V lam)) z (spectralPhysicalValueMap W₀) := by
  obtain ⟨hp,hm⟩ := spectralJetRobin_column_derivatives U V z hU hV hdet
  exact spectralJetRobin_chain_of_residual _ _ _ _ _ _ a b _ hW₀ hp hm
    ((spectralJetRobin_plane _ _ _ hdet).2 hres)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSourceRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual generalized mode's tail energy forces the differentiated outgoing boundary condition. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatched_source_canonical_robin_oai (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta lam : ℂ) (hlam : 0≤lam.re) (N : ℕ) (hN : 7≤N)
    (u : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) eta lam)
    (v w : ℝ → ℂ) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (he : IsHarmonicRadialSourcePair (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) (radialMatchedProfile n z) eta lam v w u.first u.second)
    (hvt : IntegrableOn (fun r => r^11*‖iteratedDeriv N v r‖^2) (Ioi 0))
    (hwt : IntegrableOn (fun r => r^11*‖iteratedDeriv N w r‖^2) (Ioi 0))
    (hb : ∃ M : ℝ, 0≤M ∧ ∀ r, ‖(v r,w r)‖≤M)
    (Y Z : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1,0) Y)
    (hZ : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0,1) Z)
    (R : ℝ) (hR : innerBoundaryRadius<R)
    (hd : spectralValueDet
      (spectralPhysicalValueMap (spectralPhysicalPair
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Y lam) R))
      (spectralPhysicalValueMap (spectralPhysicalPair
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Z lam) R)) ≠ 0) :
    (deriv v R,deriv w R)=radialMatchedCanonicalRobin n z R Y Z lam (v R,w R)+
      deriv (radialMatchedCanonicalRobin n z R Y Z) lam (u.first R,u.second R) := by
  obtain ⟨c,hc,hWe,T,hRT,_,hWs,hWb,hWp,hWm⟩ := radialCanonicalJordan_residual n z hX hz
    eta lam hlam N hN u v w hv hw he hvt hwt hb Y Z hY hZ R hR
  let ν := radialShootingNu (n+radialInnerShootingThreshold) z
  let W := canonicalParameterResidualState ν Y Z lam c (harmonicRadialState v w)
  have hhalf : -(1/32 : ℝ)≤lam.re := by linarith
  have hres := radialMatched_state_canonical_tail_span_at n z hX hz eta N hN lam hhalf
    W R T hR hRT.le hWe hWs hWb hWp hWm Y Z hY hZ
  let P := fun la => spectralPhysicalPair (ν-2*la) (star ν-2*la) (Y la) R
  let Q := fun la => spectralPhysicalPair (ν-2*la) (star ν-2*la) (Z la) R
  have hr₁ : 1≤R := le_trans innerBoundaryRadius_bounds.1 hR.le
  have hP : AnalyticAt ℂ P lam := by
    apply spectralPhysicalPair_analyticAt
    · fun_prop
    · fun_prop
    · exact hY.2.2.1 lam (Real.log R) (Real.log_nonneg hr₁)
  have hQ : AnalyticAt ℂ Q lam := by
    apply spectralPhysicalPair_analyticAt
    · fun_prop
    · fun_prop
    · exact hZ.2.2.1 lam (Real.log R) (Real.log_nonneg hr₁)
  have hresult := spectralJetRobin_parameter_chain_of_residual P Q lam hP hQ hd c.1 c.2
    (harmonicRadialState u.first u.second R) (harmonicRadialState v w R) (hc R le_rfl) hres
  exact hresult

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatched_source_canonical_robin_oai := @OAI.DefocusingNLS.radialMatched_source_canonical_robin_oai
