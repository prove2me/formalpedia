-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedPhysical_source_pencil
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:14.98484+00:00
-- url     : https://prove2.me/submissions/e2aaf9ef-4749-48bb-bb62-9889349cf24e

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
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
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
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
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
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
import Definitions.hex_6e.hex_47.Def_OAIQ533NLSB009
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_ec.hex_df.Thm_OAI_DefocusingNLS_radialMatchedClassical_pencil
import Theorems.hex_00.hex_62.Thm_OAI_DefocusingNLS_radialMatchedSource_first_test
import Theorems.hex_e3.hex_63.Thm_OAI_DefocusingNLS_radialMatchedSource_second_test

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralC1SchwartzApprox
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Approximation of a C1 radial function and its derivative on a fixed ball. -/

open Set Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology
namespace DefocusingNLS

theorem spectralSmoothPrimitive (c : ℂ) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) :
    let P := fun r => c+∫ x in (0 : ℝ)..r, g x
    ContDiff ℝ ∞ P ∧ ∀ r, deriv P r=g r := by
  intro P
  have hd (r : ℝ) : HasDerivAt P (g r) r := by
    exact (intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable 0 r)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuous.continuousAt).const_add c
  have he : deriv P=g := funext (fun r => (hd r).deriv)
  exact ⟨contDiff_infty_iff_deriv.mpr
    ⟨fun r => (hd r).differentiableAt,by simpa only [he] using hg⟩,fun r => (hd r).deriv⟩

theorem spectralPrimitiveApprox_bound (f g : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (R ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ r ∈ Icc 0 R, ‖g r-deriv f r‖ ≤ ε) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖(f 0+∫ x in (0 : ℝ)..r, g x)-f r‖ ≤ ε*R := by
  have hi : (f 0+∫ x in (0 : ℝ)..r, g x)-f r=
      ∫ x in (0 : ℝ)..r, (g x-deriv f x) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable 0 r)
      (hf.continuous_deriv_one.intervalIntegrable 0 r),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
        (hf.continuous_deriv_one.intervalIntegrable 0 r)]
    abel
  rw [hi]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)).trans
    (show ε*|r-0| ≤ ε*R by rw [sub_zero,abs_of_nonneg hr.1]; exact mul_le_mul_of_nonneg_left hr.2 hε)
  rw [uIoc_of_le hr.1] at hx
  exact he x ⟨hx.1.le,hx.2.trans hr.2⟩

theorem spectralContinuous_smoothApprox (f : ℝ → ℂ) (hf : Continuous f)
    (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ r ∈ Icc 0 R, ‖g r-f r‖ ≤ ε := by
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := R+1
      rOut := R+2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let ψ : ℝ → ℂ := fun x => (φ x : ℂ)
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp φ.continuous
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  let F : ℝ → ℂ := fun x => ψ x*f x
  have hFc : Continuous F := hψ.mul hf
  have hFs : HasCompactSupport F := hψc.mul_right
  obtain ⟨g,hg,he⟩ := (hFs.uniformContinuous_of_continuous hFc).exists_contDiff_dist_le hε
  refine ⟨g,hg,fun r hr => ?_⟩
  have hφ : φ r=1 := by
    apply φ.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hr.1]
      using (show r ≤ φ.rIn by change r ≤ R+1; linarith [hr.2])
  simpa only [dist_eq_norm,F,ψ,hφ,Complex.ofReal_one,one_mul] using (he r).le

theorem spectralSmooth_schwartzLocalize (P : ℝ → ℂ) (hP : ContDiff ℝ ∞ P)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ S : 𝓢(ℝ,ℂ), ∀ r ∈ Icc 0 R, S r=P r ∧ deriv S r=deriv P r := by
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := R+1
      rOut := R+2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let ψ : ℝ → ℂ := fun x => (φ x : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.comp_left (g := Complex.ofReal) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  let S : 𝓢(ℝ,ℂ) := (hψc.mul_right (f' := P)).toSchwartzMap (hψ.mul hP)
  refine ⟨S,fun r hr => ?_⟩
  have hb : r ∈ Metric.ball (0 : ℝ) φ.rIn := by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hr.1]
      using (show r < φ.rIn by change r < R+1; linarith [hr.2])
  have he : (S : ℝ → ℂ) =ᶠ[𝓝 r] P := by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hb] with t ht
    change (φ t : ℂ)*P t=P t
    simp only [ht,Pi.one_apply,Complex.ofReal_one,one_mul]
  exact ⟨he.self_of_nhds,he.deriv_eq⟩

theorem spectralC1SchwartzApprox (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ S : 𝓢(ℝ,ℂ), ∀ r ∈ Icc 0 R,
      ‖S r-f r‖ ≤ ε*R ∧ ‖deriv S r-deriv f r‖ ≤ ε := by
  obtain ⟨g,hg,he⟩ := spectralContinuous_smoothApprox (deriv f) hf.continuous_deriv_one R ε hR hε
  let P := fun r => f 0+∫ x in (0 : ℝ)..r, g x
  obtain ⟨hP,hPd⟩ := spectralSmoothPrimitive (f 0) g hg
  obtain ⟨S,hS⟩ := spectralSmooth_schwartzLocalize P hP R hR
  refine ⟨S,fun r hr => ⟨?_,?_⟩⟩
  · rw [(hS r hr).1]
    exact spectralPrimitiveApprox_bound f g hf hg.continuous R ε hε.le he r hr
  · rw [(hS r hr).2,hPd r]
    exact he r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Completed fixed-harmonic energy, including its exact angular-gradient contribution. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicRadialForget_smooth (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicRadialForget ell R (spectralHarmonicSmoothEmbedding ell R f)=
      spectralRadialSmoothEmbedding R f := by
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar integrands of the completed weighted harmonic form. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicValue_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[radialPressureMeasure R] f :=
  spectralRadialSmoothValue_ae R f

theorem spectralHarmonicDerivative_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[radialPressureMeasure R] deriv f := by
  have h := spectralRadialSmoothValue_ae R (SchwartzMap.derivCLM ℂ ℂ f)
  change spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ f)
    =ᵐ[radialPressureMeasure R] deriv (f : ℝ → ℂ)
  filter_upwards [h] with r hr
  exact hr.trans (SchwartzMap.derivCLM_apply ℂ f r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSmoothHarmonicBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform C1 control on the ball bounds the completed harmonic energy. -/

open Set MeasureTheory
open scoped SchwartzMap ENNReal
namespace DefocusingNLS

theorem spectralHarmonicNorm_le_sum (ell : ℕ) (R : ℝ)
    (u : SpectralHarmonicEnergy ell R) :
    ‖u‖ ≤ ‖spectralHarmonicValue ell R u‖+‖spectralHarmonicDerivative ell R u‖+
      ‖spectralHarmonicAngularValue ell R u‖ := by
  have he := spectralHarmonicEnergy_norm_sq ell R u
  rw [spectralRadialEnergy_norm_sq] at he
  change ‖u‖^2=‖spectralHarmonicValue ell R u‖^2+
    ‖spectralHarmonicDerivative ell R u‖^2+‖spectralHarmonicAngularValue ell R u‖^2 at he
  have hv := norm_nonneg (spectralHarmonicValue ell R u)
  have hd := norm_nonneg (spectralHarmonicDerivative ell R u)
  have ha := norm_nonneg (spectralHarmonicAngularValue ell R u)
  nlinarith [norm_nonneg u,mul_nonneg hv hd,mul_nonneg hv ha,mul_nonneg hd ha]

theorem spectralSmoothHarmonic_uniform_bound (ell : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : 𝓢(ℝ,ℂ)) (d : ℝ), 0 ≤ d →
      (∀ r ∈ Icc 0 R, ‖f r‖ ≤ d) → (∀ r ∈ Icc 0 R, ‖deriv f r‖ ≤ d) →
      ‖spectralHarmonicSmoothEmbedding ell R f‖ ≤ C*d := by
  let c : ℝ := (measureUnivNNReal (radialPressureMeasure R) : ℝ)^((2 : ℝ≥0∞).toReal)⁻¹
  let a : ℝ := (measureUnivNNReal (spectralAngularMeasure R) : ℝ)^((2 : ℝ≥0∞).toReal)⁻¹
  let k : ℝ := ‖(Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)‖
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hk : 0 ≤ k := norm_nonneg _
  refine ⟨2*c+k*a+1,by positivity,fun f d hd hf hdf => ?_⟩
  let u := spectralHarmonicSmoothEmbedding ell R f
  have hV : ‖spectralHarmonicValue ell R u‖ ≤ c*d := by
    apply Lp.norm_le_of_ae_bound hd
    filter_upwards [spectralHarmonicValue_smooth_ae ell R f,
      radialPressureMeasure_ae_positive R] with r hr hp
    rw [hr]
    exact hf r ⟨hp.1.le,hp.2⟩
  have hD : ‖spectralHarmonicDerivative ell R u‖ ≤ c*d := by
    apply Lp.norm_le_of_ae_bound hd
    filter_upwards [spectralHarmonicDerivative_smooth_ae ell R f,
      radialPressureMeasure_ae_positive R] with r hr hp
    rw [hr]
    exact hdf r ⟨hp.1.le,hp.2⟩
  have hA : ‖spectralSmoothAngularValue R f‖ ≤ a*d := by
    apply Lp.norm_le_of_ae_bound hd
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (spectralAngularMeasure R) ℂ
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ f),
      (spectralAngularMeasure_absolutelyContinuous R).ae_le (radialPressureMeasure_ae_positive R)]
      with r hr hp
    change spectralSmoothAngularValue R f r=f r at hr
    rw [hr]
    exact hf r ⟨hp.1.le,hp.2⟩
  have hG : ‖spectralHarmonicAngularValue ell R u‖ ≤ k*(a*d) := by
    rw [spectralHarmonicAngularValue_smooth,norm_smul]
    exact mul_le_mul_of_nonneg_left hA hk
  apply (spectralHarmonicNorm_le_sum ell R u).trans
  calc
    _ ≤ c*d+c*d+k*(a*d) := add_le_add (add_le_add hV hD) hG
    _ ≤ (2*c+k*a+1)*d := by nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralC1HarmonicMembership
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical C1 radial data define actual vectors in the harmonic completion. -/

open Set Filter Topology MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralC1HarmonicJet (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    ∃ u : SpectralHarmonicEnergy ell R,
      (∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r) ∧
      spectralHarmonicDerivative ell R u =ᵐ[radialPressureMeasure R] deriv f := by
  let e := fun n : ℕ => 1/((n : ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp only [e] <;> positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hS (n : ℕ) := spectralC1SchwartzApprox f hf R (e n) hR.le (he n)
  choose S hS using hS
  obtain ⟨C,hC,hbound⟩ := spectralSmoothHarmonic_uniform_bound ell R
  let u := fun n => spectralHarmonicSmoothEmbedding ell R (S n)
  have hdiff (n m : ℕ) : ‖u n-u m‖ ≤ C*(R+1)*(e n+e m) := by
    have hsum : 0 ≤ e n+e m := add_nonneg (he n).le (he m).le
    have hv (r : ℝ) (hr : r ∈ Icc 0 R) : ‖(S n-S m) r‖ ≤ (R+1)*(e n+e m) := by
      change ‖S n r-S m r‖ ≤ _
      calc
        _ = ‖(S n r-f r)-(S m r-f r)‖ := by congr 1; abel
        _ ≤ ‖S n r-f r‖+‖S m r-f r‖ := norm_sub_le _ _
        _ ≤ e n*R+e m*R := add_le_add (hS n r hr).1 (hS m r hr).1
        _ ≤ (R+1)*(e n+e m) := by nlinarith
    have hd (r : ℝ) (hr : r ∈ Icc 0 R) :
        ‖deriv (S n-S m) r‖ ≤ (R+1)*(e n+e m) := by
      have hdsub : deriv (S n-S m) r=deriv (S n) r-deriv (S m) r :=
        ((S n).hasDerivAt r |>.sub ((S m).hasDerivAt r)).deriv
      rw [hdsub]
      calc
        _ = ‖(deriv (S n) r-deriv f r)-(deriv (S m) r-deriv f r)‖ := by congr 1; abel
        _ ≤ ‖deriv (S n) r-deriv f r‖+‖deriv (S m) r-deriv f r‖ := norm_sub_le _ _
        _ ≤ e n+e m := add_le_add (hS n r hr).2 (hS m r hr).2
        _ ≤ (R+1)*(e n+e m) := by nlinarith [mul_nonneg hR.le hsum]
    have hb := hbound (S n-S m) ((R+1)*(e n+e m)) (by positivity) hv hd
    simpa only [map_sub,mul_assoc] using hb
  have hc : CauchySeq u := by
    apply cauchySeq_of_le_tendsto_0' (fun n => 2*C*(R+1)*e n)
    · intro n m hnm
      have hem : e m ≤ e n := by
        apply one_div_le_one_div_of_le
        · positivity
        · exact_mod_cast Nat.add_le_add_right hnm 1
      rw [dist_eq_norm]
      exact (hdiff n m).trans (by nlinarith [mul_nonneg hC.le (by linarith : 0 ≤ R+1)])
    · simpa only [mul_zero] using he0.const_mul (2*C*(R+1))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  have hderiv : spectralHarmonicDerivative ell R v =ᵐ[radialPressureMeasure R] deriv f := by
    have hlim : Tendsto (fun n => spectralHarmonicDerivative ell R (u n)) atTop
        (𝓝 (spectralHarmonicDerivative ell R v)) :=
      (spectralHarmonicDerivative ell R).continuous.continuousAt.tendsto.comp hv
    obtain ⟨φ,hφ,hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hsmooth : ∀ᵐ r ∂radialPressureMeasure R, ∀ n,
        spectralHarmonicDerivative ell R (u (φ n)) r=deriv (S (φ n)) r :=
      ae_all_iff.mpr (fun n => spectralHarmonicDerivative_smooth_ae ell R (S (φ n)))
    filter_upwards [hpoint,hsmooth,radialPressureMeasure_ae_positive R] with r hp hs hr
    have hz : Tendsto (fun n => deriv (S (φ n)) r-deriv f r) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => e (φ n))
      · intro n
        exact (hS (φ n) r ⟨hr.1.le,hr.2⟩).2
      · exact he0.comp hφ.tendsto_atTop
    have hd : Tendsto (fun n => deriv (S (φ n)) r) atTop (𝓝 (deriv f r)) := by
      simpa only [sub_add_cancel,zero_add] using hz.add_const (deriv f r)
    have hp' : Tendsto (fun n => deriv (S (φ n)) r) atTop
        (𝓝 (spectralHarmonicDerivative ell R v r)) := by
      simpa only [hs] using hp
    exact tendsto_nhds_unique hp' hd
  refine ⟨v,?_,hderiv⟩
  intro r hr
  have ht : Tendsto (fun n => S n r) atTop
      (𝓝 (spectralHarmonicRepresentative ell R hR v r)) := by
    have hp := ((spectralRadialPointValue R hR r hr.1).comp
      (spectralHarmonicRadialForget ell R)).continuous.continuousAt.tendsto.comp hv
    simpa only [u,Function.comp_def,ContinuousLinearMap.comp_apply,
      spectralHarmonicRadialForget_smooth,spectralRadialPointValue_smooth R hR r hr.1 hr.2,
      spectralHarmonicRepresentative,spectralRadialRepresentative,dite_eq_left hr.1] using hp
  have hz : Tendsto (fun n => S n r-f r) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => e n*R)
    · intro n
      exact (hS n r ⟨hr.1.le,hr.2⟩).1
    · simpa only [zero_mul] using he0.mul_const R
  have hfval : Tendsto (fun n => S n r) atTop (𝓝 (f r)) := by
    simpa only [sub_add_cancel,zero_add] using hz.add_const (f r)
  exact tendsto_nhds_unique ht hfval

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservedComplexLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex observation operators for the compact-pencil construction. -/

open Set Filter Topology InnerProductSpace
namespace DefocusingNLS

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem observedComplexInverse_apply (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hR : 0 < R) (n : ℕ) (u : SpectralHarmonicPair ell R) :
    s.observedComplexInverse ell hR n u =
      s.observedInverse ell hR n (toDual ℝ (SpectralHarmonicPair ell R) u) := rfl

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicComplexForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact complex form recovered by testing the real variational equation with v and i v. -/

namespace DefocusingNLS

private theorem compatible_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [InnerProductSpace ℝ E] (x y : E) :
    (inner ℂ x y).re=inner ℝ x y := by
  exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (𝕜 := ℂ) x y).trans
      (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y).symm

theorem spectralHarmonicComplexForm_re (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicEnergy ell R) :
    (spectralHarmonicComplexForm ell R w u v).re=spectralHarmonicForm ell R w u v := by
  simp only [spectralHarmonicComplexForm,Complex.add_re,compatible_re_inner]
  rfl

theorem spectralHarmonicPairComplexForm_re (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicPair ell R) :
    (spectralHarmonicPairComplexForm ell R w u v).re=spectralHarmonicPairForm ell R w u v := by
  simp only [spectralHarmonicPairComplexForm,Complex.add_re,spectralHarmonicComplexForm_re]
  rfl

theorem spectralHarmonicPairInner_re (ell : ℕ) (R : ℝ)
    (u v : SpectralHarmonicPair ell R) : (inner ℂ u v).re=inner ℝ u v :=
  compatible_re_inner u v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilVariational
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The compact-pencil kernels are exactly the penalized and constrained weak
equations, with no regularity or eigenfunction identification assumed. -/

open InnerProductSpace
namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

theorem penaltyForm_coercive (s : SpectralPenaltyFamily R l) (ell n : ℕ) :
    IsCoercive (s.penaltyForm ell n) := by
  apply spectralCoercivePenaltyForm_coercive _ s.lower s.lower_pos
    (spectralHarmonicPairForm_lower ell R (s.weight n) s.lower
      (s.radial_lower n) (s.angular_lower n))
  · exact spectralWeightedPressure_nonneg R (s.weight n)
      ((s.radial_lower n).mono (fun _ h => s.lower_pos.le.trans h)) (s.pressure n)
      (s.pressure_measurable n) (s.pressure_bound n) (s.pressure_nonneg n)
  · exact s.scale_pos n

theorem inverse_unique (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) (u : SpectralHarmonicPair ell R)
    (hu : ∀ v, s.penaltyForm ell n u v=F v) : u=s.inverse ell n F :=
  spectralCoerciveInverse_unique (s.penaltyForm ell n) (s.penaltyForm_coercive ell n) F u hu

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightExt
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coefficient multiplier depends only on the density. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralRadialWeightMultiplier_eq_of_density (R : ℝ)
    (w v : SpectralHarmonicWeight R) (h : w.density=v.density) :
    spectralRadialWeightMultiplier R w=spectralRadialWeightMultiplier R v := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [spectralL2ComplexMultiplier_ae (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound f,
    spectralL2ComplexMultiplier_ae (radialPressureMeasure R) v.density
      v.radial_measurable v.bound v.radial_bound f] with r hw hv
  dsimp only [spectralRadialWeightMultiplier]
  rw [hw,hv,h]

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeRobin
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact passage from the physical two-channel boundary condition to the
profile gauge used by the coercive weak formulation. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralGaugeColumns_det (q : ℂ) (hq : q ≠ 0) :
    spectralValueDet (q,star q) (Complex.I*q,-Complex.I*star q) ≠ 0 := by
  have hs : star q ≠ 0 := star_ne_zero.mpr hq
  change q*(-Complex.I*star q)-star q*(Complex.I*q) ≠ 0
  rw [show q*(-Complex.I*star q)-star q*(Complex.I*q)=
    (-2*Complex.I)*(q*star q) by ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (mul_ne_zero hq hs)

theorem spectralGaugeInverse_columns (q : ℂ) (hq : q ≠ 0) (x : ℂ × ℂ) :
    spectralGaugeInverse q (spectralGaugeColumns q x)=x :=
  spectralValueInverse_apply_columns _ _ x (spectralGaugeColumns_det q hq)

theorem spectralGaugeColumns_inverse (q : ℂ) (hq : q ≠ 0) (x : ℂ × ℂ) :
    spectralGaugeColumns q (spectralGaugeInverse q x)=x :=
  spectralTwoColumns_apply_inverse _ _ x (spectralGaugeColumns_det q hq)

theorem spectralGaugeRobin_condition (q dq : ℂ) (hq : q ≠ 0)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x dx : ℂ × ℂ) :
    spectralGaugeColumns q dx+spectralGaugeColumns dq x=M (spectralGaugeColumns q x) ↔
      dx=spectralGaugeRobin q dq M x := by
  constructor
  · intro h
    have he := eq_sub_iff_add_eq.mpr h
    calc
      dx = spectralGaugeInverse q (spectralGaugeColumns q dx) :=
        (spectralGaugeInverse_columns q hq dx).symm
      _ = spectralGaugeInverse q (M (spectralGaugeColumns q x)-spectralGaugeColumns dq x) :=
        congrArg (spectralGaugeInverse q) he
      _ = spectralGaugeRobin q dq M x := rfl
  · intro h
    have he : spectralGaugeColumns q dx=M (spectralGaugeColumns q x)-spectralGaugeColumns dq x := by
      rw [h]
      exact spectralGaugeColumns_inverse q hq _
    exact eq_sub_iff_add_eq.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalGaugePair
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value, slope and core traces of the physical two-channel profile gauge. -/

open Set
namespace DefocusingNLS

theorem spectralPhysicalGaugePair_value (Q f g : ℝ → ℂ) (r : ℝ) :
    spectralPhysicalValueMap (spectralPhysicalGaugePair Q f g r)=
      spectralGaugeColumns (Q r) (f r,g r) := by
  apply Prod.ext <;>
    simp [spectralPhysicalValueMap,spectralPhysicalGaugePair,spectralGaugeColumns,
      spectralTwoColumns] <;> ring

theorem spectralPhysicalGaugePair_slope (Q f g : ℝ → ℂ) (r : ℝ) :
    spectralPhysicalDerivativeMap (spectralPhysicalGaugePair Q f g r)=
      spectralGaugeColumns (Q r) (deriv f r,deriv g r)+
        spectralGaugeColumns (deriv Q r) (f r,g r) := by
  apply Prod.ext <;>
    simp [spectralPhysicalDerivativeMap,spectralPhysicalGaugePair,spectralGaugeColumns,
      spectralTwoColumns] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeMembership
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual C1 physical channels give vectors in the weighted gauge energy space. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedGaugeJet (k : ℕ) (hk : 1 ≤ k) (n ell : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R)
    (F G : ℝ → ℂ) (hF : ContDiff ℝ k F) (hG : ContDiff ℝ k G) :
    ∃ f g : ℝ → ℂ, ContDiff ℝ k f ∧ ContDiff ℝ k g ∧
      ∃ u : SpectralHarmonicPair ell R,
      (∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r) ∧
      (∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r) ∧
      (spectralHarmonicDerivative ell R u.fst =ᵐ[radialPressureMeasure R] deriv f) ∧
      (spectralHarmonicDerivative ell R u.snd =ᵐ[radialPressureMeasure R] deriv g) ∧
      (∀ r, (radialMatchedEvenProfile n z r*(f r+Complex.I*g r),
        star (radialMatchedEvenProfile n z r)*(f r-Complex.I*g r))=(F r,G r)) ∧
      ∀ r ∈ Ioc 0 R,
      spectralPhysicalValueMap (spectralPhysicalGaugePair (radialMatchedProfile n z)
        (spectralHarmonicRepresentative ell R hR u.fst)
        (spectralHarmonicRepresentative ell R hR u.snd) r)=(F r,G r) := by
  let Q := radialMatchedEvenProfile n z
  have hQ : ContDiff ℝ k Q := (radialMatchedEvenProfile_contDiff n z hX hz).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hQn (r : ℝ) : Q r ≠ 0 := radialMatchedEvenProfile_ne_zero n z hX r
  have hQs : ContDiff ℝ k (fun r => star (Q r)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hQ
  have hQsn (r : ℝ) : star (Q r) ≠ 0 := star_ne_zero.mpr (hQn r)
  let f := fun r => (1/2 : ℂ)*(F r/Q r+G r/star (Q r))
  let g := fun r => (1/(2*Complex.I) : ℂ)*(F r/Q r-G r/star (Q r))
  have hf : ContDiff ℝ k f := by
    dsimp only [f]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul
      ((hF.mul (hQ.inv hQn)).add (hG.mul (hQs.inv hQsn)))
  have hg : ContDiff ℝ k g := by
    dsimp only [g]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul
      ((hF.mul (hQ.inv hQn)).sub (hG.mul (hQs.inv hQsn)))
  have hinverse (r : ℝ) : (Q r*(f r+Complex.I*g r),
      star (Q r)*(f r-Complex.I*g r))=(F r,G r) := by
    dsimp only [f,g]
    apply Prod.ext <;> dsimp only <;> field_simp [hQn r,hQsn r,Complex.I_ne_zero] <;> ring
  obtain ⟨u,hu,hdu⟩ := spectralC1HarmonicJet ell R hR f (hf.of_le (by exact_mod_cast hk))
  obtain ⟨v,hv,hdv⟩ := spectralC1HarmonicJet ell R hR g (hg.of_le (by exact_mod_cast hk))
  let w : SpectralHarmonicPair ell R := WithLp.toLp 2 (u,v)
  refine ⟨f,g,hf,hg,w,hu,hv,hdu,hdv,hinverse,fun r hr => ?_⟩
  change spectralPhysicalValueMap (spectralPhysicalGaugePair (radialMatchedProfile n z)
    (spectralHarmonicRepresentative ell R hR u)
    (spectralHarmonicRepresentative ell R hR v) r)=(F r,G r)
  have he : Q r=radialMatchedProfile n z r := radialMatchedEvenProfile_nonneg n z r hr.1.le
  have hn : radialMatchedProfile n z r ≠ 0 := radialMatchedProfile_ne_zero n z hX r hr.1.le
  have hns : star (radialMatchedProfile n z r) ≠ 0 := star_ne_zero.mpr hn
  change (radialMatchedProfile n z r*(spectralHarmonicRepresentative ell R hR u r+
      Complex.I*spectralHarmonicRepresentative ell R hR v r),
    star (radialMatchedProfile n z r)*(spectralHarmonicRepresentative ell R hR u r-
      Complex.I*spectralHarmonicRepresentative ell R hR v r))=(F r,G r)
  rw [hu r hr,hv r hr]
  dsimp only [f,g]
  rw [he]
  apply Prod.ext <;> dsimp only <;> field_simp [hn,hns,Complex.I_ne_zero] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialProductGauge
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Product cancellation for the radial stationary-profile gauge. -/

namespace DefocusingNLS

/-- The stationary equation cancels every zeroth-order term of a radial product. -/
theorem spectralRadialProductGauge (r a b p η σ q dq ddq u du ddu : ℂ)
    (hq : q ≠ 0)
    (hstat : σ*Complex.I*(ddq+11/r*dq)-r/2*dq+
      (-a+σ*Complex.I*b)*q-σ*Complex.I*p*q=0) :
    σ*Complex.I*(ddq*u+2*dq*du+q*ddu+11/r*(dq*u+q*du)-η/r^2*(q*u))-
      r/2*(dq*u+q*du)+(-a+σ*Complex.I*b)*(q*u)-σ*Complex.I*p*(q*u)=
    q*(σ*Complex.I*(ddu+(11/r+2*dq/q)*du-η/r^2*u)-r/2*du) := by
  have hc : q*(2*dq/q)=2*dq := by field_simp
  linear_combination u*hstat-σ*Complex.I*du*hc

/-- The two circular equations split into the real-coordinate complexification.
The variables remain complex; no reality hypothesis is imposed on an eigenmode. -/
theorem spectralCircularGaugeSplit (r η lam m p qlog qbarlog f df ddf g dg ddg : ℂ)
    (hp : lam*(f+Complex.I*g)=
      Complex.I*(ddf+Complex.I*ddg+(11/r+2*qlog)*(df+Complex.I*dg)-
        η/r^2*(f+Complex.I*g))-r/2*(df+Complex.I*dg)-2*Complex.I*m*p*f)
    (hm : lam*(f-Complex.I*g)=
      -Complex.I*(ddf-Complex.I*ddg+(11/r+2*qbarlog)*(df-Complex.I*dg)-
        η/r^2*(f-Complex.I*g))-r/2*(df-Complex.I*dg)+2*Complex.I*m*p*f) :
    lam*f=-(ddg+(11/r+qlog+qbarlog)*dg-η/r^2*g)-
        (r/2-Complex.I*(qlog-qbarlog))*df ∧
    lam*g=ddf+(11/r+qlog+qbarlog)*df-η/r^2*f-
        (r/2-Complex.I*(qlog-qbarlog))*dg-2*m*p*f := by
  have hI3 : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq]; ring
  constructor
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) (hp+hm)/2
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq,hI3] <;> ring))
      -Complex.I*(hp-hm)/2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialGaugeCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Radial product jets and the exact two-channel power-polynomial cancellation. -/

namespace DefocusingNLS

 theorem spectralRadialProduct_deriv_two (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (r : ℝ) :
    deriv (deriv (fun t => f t*g t)) r=
      deriv (deriv f) r*g r+2*deriv f r*deriv g r+f r*deriv (deriv g) r := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hd : deriv (fun t => f t*g t)=fun t => deriv f t*g t+f t*deriv g t := by
    funext t
    exact ((hf1 t).hasDerivAt.mul (hg1 t).hasDerivAt).deriv
  rw [hd]
  calc
    _ = (deriv (deriv f) r*g r+deriv f r*deriv g r)+
        (deriv f r*deriv g r+f r*deriv (deriv g) r) :=
      ((hf2 r).hasDerivAt.mul (hg1 r).hasDerivAt |>.add
        ((hf1 r).hasDerivAt.mul (hg2 r).hasDerivAt)).deriv
    _ = _ := by ring

theorem spectralPowerGauge (m : ℕ) (q u v : ℂ) :
    (((m+1 : ℕ) : ℂ)*q^m*star q^m)*(q*u)+
        ((m : ℂ)*q^(m+1)*star q^(m-1))*(star q*v)=
      ((‖q‖^(2*m) : ℝ) : ℂ)*q*(((m+1 : ℕ) : ℂ)*u+(m : ℂ)*v) := by
  rw [← oddPowerNonlinearity_eq]
  cases m with
  | zero => simp [oddPowerNonlinearity]
  | succ m =>
    simp only [oddPowerNonlinearity,Nat.succ_sub_one,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem spectralPowerGauge_conjugate (m : ℕ) (q u v : ℂ) :
    star (((m+1 : ℕ) : ℂ)*q^m*star q^m)*(star q*v)+
        star ((m : ℂ)*q^(m+1)*star q^(m-1))*(q*u)=
      ((‖q‖^(2*m) : ℝ) : ℂ)*star q*(((m+1 : ℕ) : ℂ)*v+(m : ℂ)*u) := by
  have h := spectralPowerGauge m (star q) v u
  simp only [star_mul,star_pow,star_star,star_natCast]
  simp only [star_star,norm_star] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem spectralRadialLinearizedProduct (m : ℕ)
    (r a b η q dq ddq u du ddu v : ℂ) (hq : q ≠ 0)
    (hstat : Complex.I*(ddq+11/r*dq)-r/2*dq+(-a+Complex.I*b)*q-
      Complex.I*((‖q‖^(2*m) : ℝ) : ℂ)*q=0) :
    Complex.I*(ddq*u+2*dq*du+q*ddu+11/r*(dq*u+q*du)-η/r^2*(q*u))-
      r/2*(dq*u+q*du)+(-a+Complex.I*b)*(q*u)-Complex.I*
        ((((m+1 : ℕ) : ℂ)*q^m*star q^m)*(q*u)+
          ((m : ℂ)*q^(m+1)*star q^(m-1))*(star q*v))=
    q*(Complex.I*(ddu+(11/r+2*dq/q)*du-η/r^2*u)-r/2*du-
      Complex.I*(m : ℂ)*((‖q‖^(2*m) : ℝ) : ℂ)*(u+v)) := by
  rw [spectralPowerGauge]
  have h := spectralRadialProductGauge r a b ((‖q‖^(2*m) : ℝ) : ℂ)
    η 1 q dq ddq u du ddu hq (by simpa only [one_mul] using hstat)
  simp only [one_mul] at h
  push_cast at h ⊢
  linear_combination h

theorem spectralRadialLinearizedConjugate (m : ℕ)
    (r a b η q dq ddq u du ddu v : ℂ) (hq : star q ≠ 0)
    (hstat : -Complex.I*(ddq+11/r*dq)-r/2*dq+(-a-Complex.I*b)*star q+
      Complex.I*((‖q‖^(2*m) : ℝ) : ℂ)*star q=0) :
    -Complex.I*(ddq*u+2*dq*du+star q*ddu+11/r*(dq*u+star q*du)-η/r^2*(star q*u))-
      r/2*(dq*u+star q*du)+(-a-Complex.I*b)*(star q*u)+Complex.I*
        (star (((m+1 : ℕ) : ℂ)*q^m*star q^m)*(star q*u)+
          star ((m : ℂ)*q^(m+1)*star q^(m-1))*(q*v))=
    star q*(-Complex.I*(ddu+(11/r+2*dq/star q)*du-η/r^2*u)-r/2*du+
      Complex.I*(m : ℂ)*((‖q‖^(2*m) : ℝ) : ℂ)*(u+v)) := by
  rw [spectralPowerGauge_conjugate]
  have h := spectralRadialProductGauge r a b ((‖q‖^(2*m) : ℝ) : ℂ)
    η (-1) (star q) dq ddq u du ddu hq (by
      simpa only [neg_mul,one_mul,mul_neg,neg_neg,sub_eq_add_neg] using hstat)
  simp only [neg_mul,one_mul] at h
  push_cast at h ⊢
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialEigenpairGauge
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical radial eigenvalue equation conjugates to the circular gauge system. -/

namespace DefocusingNLS

theorem spectralRadialEigenpairGauge (a b : ℝ) (m : ℕ) (η lam : ℂ)
    (Q U V : ℝ → ℂ) (hQ : ContDiff ℝ 2 Q)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (he : IsHarmonicRadialEigenpair a b m Q η lam
      (fun r => Q r*U r) (fun r => star (Q r)*V r))
    (r : ℝ) (hr : 0 < r) (hQn : Q r ≠ 0)
    (hstat : Complex.I*(deriv (deriv Q) r+11/(r : ℂ)*deriv Q r)-
      (r : ℂ)/2*deriv Q r+(-(a : ℂ)+Complex.I*(b : ℂ))*Q r-
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*Q r=0) :
    (lam*U r=Complex.I*(deriv (deriv U) r+
      (11/(r : ℂ)+2*deriv Q r/Q r)*deriv U r-η/(r : ℂ)^2*U r)-
      (r : ℂ)/2*deriv U r-
      Complex.I*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*(U r+V r)) ∧
    (lam*V r= -Complex.I*(deriv (deriv V) r+
      (11/(r : ℂ)+2*star (deriv Q r)/star (Q r))*deriv V r-η/(r : ℂ)^2*V r)-
      (r : ℂ)/2*deriv V r+
      Complex.I*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*(V r+U r)) := by
  let Qb := fun t => star (Q t)
  have hQb : ContDiff ℝ 2 Qb := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hQ
  have hprod : deriv (fun t => Q t*U t) r=deriv Q r*U r+Q r*deriv U r :=
    ((hQ.differentiable (by norm_num) r).hasDerivAt.mul
      (hU.differentiable (by norm_num) r).hasDerivAt).deriv
  have hprodb : deriv (fun t => Qb t*V t) r=deriv Qb r*V r+Qb r*deriv V r :=
    ((hQb.differentiable (by norm_num) r).hasDerivAt.mul
      (hV.differentiable (by norm_num) r).hasDerivAt).deriv
  have hstatb : -Complex.I*(deriv (deriv Qb) r+11/(r : ℂ)*deriv Qb r)-
      (r : ℂ)/2*deriv Qb r+(-(a : ℂ)-Complex.I*(b : ℂ))*star (Q r)+
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*star (Q r)=0 := by
    dsimp only [Qb]
    rw [deriv.star',deriv.star']
    have h := congrArg star hstat
    simp only [Complex.star_def,map_add,map_sub,map_mul,map_div₀,map_neg,
      Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_zero] at h ⊢
    linear_combination h
  obtain ⟨hp,hm⟩ := he r hr
  rw [spectralRadialProduct_deriv_two Q U hQ hU r,hprod] at hp
  change lam*(Qb r*V r)=_ at hm
  rw [spectralRadialProduct_deriv_two Qb V hQb hV r,hprodb] at hm
  have hpalg := spectralRadialLinearizedProduct m (r : ℂ) a b η
    (Q r) (deriv Q r) (deriv (deriv Q) r) (U r) (deriv U r)
    (deriv (deriv U) r) (V r) hQn hstat
  have hmalg := spectralRadialLinearizedConjugate m (r : ℂ) a b η
    (Q r) (deriv Qb r) (deriv (deriv Qb) r) (V r) (deriv V r)
    (deriv (deriv V) r) (U r) (star_ne_zero.mpr hQn) hstatb
  push_cast at hp hm hpalg hmalg ⊢
  constructor
  · apply (mul_left_cancel₀ hQn)
    linear_combination hp+hpalg
  · have hd : deriv Qb r=star (deriv Q r) := deriv.star
    rw [hd] at hm hmalg
    apply (mul_left_cancel₀ (star_ne_zero.mpr hQn))
    change lam*(star (Q r)*V r)=_ at hm
    linear_combination hm+hmalg

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialRealGauge
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real-coordinate complexification of the actual two-channel radial equation. -/

namespace DefocusingNLS

theorem spectralRadialRealGauge (a b : ℝ) (m : ℕ) (η lam : ℂ)
    (Q f g : ℝ → ℂ) (hQ : ContDiff ℝ 2 Q)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q η lam
      (fun r => Q r*(f r+Complex.I*g r)) (fun r => star (Q r)*(f r-Complex.I*g r)))
    (r : ℝ) (hr : 0 < r) (hQn : Q r ≠ 0)
    (hstat : Complex.I*(deriv (deriv Q) r+11/(r : ℂ)*deriv Q r)-
      (r : ℂ)/2*deriv Q r+(-(a : ℂ)+Complex.I*(b : ℂ))*Q r-
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*Q r=0) :
    (lam*f r=-(deriv (deriv g) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv g r-
      η/(r : ℂ)^2*g r)-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv f r) ∧
    (lam*g r=deriv (deriv f) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv f r-
      η/(r : ℂ)^2*f r-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv g r-
      2*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*f r) := by
  let U := fun t => f t+Complex.I*g t
  let V := fun t => f t-Complex.I*g t
  have hU : ContDiff ℝ 2 U := hf.add (contDiff_const.mul hg)
  have hV : ContDiff ℝ 2 V := hf.sub (contDiff_const.mul hg)
  have hdu : deriv U=fun t => deriv f t+Complex.I*deriv g t := by
    funext t
    exact ((hf.differentiable (by norm_num) t).hasDerivAt.add
      ((hg.differentiable (by norm_num) t).hasDerivAt.const_mul Complex.I)).deriv
  have hdv : deriv V=fun t => deriv f t-Complex.I*deriv g t := by
    funext t
    exact ((hf.differentiable (by norm_num) t).hasDerivAt.sub
      ((hg.differentiable (by norm_num) t).hasDerivAt.const_mul Complex.I)).deriv
  have hf2 := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hg2 := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hddu : deriv (deriv U) r=deriv (deriv f) r+Complex.I*deriv (deriv g) r := by
    rw [hdu]
    exact ((hf2 r).hasDerivAt.add ((hg2 r).hasDerivAt.const_mul Complex.I)).deriv
  have hddv : deriv (deriv V) r=deriv (deriv f) r-Complex.I*deriv (deriv g) r := by
    rw [hdv]
    exact ((hf2 r).hasDerivAt.sub ((hg2 r).hasDerivAt.const_mul Complex.I)).deriv
  obtain ⟨hp,hm⟩ := spectralRadialEigenpairGauge a b m η lam Q U V hQ hU hV he r hr hQn hstat
  apply spectralCircularGaugeSplit (r : ℂ) η lam (m : ℂ)
    ((‖Q r‖^(2*m) : ℝ) : ℂ) (deriv Q r/Q r) (star (deriv Q r)/star (Q r))
    (f r) (deriv f r) (deriv (deriv f) r) (g r) (deriv g r) (deriv (deriv g) r)
  · rw [hddu,hdu] at hp
    dsimp only [U,V] at hp
    convert hp using 1
    all_goals try with_reducible_and_instances rfl
    ring
  · rw [hddv,hdv] at hm
    dsimp only [U,V] at hm
    convert hm using 1
    all_goals try with_reducible_and_instances rfl
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual physical radial eigenmodes yield classical gauge eigenmodes in the energy space. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedGauge_equation (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η lam : ℂ) (F G f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hpair : ∀ r, (radialMatchedEvenProfile n z r*(f r+Complex.I*g r),
      star (radialMatchedEvenProfile n z r)*(f r-Complex.I*g r))=(F r,G r))
    (he : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) η lam F G) :
    IsRadialLogGaugeEigenpair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) η lam f g := by
  let Q := radialMatchedEvenProfile n z
  have hF : (fun r => Q r*(f r+Complex.I*g r))=F := funext (fun r => congrArg Prod.fst (hpair r))
  have hG : (fun r => star (Q r)*(f r-Complex.I*g r))=G := funext (fun r => congrArg Prod.snd (hpair r))
  have hE : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      Q η lam (fun r => Q r*(f r+Complex.I*g r))
      (fun r => star (Q r)*(f r-Complex.I*g r)) := by
    rw [hF,hG]
    intro r hr
    simpa only [Q,radialMatchedEvenProfile_nonneg n z r hr.le] using he r hr
  intro r hr
  exact spectralRadialRealGauge _ _ _ η lam Q f g
    ((radialMatchedEvenProfile_contDiff n z hX hz).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hf hg hE r hr
    (radialMatchedEvenProfile_ne_zero n z hX r)
    (radialMatchedEvenProfile_stationary n z hX hz r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRepresentativeTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive-radius representative agrees with the completed outer trace. -/

namespace DefocusingNLS

theorem spectralRadialRepresentative_trace (R : ℝ) (hR : 0 < R)
    (u : SpectralRadialEnergy R) :
    spectralRadialRepresentative R hR u R=spectralRadialTrace R hR u := by
  have hnorm : ‖spectralPrimitiveKernel R R hR‖^2=0 := by
    simpa only [intervalIntegral.integral_same] using spectralPrimitiveKernel_norm_sq R R hR le_rfl
  have hz : spectralPrimitiveKernel R R hR=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [spectralRadialRepresentative,dite_eq_left hR]
  change spectralRadialTrace R hR u-inner ℂ (spectralPrimitiveKernel R R hR)
    (spectralRadialDerivative R u)=spectralRadialTrace R hR u
  rw [hz,inner_zero_left,sub_zero]

theorem spectralHarmonicRepresentative_trace (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    (spectralHarmonicRepresentative ell R hR u.fst R,
      spectralHarmonicRepresentative ell R hR u.snd R)=spectralHarmonicPairTraces ell R hR u := by
  change (spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.fst) R,
    spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.snd) R)=_
  rw [spectralRadialRepresentative_trace,spectralRadialRepresentative_trace]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservationZero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing positive-radius representatives annihilate the compact observation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicObservation_coordinates (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    spectralHarmonicObservation ell R hR u=
      ((spectralHarmonicValue ell R u.fst,spectralHarmonicValue ell R u.snd),
        (spectralHarmonicRepresentative ell R hR u.fst R,
          spectralHarmonicRepresentative ell R hR u.snd R)) := by
  rw [spectralHarmonicRepresentative_trace]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSmoothPairTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Schwartz tests in both coordinates determine the complete weak equation. -/

open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralPairFunctional_ext (ell : ℕ) (R : ℝ)
    (L M : SpectralHarmonicPair ell R →L[ℝ] ℝ)
    (hf : ∀ f : 𝓢(ℝ,ℂ), L (spectralFirstTest ell R f)=M (spectralFirstTest ell R f))
    (hg : ∀ f : 𝓢(ℝ,ℂ), L (spectralSecondTest ell R f)=M (spectralSecondTest ell R f)) :
    L=M := by
  let J := (WithLp.prodContinuousLinearEquiv 2 ℂ
    (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R)).symm
  have hfirst : (fun v : SpectralHarmonicEnergy ell R => L (J (v,0)))=
      (fun v : SpectralHarmonicEnergy ell R => M (J (v,0))) :=
    (spectralHarmonicSmooth_dense ell R).equalizer
      (L.continuous.comp (J.continuous.comp (continuous_id.prodMk continuous_const)))
      (M.continuous.comp (J.continuous.comp (continuous_id.prodMk continuous_const))) (funext hf)
  have hsecond : (fun v : SpectralHarmonicEnergy ell R => L (J (0,v)))=
      (fun v : SpectralHarmonicEnergy ell R => M (J (0,v))) :=
    (spectralHarmonicSmooth_dense ell R).equalizer
      (L.continuous.comp (J.continuous.comp (continuous_const.prodMk continuous_id)))
      (M.continuous.comp (J.continuous.comp (continuous_const.prodMk continuous_id))) (funext hg)
  apply DFunLike.ext
  intro v
  have hv : v=J (v.fst,0)+J (0,v.snd) := by
    change v=WithLp.toLp 2 (v.fst,0)+WithLp.toLp 2 (0,v.snd)
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ
      (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R)).injective
    change (v.fst,v.snd)=(v.fst+0,0+v.snd)
    simp
  rw [hv,map_add,map_add,congrFun hfirst,congrFun hsecond]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical representatives and their exact completed-space test pairings. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicValue_classical_ae (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) (f : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r) :
    spectralHarmonicValue ell R u =ᵐ[radialPressureMeasure R] f := by
  filter_upwards [spectralRadialRepresentative_ae R hR (spectralHarmonicRadialForget ell R u),
    radialPressureMeasure_ae_positive R] with r he hr
  exact he.symm.trans (hf r hr)

theorem spectralHarmonicClassical_zero_of_value (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) (f : ℝ → ℂ) (hfc : ContinuousOn f (Icc 0 R))
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r)
    (hu : spectralHarmonicValue ell R u=0) : ∀ r ∈ Icc 0 R, f r=0 := by
  have hzero : spectralHarmonicValue ell R u =ᵐ[radialPressureMeasure R] (0 : ℝ → ℂ) := by
    rw [hu]
    exact Lp.coeFn_zero ℂ 2 (radialPressureMeasure R)
  have hv := (spectralHarmonicValue_classical_ae ell R hR u f hf).symm.trans hzero
  exact Measure.eqOn_Icc_of_ae_eq volume hR.ne
    ((spectralRadialVolume_absolutelyContinuous R).ae_le hv) hfc continuousOn_const

theorem spectralObservation_ne_zero_of_classical (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) (f g : ℝ → ℂ)
    (hfc : ContinuousOn f (Icc 0 R)) (hgc : ContinuousOn g (Icc 0 R))
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r)
    (hg : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r)
    (hne : ∃ r ∈ Icc 0 R, f r ≠ 0 ∨ g r ≠ 0) :
    spectralHarmonicObservation ell R hR u ≠ 0 := by
  intro hz
  rw [spectralHarmonicObservation_coordinates] at hz
  have huf : spectralHarmonicValue ell R u.fst=0 := congrArg (fun v => v.1.1) hz
  have hug : spectralHarmonicValue ell R u.snd=0 := congrArg (fun v => v.1.2) hz
  obtain ⟨r,hr,hfne | hgne⟩ := hne
  · exact hfne (spectralHarmonicClassical_zero_of_value ell R hR u.fst f hfc hf huf r hr)
  · exact hgne (spectralHarmonicClassical_zero_of_value ell R hR u.snd g hgc hg hug r hr)

private theorem realPart_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [InnerProductSpace ℝ E] (u v : E) :
    (inner ℂ u v).re=inner ℝ u v :=
  (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) u v).trans
    (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v).symm

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem penaltyComplexForm_re (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (u v : SpectralHarmonicPair ell R) :
    (s.penaltyComplexForm ell n u v).re=s.penaltyForm ell n u v := by
  simp only [penaltyComplexForm,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,spectralHarmonicPairComplexForm_re,realPart_inner]
  rfl

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularSourceGauge
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The inhomogeneous circular gauge retains the physical Jordan source. -/

namespace DefocusingNLS

theorem spectralCircularSourceGaugeSplit (r η lam m p qlog qbarlog f df ddf g dg ddg F G : ℂ)
    (hp : lam*(f+Complex.I*g)+(F+Complex.I*G)=
      Complex.I*(ddf+Complex.I*ddg+(11/r+2*qlog)*(df+Complex.I*dg)-
        η/r^2*(f+Complex.I*g))-r/2*(df+Complex.I*dg)-2*Complex.I*m*p*f)
    (hm : lam*(f-Complex.I*g)+(F-Complex.I*G)=
      -Complex.I*(ddf-Complex.I*ddg+(11/r+2*qbarlog)*(df-Complex.I*dg)-
        η/r^2*(f-Complex.I*g))-r/2*(df-Complex.I*dg)+2*Complex.I*m*p*f) :
    lam*f+F=-(ddg+(11/r+qlog+qbarlog)*dg-η/r^2*g)-
        (r/2-Complex.I*(qlog-qbarlog))*df ∧
    lam*g+G=ddf+(11/r+qlog+qbarlog)*df-η/r^2*f-
        (r/2-Complex.I*(qlog-qbarlog))*dg-2*m*p*f := by
  have hI3 : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq]; ring
  constructor
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) (hp+hm)/2
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq,hI3] <;> ring))
      -Complex.I*(hp-hm)/2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialSourceGauge
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The stationary-profile gauge transports an actual radial source pair. -/

namespace DefocusingNLS

theorem spectralRadialSourceGauge (a b : ℝ) (m : ℕ) (η lam : ℂ)
    (Q U V S T : ℝ → ℂ) (hQ : ContDiff ℝ 2 Q)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (he : IsHarmonicRadialSourcePair a b m Q η lam
      (fun r => Q r*U r) (fun r => star (Q r)*V r)
      (fun r => Q r*S r) (fun r => star (Q r)*T r))
    (r : ℝ) (hr : 0 < r) (hQn : Q r ≠ 0)
    (hstat : Complex.I*(deriv (deriv Q) r+11/(r : ℂ)*deriv Q r)-
      (r : ℂ)/2*deriv Q r+(-(a : ℂ)+Complex.I*(b : ℂ))*Q r-
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*Q r=0) :
    (lam*U r+S r=Complex.I*(deriv (deriv U) r+
      (11/(r : ℂ)+2*deriv Q r/Q r)*deriv U r-η/(r : ℂ)^2*U r)-
      (r : ℂ)/2*deriv U r-
      Complex.I*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*(U r+V r)) ∧
    (lam*V r+T r= -Complex.I*(deriv (deriv V) r+
      (11/(r : ℂ)+2*star (deriv Q r)/star (Q r))*deriv V r-η/(r : ℂ)^2*V r)-
      (r : ℂ)/2*deriv V r+
      Complex.I*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*(V r+U r)) := by
  let Qb := fun t => star (Q t)
  have hQb : ContDiff ℝ 2 Qb := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hQ
  have hprod : deriv (fun t => Q t*U t) r=deriv Q r*U r+Q r*deriv U r :=
    ((hQ.differentiable (by norm_num) r).hasDerivAt.mul
      (hU.differentiable (by norm_num) r).hasDerivAt).deriv
  have hprodb : deriv (fun t => Qb t*V t) r=deriv Qb r*V r+Qb r*deriv V r :=
    ((hQb.differentiable (by norm_num) r).hasDerivAt.mul
      (hV.differentiable (by norm_num) r).hasDerivAt).deriv
  have hstatb : -Complex.I*(deriv (deriv Qb) r+11/(r : ℂ)*deriv Qb r)-
      (r : ℂ)/2*deriv Qb r+(-(a : ℂ)-Complex.I*(b : ℂ))*star (Q r)+
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*star (Q r)=0 := by
    dsimp only [Qb]
    rw [deriv.star',deriv.star']
    have h := congrArg star hstat
    simp only [Complex.star_def,map_add,map_sub,map_mul,map_div₀,map_neg,
      Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_zero] at h ⊢
    linear_combination h
  obtain ⟨hp,hm⟩ := he r hr
  rw [spectralRadialProduct_deriv_two Q U hQ hU r,hprod] at hp
  change lam*(Qb r*V r)+Qb r*T r=_ at hm
  rw [spectralRadialProduct_deriv_two Qb V hQb hV r,hprodb] at hm
  have hpalg := spectralRadialLinearizedProduct m (r : ℂ) a b η
    (Q r) (deriv Q r) (deriv (deriv Q) r) (U r) (deriv U r)
    (deriv (deriv U) r) (V r) hQn hstat
  have hmalg := spectralRadialLinearizedConjugate m (r : ℂ) a b η
    (Q r) (deriv Qb r) (deriv (deriv Qb) r) (V r) (deriv V r)
    (deriv (deriv V) r) (U r) (star_ne_zero.mpr hQn) hstatb
  push_cast at hp hm hpalg hmalg ⊢
  constructor
  · apply (mul_left_cancel₀ hQn)
    linear_combination hp+hpalg
  · have hd : deriv Qb r=star (deriv Q r) := deriv.star
    rw [hd] at hm hmalg
    apply (mul_left_cancel₀ (star_ne_zero.mpr hQn))
    change lam*(star (Q r)*V r)+star (Q r)*T r=_ at hm
    linear_combination hm+hmalg

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialRealSourceGauge
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Generalized eigenmodes in real gauge coordinates have the same source coordinates. -/

namespace DefocusingNLS

theorem spectralRadialRealSourceGauge (a b : ℝ) (m : ℕ) (η lam : ℂ)
    (Q f g F G : ℝ → ℂ) (hQ : ContDiff ℝ 2 Q)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialSourcePair a b m Q η lam
      (fun r => Q r*(f r+Complex.I*g r)) (fun r => star (Q r)*(f r-Complex.I*g r))
      (fun r => Q r*(F r+Complex.I*G r)) (fun r => star (Q r)*(F r-Complex.I*G r)))
    (r : ℝ) (hr : 0 < r) (hQn : Q r ≠ 0)
    (hstat : Complex.I*(deriv (deriv Q) r+11/(r : ℂ)*deriv Q r)-
      (r : ℂ)/2*deriv Q r+(-(a : ℂ)+Complex.I*(b : ℂ))*Q r-
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*Q r=0) :
    (lam*f r+F r=-(deriv (deriv g) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv g r-
      η/(r : ℂ)^2*g r)-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv f r) ∧
    (lam*g r+G r=deriv (deriv f) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv f r-
      η/(r : ℂ)^2*f r-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv g r-
      2*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*f r) := by
  let U := fun t => f t+Complex.I*g t
  let V := fun t => f t-Complex.I*g t
  have hU : ContDiff ℝ 2 U := hf.add (contDiff_const.mul hg)
  have hV : ContDiff ℝ 2 V := hf.sub (contDiff_const.mul hg)
  have hdu : deriv U=fun t => deriv f t+Complex.I*deriv g t := by
    funext t
    exact ((hf.differentiable (by norm_num) t).hasDerivAt.add
      ((hg.differentiable (by norm_num) t).hasDerivAt.const_mul Complex.I)).deriv
  have hdv : deriv V=fun t => deriv f t-Complex.I*deriv g t := by
    funext t
    exact ((hf.differentiable (by norm_num) t).hasDerivAt.sub
      ((hg.differentiable (by norm_num) t).hasDerivAt.const_mul Complex.I)).deriv
  have hf2 := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hg2 := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hddu : deriv (deriv U) r=deriv (deriv f) r+Complex.I*deriv (deriv g) r := by
    rw [hdu]
    exact ((hf2 r).hasDerivAt.add ((hg2 r).hasDerivAt.const_mul Complex.I)).deriv
  have hddv : deriv (deriv V) r=deriv (deriv f) r-Complex.I*deriv (deriv g) r := by
    rw [hdv]
    exact ((hf2 r).hasDerivAt.sub ((hg2 r).hasDerivAt.const_mul Complex.I)).deriv
  obtain ⟨hp,hm⟩ := spectralRadialSourceGauge a b m η lam Q U V
    (fun r => F r+Complex.I*G r) (fun r => F r-Complex.I*G r) hQ hU hV he r hr hQn hstat
  apply spectralCircularSourceGaugeSplit (r : ℂ) η lam (m : ℂ)
    ((‖Q r‖^(2*m) : ℝ) : ℂ) (deriv Q r/Q r) (star (deriv Q r)/star (Q r))
    (f r) (deriv f r) (deriv (deriv f) r) (g r) (deriv g r) (deriv (deriv g) r) (F r) (G r)
  · rw [hddu,hdu] at hp
    dsimp only [U,V] at hp
    convert hp using 1
    all_goals try with_reducible_and_instances rfl
    ring
  · rw [hddv,hdv] at hm
    dsimp only [U,V] at hm
    convert hm using 1
    all_goals try with_reducible_and_instances rfl
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSourceGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An actual radial Jordan source pair passes to the matched-profile gauge. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedGauge_source_equation (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η lam : ℂ) (F G f g F₀ G₀ f₀ g₀ : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hpair : ∀ r, (radialMatchedEvenProfile n z r*(f r+Complex.I*g r),
      star (radialMatchedEvenProfile n z r)*(f r-Complex.I*g r))=(F r,G r))
    (hpair₀ : ∀ r, (radialMatchedEvenProfile n z r*(f₀ r+Complex.I*g₀ r),
      star (radialMatchedEvenProfile n z r)*(f₀ r-Complex.I*g₀ r))=(F₀ r,G₀ r))
    (he : IsHarmonicRadialSourcePair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) η lam F G F₀ G₀) :
    IsRadialLogGaugeSourcePair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) η lam f g f₀ g₀ := by
  let Q := radialMatchedEvenProfile n z
  have hF : (fun r => Q r*(f r+Complex.I*g r))=F := funext (fun r => congrArg Prod.fst (hpair r))
  have hG : (fun r => star (Q r)*(f r-Complex.I*g r))=G := funext (fun r => congrArg Prod.snd (hpair r))
  have hF₀ : (fun r => Q r*(f₀ r+Complex.I*g₀ r))=F₀ := funext (fun r => congrArg Prod.fst (hpair₀ r))
  have hG₀ : (fun r => star (Q r)*(f₀ r-Complex.I*g₀ r))=G₀ := funext (fun r => congrArg Prod.snd (hpair₀ r))
  have hE : IsHarmonicRadialSourcePair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      Q η lam (fun r => Q r*(f r+Complex.I*g r))
      (fun r => star (Q r)*(f r-Complex.I*g r))
      (fun r => Q r*(f₀ r+Complex.I*g₀ r))
      (fun r => star (Q r)*(f₀ r-Complex.I*g₀ r)) := by
    rw [hF,hG,hF₀,hG₀]
    intro r hr
    simpa only [Q,radialMatchedEvenProfile_nonneg n z r hr.le] using he r hr
  intro r hr
  exact spectralRadialRealSourceGauge _ _ _ η lam Q f g f₀ g₀
    ((radialMatchedEvenProfile_contDiff n z hX hz).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hf hg hE r hr
    (radialMatchedEvenProfile_ne_zero n z hX r)
    (radialMatchedEvenProfile_stationary n z hX hz r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual lower-order spectral derivative contains the volume rotation
and the derivative of the outgoing boundary operator. -/

namespace DefocusingNLS

local instance instIsBoundedSMulComplexContinuousLinearMapIdProd_solutions {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    IsBoundedSMul ℂ ((F × F) × (ℂ × ℂ) →L[ℂ] E) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := (F × F) × (ℂ × ℂ) →L[ℂ] E))

theorem spectralSandwich_hasDerivAt {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : F →L[ℂ] G) (B : E →L[ℂ] F)
    (Q : ℂ → F →L[ℂ] F) (D : F →L[ℂ] F) (z : ℂ) (hQ : HasDerivAt Q D z) :
    HasDerivAt (fun w => (A.comp (Q w)).comp B) ((A.comp D).comp B) z := by
  let L : (F →L[ℂ] F) →L[ℂ] E →L[ℂ] G :=
    ((ContinuousLinearMap.compL ℂ E F G).flip B).comp
      (ContinuousLinearMap.compL ℂ F F G A)
  exact L.hasFDerivAt.comp_hasDerivAt z hQ

theorem spectralWeakOperator_hasDerivAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V D : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q A : F →L[ℂ] F) (c : ℂ) (B : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : ℂ) (hB : HasDerivAt B B' z) :
    HasDerivAt (fun w => spectralWeakOperator V D T Q A c w (B w))
      (spectralWeakOperatorSlope V T Q B') z := by
  let P := ContinuousLinearMap.fst ℂ (F × F) (ℂ × ℂ)
  let H := ContinuousLinearMap.snd ℂ (F × F) (ℂ × ℂ)
  let J := spectralPairSkew F
  let V₀ := ((spectralPairRiesz V).comp (Q.prodMap Q)).comp P
  let V₁ := ((spectralPairRiesz V).comp (Q.prodMap Q)).comp (J.comp P)
  let V₂ := ((spectralPairRiesz D).comp (A.prodMap A)).comp (J.comp P)
  have hb := spectralSandwich_hasDerivAt (spectralPairRiesz T) H B B' z hB
  have hr := ((hasDerivAt_id z).const_sub c).smul_const V₁
  have hd := (((hasDerivAt_const z V₀).add hr).add (hasDerivAt_const z V₂)).add hb
  simp only [zero_add, neg_smul, one_smul, add_zero] at hd
  convert! hd using 1
  all_goals try with_reducible_and_instances rfl

noncomputable local instance lowerOrderDerivativeNormed_rb55732_1 (ell : ℕ) (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup
theorem spectralLowerOrderOperator_hasDerivAt (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q A : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R) (c : ℂ)
    (B : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (B' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (z : ℂ) (hB : HasDerivAt B B' z) :
    HasDerivAt (fun w => spectralLowerOrderOperator ell R hR Q A c w (B w))
      (spectralLowerOrderSlope ell R hR Q B') z := by
  exact spectralWeakOperator_hasDerivAt _ _ _ _ _ _ _ _ _ hB

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactPencilDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter derivatives of finite-power compact pencils. -/

namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

attribute [local instance] OAI.DefocusingNLS.SpectralPenaltyFamily.compactDerivativeCoefficientNormed
attribute [local instance] OAI.DefocusingNLS.SpectralPenaltyFamily.compactDerivativePencilNormed
theorem compactPencil_hasDerivAt (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (hR : 0 < R)
    (K : ℂ → SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (D : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (ζ : ℂ) (hK : HasDerivAt K D ζ) :
    HasDerivAt (fun z => s.compactPencil ell hR n (K z))
      (s.compactPencil ell hR n D) ζ := by
  let L := ContinuousLinearMap.compL ℂ (SpectralRadialObservationSpace R)
    (SpectralHarmonicPair ell R) (SpectralRadialObservationSpace R)
      (s.observedComplexInverse ell hR n)
  exact L.hasFDerivAt.comp_hasDerivAt ζ hK

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual finite-power pencil derivative, with no limiting coefficient substituted. -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable local instance matchedWeakDerivativeNormed_rb55732_1 (ell : ℕ) (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup
theorem radialMatchedWeakOperator_hasDerivAt (n ell : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedMassFunction n z)
    (B : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (B' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (lam : ℂ) (hB : HasDerivAt B B' lam) :
    HasDerivAt (fun t => radialMatchedWeakOperator n ell z hX hm R hR t (B t))
      (spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B') lam := by
  have heq := spectralRadialWeightMultiplier_eq_of_density R w
    (spectralContinuousCoefficient R (radialMatchedMassFunction n z)
      (radialMatchedMassFunction_continuous n z hX hm)) hw
  unfold radialMatchedWeakOperator
  rw [← heq]
  exact spectralLowerOrderOperator_hasDerivAt ell R hR _ _ _ B B' lam hB

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservedSourceEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Inhomogeneous smooth tests determine the actual observed inverse and pencil chain. -/

open scoped SchwartzMap
namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

theorem observedComplexInverse_of_complex_tests (s : SpectralPenaltyFamily R l)
    (ell n : ℕ) (hR : 0 < R) (load u : SpectralHarmonicPair ell R)
    (hf : ∀ φ : 𝓢(ℝ,ℂ), star (s.penaltyComplexForm ell n u (spectralFirstTest ell R φ))=
      inner ℂ (spectralFirstTest ell R φ) load)
    (hg : ∀ φ : 𝓢(ℝ,ℂ), star (s.penaltyComplexForm ell n u (spectralSecondTest ell R φ))=
      inner ℂ (spectralSecondTest ell R φ) load) :
    s.observedComplexInverse ell hR n load=spectralHarmonicObservation ell R hR u := by
  let F := InnerProductSpace.toDual ℝ (SpectralHarmonicPair ell R) load
  have he : s.penaltyForm ell n u=F := by
    apply spectralPairFunctional_ext ell R
    · intro φ
      change _ = inner ℝ load (spectralFirstTest ell R φ)
      have h := congrArg Complex.re (hf φ)
      simpa only [Complex.star_def,Complex.conj_re,penaltyComplexForm_re,
        spectralHarmonicPairInner_re,real_inner_comm] using h
    · intro φ
      change _ = inner ℝ load (spectralSecondTest ell R φ)
      have h := congrArg Complex.re (hg φ)
      simpa only [Complex.star_def,Complex.conj_re,penaltyComplexForm_re,
        spectralHarmonicPairInner_re,real_inner_comm] using h
  have hu := s.inverse_unique ell n F u (fun v => DFunLike.congr_fun he v)
  rw [s.observedComplexInverse_apply]
  change spectralHarmonicObservation ell R hR (s.inverse ell n F)=_
  rw [← hu]

theorem compactPencil_source_of_complex_tests (s : SpectralPenaltyFamily R l)
    (ell n : ℕ) (hR : 0 < R)
    (K D : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (u v : SpectralHarmonicPair ell R)
    (hf : ∀ φ : 𝓢(ℝ,ℂ), star (s.penaltyComplexForm ell n u (spectralFirstTest ell R φ))=
      inner ℂ (spectralFirstTest ell R φ)
        (K (spectralHarmonicObservation ell R hR u)+D (spectralHarmonicObservation ell R hR v)))
    (hg : ∀ φ : 𝓢(ℝ,ℂ), star (s.penaltyComplexForm ell n u (spectralSecondTest ell R φ))=
      inner ℂ (spectralSecondTest ell R φ)
        (K (spectralHarmonicObservation ell R hR u)+D (spectralHarmonicObservation ell R hR v))) :
    spectralHarmonicObservation ell R hR u-
      s.compactPencil ell hR n K (spectralHarmonicObservation ell R hR u)=
      s.compactPencil ell hR n D (spectralHarmonicObservation ell R hR v) := by
  have h := s.observedComplexInverse_of_complex_tests ell n hR _ u hf hg
  rw [map_add] at h
  change s.compactPencil ell hR n K (spectralHarmonicObservation ell R hR u)+
    s.compactPencil ell hR n D (spectralHarmonicObservation ell R hR v)=
      spectralHarmonicObservation ell R hR u at h
  exact sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedClassicalSourcePencil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual classical source pairs satisfy the differentiated finite-power compact pencil. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

attribute [local instance] OAI.DefocusingNLS.classicalSourcePencilNormed
theorem radialMatchedClassical_source_pencil (n ell i : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R l : ℝ) (hR : 0 < R)
    (s : SpectralPenaltyFamily R l)
    (hw : (s.weight i).density=radialMatchedMassFunction n z)
    (hp : s.pressure i=fun r => ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)))
    (ha : s.scale i=radialShootingA n) (lam : ℂ) (f g f₀ g₀ : ℝ → ℂ)
    (hf₀ : Continuous f₀) (hg₀ : Continuous g₀)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeSourcePair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam f g f₀ g₀)
    (u : SpectralHarmonicPair ell R)
    (huf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r)
    (hug : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r)
    (hudf : spectralHarmonicDerivative ell R u.fst =ᵐ[radialPressureMeasure R] deriv f)
    (hudg : spectralHarmonicDerivative ell R u.snd =ᵐ[radialPressureMeasure R] deriv g)
    (u₀ : SpectralHarmonicPair ell R)
    (huf₀ : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u₀.fst r=f₀ r)
    (hug₀ : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u₀.snd r=g₀ r)
    (B : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (B' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : HasDerivAt B B' lam)
    (hb : (spectralGaugeFirstFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g R,
      spectralGaugeSecondFlux (radialMatchedMassFunction n z)
        (radialMatchedTransportFunction n z) f g R)=B lam (f R,g R)+B' (f₀ R,g₀ R)) :
    spectralHarmonicObservation ell R hR u-
      s.compactPencil ell hR i (radialMatchedWeakOperator n ell z hX hz R hR lam (B lam))
        (spectralHarmonicObservation ell R hR u)=
      deriv (fun t => s.compactPencil ell hR i
        (radialMatchedWeakOperator n ell z hX hz R hR t (B t))) lam
          (spectralHarmonicObservation ell R hR u₀) := by
  let K := fun t => radialMatchedWeakOperator n ell z hX hz R hR t (B t)
  let D := spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R (s.weight i)) B'
  have hK : HasDerivAt K D lam :=
    radialMatchedWeakOperator_hasDerivAt n ell z hX hz R hR (s.weight i) hw B B' lam hB
  have hP := s.compactPencil_hasDerivAt ell i hR K D lam hK
  change spectralHarmonicObservation ell R hR u-
    s.compactPencil ell hR i (K lam) (spectralHarmonicObservation ell R hR u)=
      deriv (fun t => s.compactPencil ell hR i (K t)) lam
        (spectralHarmonicObservation ell R hR u₀)
  rw [hP.deriv]
  apply s.compactPencil_source_of_complex_tests ell i hR (K lam) D u u₀
  · exact radialMatchedSource_first_test n ell i z hX hz R l hR s hw hp ha lam
      f g f₀ g₀ hf₀ hg₀ hf hg he u huf hug hudf hudg u₀ huf₀ hug₀ (B lam) B' hb
  · exact radialMatchedSource_second_test n ell i z hX hz R l hR s hw hp ha lam
      f g f₀ g₀ hf₀ hg₀ hf hg he u huf hug hudf hudg u₀ huf₀ hug₀ (B lam) B' hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxRobin
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The boundary operator of the weak flux equation is the weighted Robin operator. -/

namespace DefocusingNLS

theorem spectralFluxBoundary_apply (R μ A : ℝ)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x : ℂ × ℂ) :
    spectralFluxBoundary R μ A M x=
      ((R : ℂ)^11*((μ : ℂ)*(M x).1-(A : ℂ)*x.2),
       (R : ℂ)^11*((μ : ℂ)*(M x).2+(A : ℂ)*x.1)) := by
  apply Prod.ext <;>
    simp [spectralFluxBoundary,spectralPairSkew,smul_eq_mul]

theorem spectralFluxBoundary_condition (R μ A : ℝ) (hR : R ≠ 0) (hμ : μ ≠ 0)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x dx : ℂ × ℂ) :
    ((R : ℂ)^11*((μ : ℂ)*dx.1-(A : ℂ)*x.2),
     (R : ℂ)^11*((μ : ℂ)*dx.2+(A : ℂ)*x.1))=spectralFluxBoundary R μ A M x ↔ dx=M x := by
  rw [spectralFluxBoundary_apply]
  have hr : (R : ℂ)^11 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR)
  have hm : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  constructor
  · intro h
    have h₁ := mul_left_cancel₀ hr (congrArg Prod.fst h)
    have h₂ := mul_left_cancel₀ hr (congrArg Prod.snd h)
    apply Prod.ext
    · exact mul_left_cancel₀ hm (sub_left_inj.mp h₁)
    · exact mul_left_cancel₀ hm (add_right_cancel h₂)
  · rintro rfl
    rfl

theorem spectralGaugeFluxBoundary_condition (R μ A : ℝ) (hR : R ≠ 0) (hμ : μ ≠ 0)
    (q dq : ℂ) (hq : q ≠ 0) (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x dx : ℂ × ℂ) :
    ((R : ℂ)^11*((μ : ℂ)*dx.1-(A : ℂ)*x.2),
     (R : ℂ)^11*((μ : ℂ)*dx.2+(A : ℂ)*x.1))=
      spectralFluxBoundary R μ A (spectralGaugeRobin q dq M) x ↔
    spectralGaugeColumns q dx+spectralGaugeColumns dq x=M (spectralGaugeColumns q x) := by
  rw [spectralFluxBoundary_condition R μ A hR hμ]
  exact (spectralGaugeRobin_condition q dq hq M x dx).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxBoundaryDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The parameter derivative of the weighted Robin boundary operator. -/

namespace DefocusingNLS

theorem spectralFluxBoundary_hasDerivAt (R μ A : ℝ)
    (M : ℂ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : ℂ)
    (hM : HasDerivAt M M' z) :
    HasDerivAt (fun t => spectralFluxBoundary R μ A (M t)) (spectralFluxBoundarySlope R μ M') z := by
  exact ((hM.const_smul (μ : ℂ)).sub_const ((A : ℂ) • spectralPairSkew ℂ)).const_smul ((R : ℂ)^11)

theorem spectralFluxBoundary_chain_condition (R μ A : ℝ) (hR : R ≠ 0) (hμ : μ ≠ 0)
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x₀ x₁ dx₁ : ℂ × ℂ) :
    ((R : ℂ)^11*((μ : ℂ)*dx₁.1-(A : ℂ)*x₁.2),
      (R : ℂ)^11*((μ : ℂ)*dx₁.2+(A : ℂ)*x₁.1)) =
      spectralFluxBoundary R μ A M x₁ + spectralFluxBoundarySlope R μ M' x₀ ↔
    dx₁ = M x₁ + M' x₀ := by
  rw [spectralFluxBoundary_apply]
  have hr : (R : ℂ)^11 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR)
  have hm : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hS : spectralFluxBoundarySlope R μ M' x₀ =
      ((R : ℂ)^11*((μ : ℂ)*(M' x₀).1), (R : ℂ)^11*((μ : ℂ)*(M' x₀).2)) := by
    rfl
  rw [hS]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change _ = _ + _ at h₁ h₂
    apply Prod.ext
    · apply mul_left_cancel₀ hm
      apply mul_left_cancel₀ hr
      change _ = (R : ℂ)^11 * ((μ : ℂ)*((M x₁).1+(M' x₀).1))
      linear_combination h₁
    · apply mul_left_cancel₀ hm
      apply mul_left_cancel₀ hr
      change _ = (R : ℂ)^11 * ((μ : ℂ)*((M x₁).2+(M' x₀).2))
      linear_combination h₂
  · intro h
    rw [h]
    apply Prod.ext <;> change _ = _ + _ <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeRobinDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter differentiation commutes with the fixed profile gauge. -/

namespace DefocusingNLS

theorem spectralGaugeRobin_hasDerivAt (q dq : ℂ)
    (M : ℂ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : ℂ)
    (hM : HasDerivAt M M' z) :
    HasDerivAt (fun t => spectralGaugeRobin q dq (M t)) (spectralGaugeRobinSlope q M') z := by
  have h := (hasDerivAt_const z (spectralGaugeInverse q)).clm_comp
    ((hM.clm_comp (hasDerivAt_const z (spectralGaugeColumns q))).sub_const (spectralGaugeColumns dq))
  simpa only [ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,add_zero,zero_add,
    spectralGaugeRobin,spectralGaugeRobinSlope] using h

theorem spectralGaugeRobin_chain_condition (q dq : ℂ) (hq : q ≠ 0)
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x₀ x₁ dx₁ : ℂ × ℂ)
    (h : dx₁ = spectralGaugeRobin q dq M x₁ + spectralGaugeRobinSlope q M' x₀) :
    spectralGaugeColumns q dx₁ + spectralGaugeColumns dq x₁ =
      M (spectralGaugeColumns q x₁) + M' (spectralGaugeColumns q x₀) := by
  rw [h,map_add]
  have hbase := (spectralGaugeRobin_condition q dq hq M x₁ (spectralGaugeRobin q dq M x₁)).mpr rfl
  have hslope : spectralGaugeColumns q (spectralGaugeRobinSlope q M' x₀) = M' (spectralGaugeColumns q x₀) :=
    spectralGaugeColumns_inverse q hq _
  rw [hslope]
  linear_combination hbase

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalGaugeBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A classical physical Robin condition gives the exact weighted gauge flux. -/

namespace DefocusingNLS

theorem spectralPhysicalGaugeBoundary (R μ A : ℝ) (hR : R ≠ 0) (hμ : μ ≠ 0)
    (Q f g F G : ℝ → ℂ) (hQ : DifferentiableAt ℝ Q R)
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) (hQn : Q R ≠ 0)
    (hp : ∀ r, (Q r*(f r+Complex.I*g r),star (Q r)*(f r-Complex.I*g r))=(F r,G r))
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hM : (deriv F R,deriv G R)=M (F R,G R)) :
    ((R : ℂ)^11*((μ : ℂ)*deriv f R-(A : ℂ)*g R),
     (R : ℂ)^11*((μ : ℂ)*deriv g R+(A : ℂ)*f R))=
      spectralFluxBoundary R μ A (spectralGaugeRobin (Q R) (deriv Q R) M) (f R,g R) := by
  have hF : (fun r => Q r*(f r+Complex.I*g r))=F :=
    funext (fun r => congrArg Prod.fst (hp r))
  have hG : (fun r => star (Q r)*(f r-Complex.I*g r))=G :=
    funext (fun r => congrArg Prod.snd (hp r))
  have hdF := (hQ.hasDerivAt.mul (hf.hasDerivAt.add (hg.hasDerivAt.const_mul Complex.I))).deriv
  have hdG := (hQ.hasDerivAt.star.mul
    (hf.hasDerivAt.sub (hg.hasDerivAt.const_mul Complex.I))).deriv
  change deriv (fun r => Q r*(f r+Complex.I*g r)) R=
    deriv Q R*(f R+Complex.I*g R)+Q R*(deriv f R+Complex.I*deriv g R) at hdF
  change deriv (fun r => star (Q r)*(f r-Complex.I*g r)) R=
    star (deriv Q R)*(f R-Complex.I*g R)+star (Q R)*(deriv f R-Complex.I*deriv g R) at hdG
  rw [hF] at hdF
  rw [hG] at hdG
  apply (spectralGaugeFluxBoundary_condition R μ A hR hμ (Q R) (deriv Q R)
    hQn M (f R,g R) (deriv f R,deriv g R)).mpr
  have hv : spectralGaugeColumns (Q R) (f R,g R)=(F R,G R) := by
    rw [← spectralPhysicalGaugePair_value Q f g R]
    exact hp R
  rw [hv,← hM]
  rw [← spectralPhysicalGaugePair_slope]
  exact Prod.ext hdF.symm hdG.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalSourceBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A physical generalized mode induces exactly the differentiated weak boundary condition. -/

namespace DefocusingNLS

theorem spectralGaugeRobin_chain_iff (q dq : ℂ) (hq : q ≠ 0)
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x₀ x₁ dx₁ : ℂ × ℂ) :
    dx₁ = spectralGaugeRobin q dq M x₁ + spectralGaugeRobinSlope q M' x₀ ↔
      spectralGaugeColumns q dx₁ + spectralGaugeColumns dq x₁ =
        M (spectralGaugeColumns q x₁) + M' (spectralGaugeColumns q x₀) := by
  constructor
  · exact spectralGaugeRobin_chain_condition q dq hq M M' x₀ x₁ dx₁
  · intro h
    have hslope : spectralGaugeColumns q (spectralGaugeRobinSlope q M' x₀)=
        M' (spectralGaugeColumns q x₀) := spectralGaugeColumns_inverse q hq _
    have hh : spectralGaugeColumns q (dx₁-spectralGaugeRobinSlope q M' x₀)+
        spectralGaugeColumns dq x₁=M (spectralGaugeColumns q x₁) := by
      calc
        _ = (spectralGaugeColumns q dx₁+spectralGaugeColumns dq x₁)-
            M' (spectralGaugeColumns q x₀) := by rw [map_sub,hslope]; abel
        _ = _ := by rw [h]; abel
    exact sub_eq_iff_eq_add.mp ((spectralGaugeRobin_condition q dq hq M x₁ _).mp hh)

theorem spectralPhysicalGaugeSourceBoundary (R μ A : ℝ) (hR : R ≠ 0) (hμ : μ ≠ 0)
    (Q f g F G f₀ g₀ : ℝ → ℂ) (hQ : DifferentiableAt ℝ Q R)
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) (hQn : Q R ≠ 0)
    (hp : ∀ r, (Q r*(f r+Complex.I*g r),star (Q r)*(f r-Complex.I*g r))=(F r,G r))
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hM : (deriv F R,deriv G R)=M (F R,G R)+M' (Q R*(f₀ R+Complex.I*g₀ R),star (Q R)*(f₀ R-Complex.I*g₀ R))) :
    ((R : ℂ)^11*((μ : ℂ)*deriv f R-(A : ℂ)*g R),
     (R : ℂ)^11*((μ : ℂ)*deriv g R+(A : ℂ)*f R))=
      spectralFluxBoundary R μ A (spectralGaugeRobin (Q R) (deriv Q R) M) (f R,g R)+
      spectralFluxBoundarySlope R μ (spectralGaugeRobinSlope (Q R) M') (f₀ R,g₀ R) := by
  have hF : (fun r => Q r*(f r+Complex.I*g r))=F :=
    funext (fun r => congrArg Prod.fst (hp r))
  have hG : (fun r => star (Q r)*(f r-Complex.I*g r))=G :=
    funext (fun r => congrArg Prod.snd (hp r))
  have hdF := (hQ.hasDerivAt.mul (hf.hasDerivAt.add (hg.hasDerivAt.const_mul Complex.I))).deriv
  have hdG := (hQ.hasDerivAt.star.mul
    (hf.hasDerivAt.sub (hg.hasDerivAt.const_mul Complex.I))).deriv
  change deriv (fun r => Q r*(f r+Complex.I*g r)) R=
    deriv Q R*(f R+Complex.I*g R)+Q R*(deriv f R+Complex.I*deriv g R) at hdF
  change deriv (fun r => star (Q r)*(f r-Complex.I*g r)) R=
    star (deriv Q R)*(f R-Complex.I*g R)+star (Q R)*(deriv f R-Complex.I*deriv g R) at hdG
  rw [hF] at hdF
  rw [hG] at hdG
  apply (spectralFluxBoundary_chain_condition R μ A hR hμ
    (spectralGaugeRobin (Q R) (deriv Q R) M) (spectralGaugeRobinSlope (Q R) M')
      (f₀ R,g₀ R) (f R,g R) (deriv f R,deriv g R)).mpr
  apply (spectralGaugeRobin_chain_iff (Q R) (deriv Q R) hQn M M'
    (f₀ R,g₀ R) (f R,g R) (deriv f R,deriv g R)).mpr
  have hv : spectralGaugeColumns (Q R) (f R,g R)=(F R,G R) := by
    rw [← spectralPhysicalGaugePair_value Q f g R]
    exact hp R
  have hv₀ : spectralGaugeColumns (Q R) (f₀ R,g₀ R)=
      (Q R*(f₀ R+Complex.I*g₀ R),star (Q R)*(f₀ R-Complex.I*g₀ R)) := by
    change (f₀ R*Q R+g₀ R*(Complex.I*Q R),f₀ R*star (Q R)+g₀ R*(-Complex.I*star (Q R)))=_
    apply Prod.ext <;> dsimp only <;> ring
  rw [hv,hv₀,← hM]
  rw [← spectralPhysicalGaugePair_slope]
  exact Prod.ext hdF.symm hdG.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPhysicalSourceBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The differentiated physical Robin condition gives the actual matched flux condition. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedPhysical_source_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R)
    (F G f g F₀ G₀ f₀ g₀ : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hpair : ∀ r, (radialMatchedEvenProfile n z r*(f r+Complex.I*g r),
      star (radialMatchedEvenProfile n z r)*(f r-Complex.I*g r))=(F r,G r))
    (hpair₀ : ∀ r, (radialMatchedEvenProfile n z r*(f₀ r+Complex.I*g₀ r),
      star (radialMatchedEvenProfile n z r)*(f₀ r-Complex.I*g₀ r))=(F₀ r,G₀ r))
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hM : (deriv F R,deriv G R)=M (F R,G R)+M' (F₀ R,G₀ R)) :
    (spectralGaugeFirstFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g R,
     spectralGaugeSecondFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g R)=
      spectralFluxBoundary R (radialMatchedMassFunction n z R)
        (radialMatchedTransportFunction n z R)
        (spectralGaugeRobin (radialMatchedProfile n z R) (deriv (radialMatchedProfile n z) R) M)
        (f R,g R)+
      spectralFluxBoundarySlope R (radialMatchedMassFunction n z R)
        (spectralGaugeRobinSlope (radialMatchedProfile n z R) M') (f₀ R,g₀ R) := by
  have hQ := (radialMatchedEvenProfile_contDiff n z hX hz).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) R
  have hμn : radialMatchedMassFunction n z R ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX R hR.le))
  have hb := spectralPhysicalGaugeSourceBoundary R (radialMatchedMassFunction n z R)
    (radialMatchedTransportFunction n z R) hR.ne' hμn
    (radialMatchedEvenProfile n z) f g F G f₀ g₀ hQ
    (hf.differentiable (by norm_num) R) (hg.differentiable (by norm_num) R)
    (radialMatchedEvenProfile_ne_zero n z hX R) hpair M M' (by
      rw [hpair₀ R]
      exact hM)
  rw [radialMatchedEvenProfile_nonneg n z R hR.le,
    (radialMatchedEvenProfile_eventuallyEq n z R hR).deriv_eq] at hb
  exact hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPhysicalSourcePencil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An actual physical Jordan pair with the differentiated outgoing condition
produces a nonzero first analytic chain of the finite-power compact pencil. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

noncomputable local instance physicalSourcePencilNormed_rb55732_1 (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup
theorem radialMatchedPhysical_source_pencil_oai (n ell i : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R l : ℝ) (hR : 0 < R)
    (s : SpectralPenaltyFamily R l)
    (hw : (s.weight i).density=radialMatchedMassFunction n z)
    (hp : s.pressure i=fun r => ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)))
    (ha : s.scale i=radialShootingA n) (lam : ℂ) (F G F₀ G₀ : ℝ → ℂ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hF₀ : ContDiff ℝ 2 F₀) (hG₀ : ContDiff ℝ 2 G₀)
    (he₀ : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam F₀ G₀)
    (he : IsHarmonicRadialSourcePair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam F G F₀ G₀)
    (hne : ∃ r ∈ Ioc 0 R, F₀ r ≠ 0 ∨ G₀ r ≠ 0)
    (M : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hM : HasDerivAt M M' lam)
    (hb₀ : (deriv F₀ R,deriv G₀ R)=M lam (F₀ R,G₀ R))
    (hb : (deriv F R,deriv G R)=M lam (F R,G R)+M' (F₀ R,G₀ R)) :
    let B := fun t => spectralFluxBoundary R (radialMatchedMassFunction n z R)
      (radialMatchedTransportFunction n z R)
      (spectralGaugeRobin (radialMatchedProfile n z R) (deriv (radialMatchedProfile n z) R) (M t))
    let P := fun t => s.compactPencil ell hR i (radialMatchedWeakOperator n ell z hX hz R hR t (B t))
    ∃ v₀ v₁ : SpectralRadialObservationSpace R, v₀ ≠ 0 ∧ P lam v₀=v₀ ∧
      v₁-P lam v₁=deriv P lam v₀ := by
  intro B P
  obtain ⟨f,g,hf,hg,u,huf,hug,hudf,hudg,hpair,_⟩ :=
    radialMatchedGaugeJet 2 (by norm_num) n ell z hX hz R hR F G hF hG
  obtain ⟨f₀,g₀,hf₀,hg₀,u₀,huf₀,hug₀,hudf₀,hudg₀,hpair₀,_⟩ :=
    radialMatchedGaugeJet 2 (by norm_num) n ell z hX hz R hR F₀ G₀ hF₀ hG₀
  let B' := spectralFluxBoundarySlope R (radialMatchedMassFunction n z R)
    (spectralGaugeRobinSlope (radialMatchedProfile n z R) M')
  have hB : HasDerivAt B B' lam :=
    spectralFluxBoundary_hasDerivAt R (radialMatchedMassFunction n z R)
      (radialMatchedTransportFunction n z R) _ _ lam
      (spectralGaugeRobin_hasDerivAt _ _ M M' lam hM)
  have heq := radialMatchedGauge_source_equation n z hX hz _ lam F G f g F₀ G₀ f₀ g₀
    hf hg hpair hpair₀ he
  have hboundary := radialMatchedPhysical_source_boundary n z hX hz R hR
    F G f g F₀ G₀ f₀ g₀ hf hg hpair hpair₀ (M lam) M' hb
  have hchain := radialMatchedClassical_source_pencil n ell i z hX hz R l hR s hw hp ha lam
    f g f₀ g₀ hf₀.continuous hg₀.continuous hf hg heq u huf hug hudf hudg
    u₀ huf₀ hug₀ B B' hB hboundary
  have heq₀ := radialMatchedGauge_equation n z hX hz _ lam F₀ G₀ f₀ g₀ hf₀ hg₀ hpair₀ he₀
  have hQ := (radialMatchedEvenProfile_contDiff n z hX hz).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) R
  have hμn : radialMatchedMassFunction n z R ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX R hR.le))
  have hboundary₀ := spectralPhysicalGaugeBoundary R (radialMatchedMassFunction n z R)
    (radialMatchedTransportFunction n z R) hR.ne' hμn
    (radialMatchedEvenProfile n z) f₀ g₀ F₀ G₀ hQ
    (hf₀.differentiable (by norm_num) R) (hg₀.differentiable (by norm_num) R)
    (radialMatchedEvenProfile_ne_zero n z hX R) hpair₀ (M lam) hb₀
  rw [radialMatchedEvenProfile_nonneg n z R hR.le,
    (radialMatchedEvenProfile_eventuallyEq n z R hR).deriv_eq] at hboundary₀
  have hkernel := radialMatchedClassical_pencil n ell i z hX hz R l hR s hw hp ha lam
    f₀ g₀ hf₀ hg₀ heq₀ u₀ huf₀ hug₀ hudf₀ hudg₀ (B lam) hboundary₀
  refine ⟨spectralHarmonicObservation ell R hR u₀,spectralHarmonicObservation ell R hR u,?_,hkernel,hchain⟩
  apply spectralObservation_ne_zero_of_classical ell R hR u₀ f₀ g₀
    hf₀.continuous.continuousOn hg₀.continuous.continuousOn huf₀ hug₀
  obtain ⟨r,hr,hne⟩ := hne
  refine ⟨r,⟨hr.1.le,hr.2⟩,?_⟩
  by_contra hzero
  push Not at hzero
  have hzfg : (F₀ r,G₀ r)=(0,0) := by
    rw [← hpair₀ r,hzero.1,hzero.2]
    simp
  rcases hne with hne | hne
  · exact hne (congrArg Prod.fst hzfg)
  · exact hne (congrArg Prod.snd hzfg)

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedPhysical_source_pencil_oai := @OAI.DefocusingNLS.radialMatchedPhysical_source_pencil_oai
