-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedPhysical_pencil
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:34.543831+00:00
-- url     : https://prove2.me/submissions/bf90ef11-ddbc-42bd-a660-1920ebaf131c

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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_ec.hex_df.Thm_OAI_DefocusingNLS_radialMatchedClassical_pencil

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPhysicalPencil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonzero physical eigenmodes yield nonzero actual compact-pencil kernels;
energy membership and the boundary gauge are constructed here. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedPhysical_pencil_oai (n ell i : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R l : ℝ) (hR : 0 < R)
    (s : SpectralPenaltyFamily R l)
    (hw : (s.weight i).density=radialMatchedMassFunction n z)
    (hp : s.pressure i=fun r => ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)))
    (ha : s.scale i=radialShootingA n) (lam : ℂ) (F G : ℝ → ℂ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (he : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam F G)
    (hne : ∃ r ∈ Ioc 0 R, F r ≠ 0 ∨ G r ≠ 0)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) (hM : (deriv F R,deriv G R)=M (F R,G R)) :
    ∃ v : SpectralRadialObservationSpace R, v ≠ 0 ∧
      s.compactPencil ell hR i
        (radialMatchedWeakOperator n ell z hX hz R hR lam
          (spectralFluxBoundary R (radialMatchedMassFunction n z R)
            (radialMatchedTransportFunction n z R)
            (spectralGaugeRobin (radialMatchedProfile n z R)
              (deriv (radialMatchedProfile n z) R) M))) v=v := by
  obtain ⟨f,g,hf,hg,u,huf,hug,hudf,hudg,hpair,_⟩ :=
    radialMatchedGaugeJet 2 (by norm_num) n ell z hX hz R hR F G hF hG
  have hEq := radialMatchedGauge_equation n z hX hz _ lam F G f g hf hg hpair he
  have hQ := (radialMatchedEvenProfile_contDiff n z hX hz).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) R
  have hμn : radialMatchedMassFunction n z R ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX R hR.le))
  have hb := spectralPhysicalGaugeBoundary R (radialMatchedMassFunction n z R)
    (radialMatchedTransportFunction n z R) hR.ne' hμn
    (radialMatchedEvenProfile n z) f g F G hQ
    (hf.differentiable (by norm_num) R) (hg.differentiable (by norm_num) R)
    (radialMatchedEvenProfile_ne_zero n z hX R) hpair M hM
  rw [radialMatchedEvenProfile_nonneg n z R hR.le,
    (radialMatchedEvenProfile_eventuallyEq n z R hR).deriv_eq] at hb
  change (spectralGaugeFirstFlux (radialMatchedMassFunction n z)
    (radialMatchedTransportFunction n z) f g R,
    spectralGaugeSecondFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g R)=_ at hb
  refine ⟨spectralHarmonicObservation ell R hR u,?_,?_⟩
  · apply spectralObservation_ne_zero_of_classical ell R hR u f g
      hf.continuous.continuousOn hg.continuous.continuousOn huf hug
    obtain ⟨r,hr,hne⟩ := hne
    refine ⟨r,⟨hr.1.le,hr.2⟩,?_⟩
    by_contra hzero
    push Not at hzero
    have hzfg : (F r,G r)=(0,0) := by
      rw [← hpair r,hzero.1,hzero.2]
      simp
    rcases hne with hne | hne
    · exact hne (congrArg Prod.fst hzfg)
    · exact hne (congrArg Prod.snd hzfg)
  · exact radialMatchedClassical_pencil n ell i z hX hz R l hR s hw hp ha lam
      f g hf hg hEq u huf hug hudf hudg _ hb

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedPhysical_pencil_oai := @OAI.DefocusingNLS.radialMatchedPhysical_pencil_oai
