-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedCanonical_exclusion_with_det
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:43:19.819141+00:00
-- url     : https://prove2.me/submissions/05e8bb1b-984e-4f1b-b43a-b36b44b890ba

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
import Mathlib.Analysis.Calculus.BumpFunction.Basic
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
import Mathlib.Analysis.Normed.Group.Bounded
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
import Theorems.hex_36.hex_df.Thm_OAI_DefocusingNLS_radialMatchedCanonicalBoundary_with_det
import Theorems.hex_6a.hex_c8.Thm_OAI_DefocusingNLS_radialMatchedLimit_kernel_slowDeterminant_of_boundary
import Theorems.hex_85.hex_8c.Thm_OAI_DefocusingNLS_radialMatchedPhysical_pencil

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPlateauPotential
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact plateau potential and derivative identities, including both endpoints. -/

open Set
namespace DefocusingNLS

theorem radial_potential_on_plateau (l b : ℝ) (A : ℝ → ℝ)
    (hA : EqOn A (fun _ => 1) (Icc 0 l)) :
    EqOn (radialAmplitudePotential 6 b A) (fun _ => b) (Icc 0 l) := by
  intro r hr
  have hAr : A r=1 := hA hr
  have hav : radialAverage (fun t => (A t)^2) r=1/12 := by
    rw [radialAverage_congr _ (fun _ => (1 : ℝ)) r hr.1 (by
      intro t ht
      change (A t)^2=1
      rw [show A t=1 from hA ⟨ht.1,ht.2.trans hr.2⟩]
      norm_num),radialAverage_const]
  dsimp [radialAmplitudePotential,radialVelocityRatio]
  rw [hAr,hav]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the exact dimension-twelve weighted primitives. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_weighted_integral_uniform (R : ℝ) (hR : 0 ≤ R)
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (hT : TendstoUniformlyOn f g atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n r => ∫ t in (0 : ℝ)..r, f n t*t^11)
      (fun r => ∫ t in (0 : ℝ)..r, g t*t^11) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(R^12+1)
  have hC : 0 < R^12+1 := by positivity
  have hδ : 0 < δ := div_pos hε hC
  have hδC : δ*(R^12+1)=ε := div_mul_cancel₀ _ hC.ne'
  have hevent := (Metric.tendstoUniformlyOn_iff.mp hT) δ hδ
  filter_upwards [hevent] with n hn r hr
  have hnf : IntervalIntegrable (fun t => f n t*t^11) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      (((hf n).mul (continuous_id.pow 11).continuousOn).mono
        (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  have hgf : IntervalIntegrable (fun t => g t*t^11) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      ((hg.mul (continuous_id.pow 11).continuousOn).mono
        (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  have heq : (∫ t in (0 : ℝ)..r, f n t*t^11)-(∫ t in (0 : ℝ)..r, g t*t^11)=
      ∫ t in (0 : ℝ)..r, (f n t-g t)*t^11 := by
    rw [← intervalIntegral.integral_sub hnf hgf]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hb : ‖∫ t in (0 : ℝ)..r, (f n t-g t)*t^11‖ ≤ δ*R^11*r := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
      (C := δ*R^11) (f := fun t => (f n t-g t)*t^11) (fun t ht => by
      have htI : t ∈ Icc 0 r := ⟨(uIoc_of_le hr.1 ▸ ht).1.le,(uIoc_of_le hr.1 ▸ ht).2⟩
      have htR : t ∈ Icc 0 R := ⟨htI.1,htI.2.trans hr.2⟩
      have hdiff : ‖f n t-g t‖ ≤ δ := by
        have hh := (hn t htR).le
        rwa [dist_comm,dist_eq_norm] at hh
      rw [norm_mul,Real.norm_eq_abs (t^11),abs_of_nonneg (pow_nonneg htI.1 _)]
      exact mul_le_mul hdiff (pow_le_pow_left₀ htI.1 htR.2 11) (pow_nonneg htI.1 _) hδ.le)
    simpa only [sub_zero,abs_of_nonneg hr.1] using hh
  rw [dist_comm,dist_eq_norm,heq]
  have hprod := mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ δ*R^11 by positivity)
  have hpower : δ*R^11*R=δ*R^12 := by ring
  rw [hpower] at hprod
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressurePrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual pressure has an exact radial primitive, whose limit follows from C1 convergence. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_pressure_primitive_identity (P : RadialInnerData) (H : ℝ → ℝ)
    (hH : RadialInnerOutputSpec P.p P.R P.lo P.c P.b H H) (r : ℝ) (hr : r ∈ Icc 0 P.R) :
    (∫ t in (0 : ℝ)..r, (H t)^P.p*t^11)=r^11*deriv H r+
      ∫ t in (0 : ℝ)..r, radialAmplitudePotential P.c P.b H t*H t*t^11 := by
  let V := radialAmplitudePotential P.c P.b H
  have hV : ContinuousOn V (Icc 0 P.R) := continuousOn_radialAmplitudePotential P.c P.b P.R H hH.1.continuous
    (fun t ht => by
      have hb := ((hH.2.2.2.2.1 t ht).1).1
      have hlo := P.lo_lower
      linarith)
  have hi₁ : IntervalIntegrable (fun t => (H t)^P.p*t^11) volume 0 r :=
    ((hH.1.continuous.pow P.p).mul (continuous_id.pow 11)).intervalIntegrable 0 r
  have hi₂ : IntervalIntegrable (fun t => V t*H t*t^11) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      ((hV.mul hH.1.continuous.continuousOn |>.mul (continuous_id.pow 11).continuousOn).mono
        (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  have hsplit : (∫ t in (0 : ℝ)..r, ((H t)^P.p-V t*H t)*t^11)=
      (∫ t in (0 : ℝ)..r, (H t)^P.p*t^11)-(∫ t in (0 : ℝ)..r, V t*H t*t^11) := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub hi₁ hi₂
  have hscale := radialAverage_scaling (fun t => (H t)^P.p-V t*H t) r
  have hd := radial_inner_integral_formula P H hH r hr
  change deriv H r=r*radialAverage (fun t => (H t)^P.p-V t*H t) r at hd
  change _=r^11*deriv H r+∫ t in (0 : ℝ)..r, V t*H t*t^11
  rw [hd]
  linear_combination -hsplit-hscale

theorem radial_pressure_primitive_convergence (R : ℝ) (P : ℕ → RadialInnerData)
    (hR : ∀ n, (P n).R=R) (H : ℕ → ℝ → ℝ)
    (hH : ∀ n, RadialInnerOutputSpec (P n).p R (P n).lo (P n).c (P n).b (H n) (H n))
    (c b : ℝ) (hc : c ∈ Icc (599/100 : ℝ) 6)
    (hcT : Tendsto (fun n => (P n).c) atTop (𝓝 c))
    (hbT : Tendsto (fun n => (P n).b) atTop (𝓝 b))
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (hTA : TendstoUniformlyOn H A atTop (Icc 0 R))
    (hTD : TendstoUniformlyOn (fun n => deriv (H n)) D atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n r => ∫ t in (0 : ℝ)..r, (H n t)^(P n).p*t^11)
      (fun r => r^11*D r+∫ t in (0 : ℝ)..r, radialAmplitudePotential c b A t*A t*t^11)
      atTop (Icc 0 R) := by
  have hR0 : 0 ≤ R := by have hh := (P 0).hR; rw [hR 0] at hh; linarith
  have hHI : ∀ n r, r ∈ Icc 0 R → H n r ∈ Icc (999/1000 : ℝ) 1 := by
    intro n r hr
    exact ⟨(P n).lo_lower.trans ((hH n).2.2.2.2.1 r hr).1.1,((hH n).2.2.2.2.1 r hr).1.2⟩
  have hV := radialAmplitudePotential_uniform_convergence R (by simpa only [hR 0] using (P 0).hR2)
    (fun n => (P n).c) (fun n => (P n).b) c b (fun n => (P n).hc) hc hcT hbT
    H A (fun n => (hH n).1.continuous) hA hHI hAI hTA
  have hVC : ContinuousOn (radialAmplitudePotential c b A) (Icc 0 R) :=
    continuousOn_radialAmplitudePotential c b R A hA
      (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI r hr).1))
  have hVnC (n : ℕ) : ContinuousOn (radialAmplitudePotential (P n).c (P n).b (H n)) (Icc 0 R) :=
    continuousOn_radialAmplitudePotential (P n).c (P n).b R (H n) (hH n).1.continuous
      (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hHI n r hr).1))
  have hprod := radial_uniform_product R _ H _ A hV hTA hVC hA.continuousOn
  have hprim := radial_weighted_integral_uniform R hR0 _ _
    (fun n => (hVnC n).mul (hH n).1.continuous.continuousOn)
    (hVC.mul hA.continuousOn) hprod
  have hpow : TendstoUniformlyOn (fun _ : ℕ => fun r : ℝ => r^11)
      (fun r : ℝ => r^11) atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
  have hdprod := radial_uniform_product R _ _ _ D hpow hTD
    (continuous_id.pow 11).continuousOn hD.continuousOn
  have ht := hdprod.add hprim
  apply ht.congr
  filter_upwards [] with n r hr
  have hspec : RadialInnerOutputSpec (P n).p (P n).R (P n).lo (P n).c (P n).b (H n) (H n) := by
    simpa only [hR n] using hH n
  exact (radial_pressure_primitive_identity (P n) (H n) hspec r (by simpa only [hR n] using hr)).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureStepPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting weighted pressure primitive is exactly that of the radial step b·1_[0,l]. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_step_primitive (R l b : ℝ) (hl : 0 < l) (hlR : l ≤ R)
    (A D V : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hV : ContinuousOn V (Icc 0 R))
    (hD0 : EqOn D (fun _ => 0) (Icc 0 l))
    (hVA : ∀ r ∈ Icc 0 l, V r*A r=b)
    (hDE : ∀ r ∈ Ioo l R, HasDerivAt D (-11/r*D r-V r*A r) r) :
    ∀ r ∈ Icc 0 R, r^11*D r+(∫ t in (0 : ℝ)..r, V t*A t*t^11)=
      b/12*(min r l)^12 := by
  have hint (a c : ℝ) (ha : a ∈ Icc 0 R) (hc : c ∈ Icc 0 R) (hac : a ≤ c) :
      IntervalIntegrable (fun t => V t*A t*t^11) volume a c :=
    ContinuousOn.intervalIntegrable_of_Icc hac
      (((hV.mul hA.continuousOn).mul (continuous_id.pow 11).continuousOn).mono
        (fun t ht => ⟨ha.1.trans ht.1,ht.2.trans hc.2⟩))
  have hcore (r : ℝ) (hr : r ∈ Icc 0 l) :
      (∫ t in (0 : ℝ)..r, V t*A t*t^11)=b/12*r^12 := by
    have heq : (∫ t in (0 : ℝ)..r, V t*A t*t^11)=∫ t in (0 : ℝ)..r, b*t^11 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htI : t ∈ Icc 0 l := ⟨(uIcc_of_le hr.1 ▸ ht).1,(uIcc_of_le hr.1 ▸ ht).2.trans hr.2⟩
      change V t*A t*t^11=b*t^11
      rw [hVA t htI]
    rw [heq,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  intro r hr
  by_cases hrl : r ≤ l
  · rw [hD0 ⟨hr.1,hrl⟩,hcore r ⟨hr.1,hrl⟩,min_eq_left hrl]
    ring
  · have hlr : l ≤ r := (not_le.mp hrl).le
    have hder : ∀ t ∈ Ioo l r, HasDerivAt (fun s : ℝ => s^11*D s) (-V t*A t*t^11) t := by
      intro t ht
      have htne : t ≠ 0 := ne_of_gt (hl.trans ht.1)
      have h := ((hasDerivAt_id t).pow 11).mul (hDE t ⟨ht.1,ht.2.trans_le hr.2⟩)
      refine h.congr_deriv (Eq.symm ?_)
      · simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
        field_simp [htne]
        ring
    have hi := hint l r ⟨hl.le,hlR⟩ hr hlr
    have hin : IntervalIntegrable (fun t => -V t*A t*t^11) volume l r := by
      have heq : (fun t => -V t*A t*t^11)=-(fun t => V t*A t*t^11) := by
        funext t
        simp only [Pi.neg_apply,neg_mul]
      rw [heq]
      exact hi.neg
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s : ℝ => s^11*D s) hlr
      ((continuous_id.pow 11).mul hD).continuousOn hder hin
    have hIeq : (∫ t in l..r, -V t*A t*t^11)=-(∫ t in l..r, V t*A t*t^11) := by
      simp only [neg_mul,intervalIntegral.integral_neg]
    rw [hIeq,hD0 ⟨hl.le,le_rfl⟩,mul_zero,sub_zero] at hI
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 l ⟨le_rfl,hl.le.trans hlR⟩ ⟨hl.le,hlR⟩ hl.le) hi
    rw [hcore l ⟨hl.le,le_rfl⟩] at hsplit
    rw [min_eq_right hlr]
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureStepConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual large-power inner profiles have the expected radial step-pressure primitive. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_coupled_pressure_step_primitive (R l b : ℝ)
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
    TendstoUniformlyOn (fun n r => ∫ t in (0 : ℝ)..r, (H n t)^(P n).p*t^11)
      (fun r => b/12*(min r l)^12) atTop (Icc 0 R) := by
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
  have hDzero := radial_plateau_derivative_zero l (by linarith) A D hD hcore
    (fun r hr => hAD r ⟨hr.1,hr.2.trans hlR⟩)
  have hfree := radial_inner_limit_free_equation R P hR H hH hp 6 b (by norm_num) hcT hbT
    A D hA hD hAI hTA hTD
  have hDE : ∀ r ∈ Ioo l R, HasDerivAt D (-11/r*D r-radialAmplitudePotential 6 b A r*A r) r := by
    intro r hr
    apply (hfree r ⟨by linarith [hr.1],hr.2⟩ _).2
    rw [htail ⟨hr.1.le,hr.2.le⟩]
    exact hsub r ⟨hr.1,hr.2.le⟩
  have hV : ContinuousOn (radialAmplitudePotential 6 b A) (Icc 0 R) :=
    continuousOn_radialAmplitudePotential 6 b R A hA
      (fun r hr => ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI r hr).1))
  have hstep := radial_step_primitive R l b (by linarith) hlR.le A D _ hA hD hV hDzero
    (fun r hr => by rw [radial_potential_on_plateau l b A hcore hr,hcore hr,mul_one]) hDE
  exact (radial_pressure_primitive_convergence R P hR H hH 6 b (by norm_num) hcT hbT
    A D hA hD hAI hTA hTD).congr_right hstep

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialIntegralConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed radial integral is continuous for uniform convergence on its interval. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_integral_tendsto (R : ℝ) (hR : 0 ≤ R) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (hT : TendstoUniformlyOn f g atTop (Icc 0 R)) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..R, f n t) atTop (𝓝 (∫ t in (0 : ℝ)..R, g t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(R+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδC : δ*(R+1)=ε := div_mul_cancel₀ _ (by linarith)
  have hevent := (Metric.tendstoUniformlyOn_iff.mp hT) δ hδ
  filter_upwards [hevent] with n hn
  have hfn := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hR (hf n)
  have hgn := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hR hg
  have hi : ‖∫ t in (0 : ℝ)..R, f n t-g t‖ ≤ δ*R := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := R) (C := δ) (f := fun t => f n t-g t) (fun t ht => by
        have htI : t ∈ Icc 0 R := ⟨(uIoc_of_le hR ▸ ht).1.le,(uIoc_of_le hR ▸ ht).2⟩
        have he := (hn t htI).le
        rwa [dist_comm,dist_eq_norm] at he)
    simpa only [sub_zero,abs_of_nonneg hR] using hh
  rw [dist_eq_norm,← intervalIntegral.integral_sub hfn hgn]
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPrimitiveTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of radial primitives implies convergence against C1 test functions. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_primitive_test_convergence (R : ℝ) (hR : 0 ≤ R)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (F : ℝ → ℝ)
    (hF : ContinuousOn F (Icc 0 R))
    (hT : TendstoUniformlyOn (fun n r => ∫ t in (0 : ℝ)..r, f n t) F atTop (Icc 0 R))
    (φ ψ : ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφD : ∀ r ∈ Ioo 0 R, HasDerivAt φ (ψ r) r) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..R, φ t*f n t) atTop
      (𝓝 (φ R*F R-φ 0*F 0-∫ t in (0 : ℝ)..R, ψ t*F t)) := by
  let Fn := fun n r => ∫ t in (0 : ℝ)..r, f n t
  have hFnD (n : ℕ) (r : ℝ) : HasDerivAt (Fn n) (f n r) r :=
    ((hf n).integral_hasStrictDerivAt 0 r).hasDerivAt
  have hFnC (n : ℕ) : Continuous (Fn n) :=
    (show Differentiable ℝ (Fn n) from fun r => (hFnD n r).differentiableAt).continuous
  have hψT : TendstoUniformlyOn (fun _ : ℕ => ψ) ψ atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
  have hprod := radial_uniform_product R (fun _ => ψ) Fn ψ F hψT hT hψ.continuousOn hF
  have hI := radial_integral_tendsto R hR (fun n r => ψ r*Fn n r) (fun r => ψ r*F r)
    (fun n => (hψ.mul (hFnC n)).continuousOn) (hψ.continuousOn.mul hF) hprod
  have h0 := hT.tendsto_at (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl,hR⟩)
  have hR' := hT.tendsto_at (show R ∈ Icc 0 R from ⟨hR,le_rfl⟩)
  have hout := ((hR'.const_mul (φ R)).sub (h0.const_mul (φ 0))).sub hI
  have he (n : ℕ) : (∫ t in (0 : ℝ)..R, φ t*f n t)=
      φ R*Fn n R-φ 0*Fn n 0-∫ t in (0 : ℝ)..R, ψ t*Fn n t := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa only [uIcc_of_le hR] using hφ.continuousOn (s := Icc 0 R)
    · simpa only [uIcc_of_le hR] using (hFnC n).continuousOn (s := Icc 0 R)
    · intro r hr
      exact hφD r (by simpa only [min_eq_left hR,max_eq_right hR] using hr)
    · intro r _
      exact hFnD n r
    · exact hψ.intervalIntegrable 0 R
    · exact (hf n).intervalIntegrable 0 R
  exact hout.congr' (Eventually.of_forall (fun n => (he n).symm))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialStepTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The test-functional associated with the limiting primitive is the radial step pressure. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_step_test_identity (R l b : ℝ) (hl : 0 ≤ l) (hlR : l ≤ R)
    (φ ψ : ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφD : ∀ r ∈ Ioo 0 R, HasDerivAt φ (ψ r) r) :
    φ R*(b/12*(min R l)^12)-φ 0*(b/12*(min 0 l)^12)-
      (∫ t in (0 : ℝ)..R, ψ t*(b/12*(min t l)^12))=
        ∫ t in (0 : ℝ)..l, φ t*(b*t^11) := by
  have hR : 0 ≤ R := hl.trans hlR
  have hcont : Continuous (fun t : ℝ => ψ t*(b/12*(min t l)^12)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 l) (hcont.intervalIntegrable (μ := volume) l R)
  have hleft : (∫ t in (0 : ℝ)..l, ψ t*(b/12*(min t l)^12))=
      ∫ t in (0 : ℝ)..l, ψ t*(b/12*t^12) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change ψ t*(b/12*(min t l)^12)=ψ t*(b/12*t^12)
    rw [min_eq_left ((uIcc_of_le hl ▸ ht).2)]
  have hψint : (∫ t in l..R, ψ t)=φ R-φ l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlR hφ.continuousOn
      (fun r hr => hφD r ⟨lt_of_le_of_lt hl hr.1,hr.2⟩) (hψ.intervalIntegrable l R)
  have hright : (∫ t in l..R, ψ t*(b/12*(min t l)^12))=
      (φ R-φ l)*(b/12*l^12) := by
    calc
      _ = ∫ t in l..R, ψ t*(b/12*l^12) := by
        apply intervalIntegral.integral_congr
        intro t ht
        change ψ t*(b/12*(min t l)^12)=ψ t*(b/12*l^12)
        rw [min_eq_right ((uIcc_of_le hlR ▸ ht).1)]
      _ = _ := by rw [intervalIntegral.integral_mul_const,hψint]
  have hpow (r : ℝ) : HasDerivAt (fun t : ℝ => b/12*t^12) (b*r^11) r := by
    refine (((hasDerivAt_id r).pow 12).const_mul (b/12)).congr_deriv (Eq.symm ?_)
    · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
      ring
  have hparts : (∫ t in (0 : ℝ)..l, φ t*(b*t^11))=
      φ l*(b/12*l^12)-φ 0*(b/12*(0:ℝ)^12)-∫ t in (0 : ℝ)..l, ψ t*(b/12*t^12) := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa only [uIcc_of_le hl] using hφ.continuousOn (s := Icc 0 l)
    · fun_prop
    · intro r hr
      have hr' : r ∈ Ioo 0 l := by simpa only [min_eq_left hl,max_eq_right hl] using hr
      exact hφD r ⟨hr'.1,hr'.2.trans_le hlR⟩
    · intro r _
      exact hpow r
    · exact hψ.intervalIntegrable 0 l
    · exact (continuous_const.mul (continuous_id.pow 11)).intervalIntegrable 0 l
  rw [← hsplit,hleft,hright,min_eq_right hlR,min_eq_left hl]
  rw [hparts]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The proved pressure-primitive limit yields its expected C1 test integrals. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_pressure_amplitude_test_convergence (R l b : ℝ) (hl : 0 ≤ l) (hlR : l ≤ R)
    (p : ℕ → ℕ) (H : ℕ → ℝ → ℝ) (hH : ∀ n, Continuous (H n))
    (hT : TendstoUniformlyOn (fun n r => ∫ t in (0 : ℝ)..r, (H n t)^(p n)*t^11)
      (fun r => b/12*(min r l)^12) atTop (Icc 0 R))
    (φ ψ : ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφD : ∀ r ∈ Ioo 0 R, HasDerivAt φ (ψ r) r) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..R, (H n t)^(p n)*φ t*t^11) atTop
      (𝓝 (b*∫ t in (0 : ℝ)..l, φ t*t^11)) := by
  have hh := radial_primitive_test_convergence R (hl.trans hlR)
    (fun n t => (H n t)^(p n)*t^11)
    (fun n => ((hH n).pow (p n)).mul (continuous_id.pow 11))
    (fun r => b/12*(min r l)^12) (by fun_prop) hT φ ψ hφ hψ hφD
  rw [radial_step_test_identity R l b hl hlR φ ψ hφ hψ hφD] at hh
  have hlim : (∫ t in (0 : ℝ)..l, φ t*(b*t^11))=b*∫ t in (0 : ℝ)..l, φ t*t^11 := by
    calc
      _ = ∫ t in (0 : ℝ)..l, b*(φ t*t^11) := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [hlim] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun n => by
    apply intervalIntegral.integral_congr
    intro t _
    ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureQuotientTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the limiting amplitude factor gives the pressure's C1 test limit. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_bounded_mul_zero {s : Set ℝ} (B C : ℕ → ℝ → ℝ)
    (hB : ∀ n r, r ∈ s → ‖B n r‖ ≤ 1)
    (hC : TendstoUniformlyOn C (fun _ => 0) atTop s) :
    TendstoUniformlyOn (fun n r => B n r*C n r) (fun _ => 0) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hC ⊢
  intro ε hε
  filter_upwards [hC ε hε] with n hn r hr
  rw [dist_zero_left,norm_mul]
  have hc : ‖C n r‖ < ε := by simpa only [dist_zero_left] using hn r hr
  exact (mul_le_mul_of_nonneg_right (hB n r hr) (norm_nonneg _)).trans_lt
    (by simpa only [one_mul] using hc)

theorem radial_pressure_quotient_test_convergence (R l b : ℝ) (hl : 0 ≤ l) (hlR : l ≤ R)
    (p : ℕ → ℕ) (hp : ∀ n, 1 ≤ p n) (H : ℕ → ℝ → ℝ) (hH : ∀ n, Continuous (H n))
    (hH0 : ∀ n r, r ∈ Icc 0 R → 0 ≤ H n r)
    (hP : ∀ n r, r ∈ Icc 0 R → (H n r)^(p n-1) ≤ 1)
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D) (hAz : ∀ r, A r ≠ 0)
    (hAD : ∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r)
    (hcore : EqOn A (fun _ => 1) (Icc 0 l))
    (hTA : TendstoUniformlyOn H A atTop (Icc 0 R))
    (hT : TendstoUniformlyOn (fun n r => ∫ t in (0 : ℝ)..r, (H n t)^(p n)*t^11)
      (fun r => b/12*(min r l)^12) atTop (Icc 0 R))
    (φ φ₁ : ℝ → ℝ) (hφ : Continuous φ) (hφ₁ : Continuous φ₁)
    (hφD : ∀ r ∈ Ioo 0 R, HasDerivAt φ (φ₁ r) r) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..R, (H n t)^(p n-1)*φ t*t^11) atTop
      (𝓝 (b*∫ t in (0 : ℝ)..l, φ t*t^11)) := by
  let θ := fun r => φ r/A r
  let θ₁ := fun r => (φ₁ r*A r-φ r*D r)/(A r)^2
  have hθ : Continuous θ := hφ.div hA hAz
  have hθ₁ : Continuous θ₁ := ((hφ₁.mul hA).sub (hφ.mul hD)).div (hA.pow 2)
    (fun r => pow_ne_zero 2 (hAz r))
  have hθD : ∀ r ∈ Ioo 0 R, HasDerivAt θ (θ₁ r) r :=
    fun r hr => (hφD r hr).div (hAD r hr) (hAz r)
  have hAmp := radial_pressure_amplitude_test_convergence R l b hl hlR p H hH hT
    θ θ₁ hθ hθ₁ hθD
  have hθcore : (∫ t in (0 : ℝ)..l, θ t*t^11)=∫ t in (0 : ℝ)..l, φ t*t^11 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htI : t ∈ Icc 0 l := uIcc_of_le hl ▸ ht
    change φ t/A t*t^11=φ t*t^11
    rw [hcore htI,div_one]
  rw [hθcore] at hAmp
  have hθT : TendstoUniformlyOn (fun _ : ℕ => θ) θ atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
  have hφT : TendstoUniformlyOn (fun _ : ℕ => φ) φ atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε)
  have hHT := radial_uniform_product R H (fun _ => θ) A θ hTA hθT hA.continuousOn hθ.continuousOn
  have hrem : TendstoUniformlyOn (fun n r => φ r-H n r*θ r) (fun _ => 0) atTop (Icc 0 R) := by
    apply (hφT.sub hHT).congr_right
    intro r _
    dsimp [θ]
    field_simp [hAz r]
    ring
  have hBP : ∀ n r, r ∈ Icc 0 R → ‖(H n r)^(p n-1)‖ ≤ 1 := by
    intro n r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hH0 n r hr) _)]
    exact hP n r hr
  have hremT := radial_bounded_mul_zero (fun n r => (H n r)^(p n-1))
    (fun n r => φ r-H n r*θ r) hBP hrem
  have hI := radial_weighted_integral_uniform R (hl.trans hlR)
    (fun n r => (H n r)^(p n-1)*(φ r-H n r*θ r)) (fun _ => 0)
    (fun n => (((hH n).pow _).mul (hφ.sub ((hH n).mul hθ))).continuousOn)
    continuousOn_const hremT
  have hI0 := hI.tendsto_at (show R ∈ Icc 0 R from ⟨hl.trans hlR,le_rfl⟩)
  simp only [zero_mul,intervalIntegral.integral_zero] at hI0
  have hout := hAmp.add hI0
  simp only [add_zero] at hout
  apply hout.congr'
  apply Eventually.of_forall
  intro n
  change (∫ t in (0 : ℝ)..R, (H n t)^(p n)*θ t*t^11)+
    (∫ t in (0 : ℝ)..R, (H n t)^(p n-1)*(φ t-H n t*θ t)*t^11)=_
  rw [← intervalIntegral.integral_add (μ := volume)
    (f := fun t => (H n t)^(p n)*θ t*t^11)
    (g := fun t => (H n t)^(p n-1)*(φ t-H n t*θ t)*t^11)
    ((((hH n).pow (p n)).mul hθ).mul (continuous_id.pow 11) |>.intervalIntegrable 0 R)
    (((((hH n).pow (p n-1)).mul (hφ.sub ((hH n).mul hθ))).mul
      (continuous_id.pow 11)).intervalIntegrable 0 R)]
  apply intervalIntegral.integral_congr
  intro t _
  change (H n t)^(p n)*θ t*t^11+(H n t)^(p n-1)*(φ t-H n t*θ t)*t^11=
    (H n t)^(p n-1)*φ t*t^11
  have hpow : (H n t)^(p n)=(H n t)^(p n-1)*H n t := by
    rw [← pow_succ]
    congr 1
    have hn := hp n
    omega
  rw [hpow]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureLocalTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Pressure testing needs positivity only on the physical inner ball. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_pressure_local_test_convergence (R l b : ℝ) (hl : 0 ≤ l) (hlR : l ≤ R)
    (p : ℕ → ℕ) (hp : ∀ n, 1 ≤ p n) (H : ℕ → ℝ → ℝ) (hH : ∀ n, Continuous (H n))
    (hH0 : ∀ n r, r ∈ Icc 0 R → 0 ≤ H n r)
    (hP : ∀ n r, r ∈ Icc 0 R → (H n r)^(p n-1) ≤ 1)
    (A D : ℝ → ℝ) (hA : Continuous A) (hD : Continuous D)
    (hAz : ∀ r ∈ Icc 0 R, A r ≠ 0)
    (hAD : ∀ r ∈ Ioo 0 R, HasDerivAt A (D r) r)
    (hcore : EqOn A (fun _ => 1) (Icc 0 l))
    (hTA : TendstoUniformlyOn H A atTop (Icc 0 R))
    (hT : TendstoUniformlyOn (fun n r => ∫ t in (0 : ℝ)..r, (H n t)^(p n)*t^11)
      (fun r => b/12*(min r l)^12) atTop (Icc 0 R))
    (φ φ₁ : ℝ → ℝ) (hφ : Continuous φ) (hφ₁ : Continuous φ₁)
    (hφD : ∀ r ∈ Ioo 0 R, HasDerivAt φ (φ₁ r) r) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..R, (H n t)^(p n-1)*φ t*t^11) atTop
      (𝓝 (b*∫ t in (0 : ℝ)..l, φ t*t^11)) := by
  let B := radialClampedAmplitude R A
  have hB : Continuous B := radialClampedAmplitude_continuous R A hA
  have hBz : ∀ r, B r ≠ 0 := fun r => hAz _ (radialClamp_mem R r (hl.trans hlR))
  have hBA : EqOn A B (Icc 0 R) := fun r hr => (radialClampedAmplitude_eq R A r hr).symm
  have hBD : ∀ r ∈ Ioo 0 R, HasDerivAt B (D r) r := by
    intro r hr
    apply (hAD r hr).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact radialClampedAmplitude_eq R A t ⟨ht.1.le,ht.2.le⟩
  have hBc : EqOn B (fun _ => 1) (Icc 0 l) := fun r hr =>
    (hBA ⟨hr.1,hr.2.trans hlR⟩).symm.trans (hcore hr)
  exact radial_pressure_quotient_test_convergence R l b hl hlR p hp H hH hH0 hP
    B D hB hD hBz hBD hBc (hTA.congr_right hBA) hT φ φ₁ hφ hφ₁ hφD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoupledPressureTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! C1 test convergence of the actual nonlinear inner pressure. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_coupled_pressure_test_convergence (R l b : ℝ)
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
    (hloT : Tendsto (fun n => (P n).lo) atTop (𝓝 ‖F R‖))
    (φ φ₁ : ℝ → ℝ) (hφ : Continuous φ) (hφ₁ : Continuous φ₁)
    (hφD : ∀ r ∈ Ioo 0 R, HasDerivAt φ (φ₁ r) r) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..R, (H n t)^((P n).p-1)*φ t*t^11) atTop
      (𝓝 (b*∫ t in (0 : ℝ)..l, φ t*t^11)) := by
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
  have hT := radial_coupled_pressure_step_primitive R l b hRlow hRu hl hlR hlwidth hb
    F G hFc hGc hFI hGI hB P hR H hH hp hcT hbT hloT
  apply radial_pressure_local_test_convergence R l b (by linarith) hlR.le
    (fun n => (P n).p) (fun n => by have hn := (P n).hp; omega) H
    (fun n => (hH n).1.continuous) _ _ A D hA hD _ hAD hcore hTA hT φ φ₁ hφ hφ₁ hφD
  · intro n r hr
    exact (le_of_lt (show (0 : ℝ) < (999/1000 : ℝ) by norm_num)).trans
      ((P n).lo_lower.trans ((hH n).2.2.2.2.1 r hr).1.1)
  · intro n r hr
    exact ((hH n).2.2.2.2.1 r hr).2.trans (by norm_num)
  · intro r hr
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI r hr).1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeakTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded radial potentials: smooth testing determines every L1 pairing. -/

open scoped ContDiff ENNReal
open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_bounded_testing_L1 (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (q : ℕ → ℝ → ℝ) (q₀ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ n, AEStronglyMeasurable (q n) μ) (hq₀ : AEStronglyMeasurable q₀ μ)
    (hqb : ∀ n, ∀ᵐ r ∂μ, ‖q n r‖ ≤ M) (hq₀b : ∀ᵐ r ∂μ, ‖q₀ r‖ ≤ M)
    (hTest : ∀ g : ℝ → ℝ, HasCompactSupport g → ContDiff ℝ ∞ g →
      Tendsto (fun n => ∫ r, q n r*g r ∂μ) atTop (𝓝 (∫ r, q₀ r*g r ∂μ)))
    (φ : ℝ → ℝ) (hφ : Integrable φ μ) :
    Tendsto (fun n => ∫ r, q n r*φ r ∂μ) atTop (𝓝 (∫ r, q₀ r*φ r ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(4*(M+1))
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  have hδeq : δ*(4*(M+1))=ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨g,hgc,hgs,hgerr⟩ := (memLp_one_iff_integrable.mpr hφ).exist_eLpNorm_sub_le
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) le_rfl hδ
  have hg : Integrable g μ := hgs.continuous.integrable_of_hasCompactSupport hgc
  have herr : (∫ r, ‖φ r-g r‖ ∂μ) ≤ δ := by
    calc
      _ = (eLpNorm (φ-g) 1 μ).toReal := by
        change (∫ r, ‖(φ-g) r‖ ∂μ)=(eLpNorm (φ-g) 1 μ).toReal
        rw [eLpNorm_one_eq_lintegral_enorm,
          integral_norm_eq_lintegral_enorm (hφ.aestronglyMeasurable.sub hg.aestronglyMeasurable)]
      _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono (by simp) hgerr
      _ = δ := ENNReal.toReal_ofReal hδ.le
  have hbound (f : ℝ → ℝ) (hf : AEStronglyMeasurable f μ) (hfb : ∀ᵐ r ∂μ, ‖f r‖ ≤ M) :
      ‖(∫ r, f r*φ r ∂μ)-(∫ r, f r*g r ∂μ)‖ ≤ M*δ := by
    have hiφ := hφ.bdd_mul hf hfb
    have hig := hg.bdd_mul hf hfb
    have hie := (hφ.sub hg).bdd_mul hf hfb
    have he : (∫ r, f r*φ r ∂μ)-(∫ r, f r*g r ∂μ)=∫ r, f r*(φ r-g r) ∂μ := by
      rw [← integral_sub hiφ hig]
      congr 1
      funext r
      ring
    rw [he]
    calc
      _ ≤ ∫ r, ‖f r*(φ r-g r)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ r, M*‖φ r-g r‖ ∂μ := integral_mono_ae hie.norm ((hφ.sub hg).norm.const_mul M)
        (hfb.mono (fun r hr => by
          change ‖f r*(φ r-g r)‖ ≤ M*‖φ r-g r‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
      _ = M*∫ r, ‖φ r-g r‖ ∂μ := integral_const_mul M _
      _ ≤ M*δ := mul_le_mul_of_nonneg_left herr hM
  have ht := (Metric.tendsto_nhds.mp (hTest g hgc hgs)) (ε/2) (by positivity)
  filter_upwards [ht] with n hn
  rw [dist_eq_norm] at hn ⊢
  have htri := @norm_add₃_le ℝ _
    ((∫ r, q n r*φ r ∂μ)-(∫ r, q n r*g r ∂μ))
    ((∫ r, q n r*g r ∂μ)-(∫ r, q₀ r*g r ∂μ))
    ((∫ r, q₀ r*g r ∂μ)-(∫ r, q₀ r*φ r ∂μ))
  have he : ((∫ r, q n r*φ r ∂μ)-(∫ r, q n r*g r ∂μ))+
      ((∫ r, q n r*g r ∂μ)-(∫ r, q₀ r*g r ∂μ))+
      ((∫ r, q₀ r*g r ∂μ)-(∫ r, q₀ r*φ r ∂μ))=
      (∫ r, q n r*φ r ∂μ)-(∫ r, q₀ r*φ r ∂μ) := by ring
  rw [he,norm_sub_rev (∫ r, q₀ r*g r ∂μ)] at htri
  have hbn := hbound (q n) (hq n) (hqb n)
  have hb₀ := hbound q₀ hq₀ hq₀b
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The dimension-twelve radial volume on the fixed inner interval. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radialPressureMeasure_restrict (R l : ℝ) (hlR : l ≤ R) :
    (radialPressureMeasure R).restrict (Iic l)=radialPressureMeasure l := by
  unfold radialPressureMeasure
  rw [restrict_withDensity measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  congr 2
  ext r
  simp only [mem_inter_iff,mem_Iic,mem_Icc]
  constructor
  · rintro ⟨hrl,hr0,hrR⟩
    exact ⟨hr0,hrl⟩
  · rintro ⟨hr0,hrl⟩
    exact ⟨hrl,hr0,hrl.trans hlR⟩

theorem radialPressureMeasure_step_integral (R l b : ℝ) (hl : 0 ≤ l) (hlR : l ≤ R)
    (f : ℝ → ℝ) :
    (∫ r, (Iic l).indicator (fun _ : ℝ => b) r*f r ∂radialPressureMeasure R)=
      b*∫ r in (0 : ℝ)..l, f r*r^11 := by
  have he : (fun r => (Iic l).indicator (fun _ : ℝ => b) r*f r)=
      (Iic l).indicator (fun r => b*f r) := by
    funext r
    by_cases hr : r ∈ Iic l <;> simp [hr]
  rw [he,integral_indicator measurableSet_Iic,radialPressureMeasure_restrict R l hlR,
    radialPressureMeasure_integral l hl]
  calc
    _ = ∫ r in (0 : ℝ)..l, b*(f r*r^11) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = _ := intervalIntegral.integral_const_mul _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureWeakStar
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The bounded inner pressures converge against all integrable radial tests. -/

open scoped ContDiff
open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_pressure_weakstar_of_C1_testing (R l b : ℝ) (hl : 0 ≤ l) (hlR : l ≤ R)
    (hb : |b| ≤ 1) (q : ℕ → ℝ → ℝ) (hq : ∀ n, Continuous (q n))
    (hqb : ∀ n r, r ∈ Icc 0 R → ‖q n r‖ ≤ 1)
    (hTest : ∀ φ φ₁ : ℝ → ℝ, Continuous φ → Continuous φ₁ →
      (∀ r ∈ Ioo 0 R, HasDerivAt φ (φ₁ r) r) →
      Tendsto (fun n => ∫ r in (0 : ℝ)..R, q n r*φ r*r^11) atTop
        (𝓝 (b*∫ r in (0 : ℝ)..l, φ r*r^11)))
    (φ : ℝ → ℝ) (hφ : Integrable φ (radialPressureMeasure R)) :
    Tendsto (fun n => ∫ r, q n r*φ r ∂radialPressureMeasure R) atTop
      (𝓝 (∫ r, (Iic l).indicator (fun _ : ℝ => b) r*φ r ∂radialPressureMeasure R)) := by
  apply radial_bounded_testing_L1 (radialPressureMeasure R) q
    ((Iic l).indicator (fun _ : ℝ => b)) 1 (by norm_num)
    (fun n => (hq n).aestronglyMeasurable)
    (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
    (fun n => radialPressureMeasure_bound R 1 (q n) (hqb n)) _ _ φ hφ
  · apply radialPressureMeasure_bound
    intro r _
    by_cases hr : r ∈ Iic l
    · simpa only [indicator_of_mem hr,Real.norm_eq_abs] using hb
    · simp only [indicator_of_notMem hr,norm_zero,zero_le_one]
  · intro g _ hg
    have ht := hTest g (deriv g) hg.continuous (hg.continuous_deriv (by simp))
      (fun r _ => (hg.differentiable (by simp) r).hasDerivAt)
    rw [radialPressureMeasure_step_integral R l b hl hlR]
    simpa only [radialPressureMeasure_integral R (hl.trans hlR)] using ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoupledPressureWeakStar
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weak-star pressure convergence for the actual coupled inner profiles. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radial_coupled_pressure_weakstar (R l b : ℝ)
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
    (hloT : Tendsto (fun n => (P n).lo) atTop (𝓝 ‖F R‖))
    (φ : ℝ → ℝ) (hφ : Integrable φ (radialPressureMeasure R)) :
    Tendsto (fun n => ∫ r, (H n r)^((P n).p-1)*φ r ∂radialPressureMeasure R) atTop
      (𝓝 (∫ r, (Iic l).indicator (fun _ : ℝ => b) r*φ r ∂radialPressureMeasure R)) := by
  apply radial_pressure_weakstar_of_C1_testing R l b (by linarith) hlR.le
    (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩)
    (fun n r => (H n r)^((P n).p-1)) (fun n => (hH n).1.continuous.pow _) _ _ φ hφ
  · intro n r hr
    have hpos : 0 ≤ H n r := le_trans (by norm_num : (0 : ℝ) ≤ 999/1000)
      ((P n).lo_lower.trans ((hH n).2.2.2.2.1 r hr).1.1)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hpos _)]
    exact ((hH n).2.2.2.2.1 r hr).2.trans (by norm_num)
  · intro g g₁ hg hg₁ hgD
    exact radial_coupled_pressure_test_convergence R l b hRlow hRu hl hlR hlwidth hb
      F G hFc hGc hFI hGI hB P hR H hH hp hcT hbT hloT g g₁ hg hg₁ hgD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact weighted velocity divergence identity for the true stationary profile. -/

namespace DefocusingNLS
open ProfileCertificate
open Set
open scoped ContDiff

theorem radialWeightedFlux_hasDerivAt (m : ℕ) (a b r : ℝ) (hr : r ≠ 0)
    (Q : ℝ → ℂ) (hQ : DifferentiableAt ℝ Q r)
    (hD : DifferentiableAt ℝ (deriv Q) r)
    (hEq : deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
      Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
        oddPowerNonlinearity m (Q r)) :
    HasDerivAt (radialWeightedFlux Q)
      ((6-2*a)*Complex.normSq (Q r)-11/r*radialWeightedFlux Q r) r := by
  have hμ : HasDerivAt (fun t => Complex.normSq (Q t))
      (2*(star (Q r)*deriv Q r).re) r := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      (hQ.hasDerivAt.star.mul hQ.hasDerivAt)
    refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
    · beta_reduce
      simp [Complex.normSq_apply,Complex.mul_re]
    · simp [Complex.mul_re]
      ring
  have hJ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
    (hQ.hasDerivAt.star.mul hD.hasDerivAt)
  have hF := (((hasDerivAt_id r).div_const 2).mul hμ).add (hJ.const_mul 2)
  change HasDerivAt (radialWeightedFlux Q) _ r at hF
  apply hF.congr_deriv
  have hi := congrArg Complex.im (congrArg (fun z : ℂ => star (Q r)*z) hEq)
  rw [oddPowerNonlinearity_eq] at hi
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,add_zero,sub_zero,zero_sub] at hi
  simp only [radialWeightedFlux,Complex.normSq_apply,Complex.imCLM_apply,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,id_eq]
  field_simp [hr] at hi ⊢
  nlinarith [hi]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedFluxIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted radial velocity is the exact positive mass average. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialWeightedFlux_average (m : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : ContinuousOn Q (Icc 0 R))
    (hD : ContinuousOn (deriv Q) (Icc 0 R))
    (hQd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ Q r)
    (hDD : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv Q) r)
    (hEq : ∀ r ∈ Ioo 0 R,
      deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
        Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
          oddPowerNonlinearity m (Q r)) :
    radialWeightedFlux Q R=(6-2*a)*R*radialAverage (fun t => Complex.normSq (Q t)) R := by
  let F := fun r : ℝ => r^11*radialWeightedFlux Q r
  have hμ : ContinuousOn (fun t => Complex.normSq (Q t)) (Icc 0 R) :=
    Complex.continuous_normSq.comp_continuousOn hQ
  have hc : ContinuousOn F (Icc 0 R) := by
    dsimp only [F,radialWeightedFlux]
    fun_prop
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt F ((6-2*a)*(Complex.normSq (Q r)*r^11)) r := by
    have hh := ((hasDerivAt_id r).pow 11).mul
      (radialWeightedFlux_hasDerivAt m a b r hr.1.ne' Q (hQd r hr) (hDD r hr) (hEq r hr))
    apply hh.congr_deriv
    dsimp only [id_eq,Pi.pow_apply]
    field_simp [hr.1.ne']
    ring
  have hsrc : ContinuousOn (fun r : ℝ => (6-2*a)*(Complex.normSq (Q r)*r^11))
      (Icc 0 R) := continuousOn_const.mul (hμ.mul (continuous_id.pow 11).continuousOn)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hc hd
    (hsrc.intervalIntegrable_of_Icc hR.le)
  have he : R^11*radialWeightedFlux Q R=
      (6-2*a)*(R^12*radialAverage (fun t => Complex.normSq (Q t)) R) := by
    rw [radialAverage_scaling,← intervalIntegral.integral_const_mul]
    simpa only [F,zero_pow (by norm_num : 11 ≠ 0),zero_mul,sub_zero] using hi.symm
  apply mul_left_cancel₀ (pow_ne_zero 11 hR.ne')
  rw [he]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedVelocity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The mass-average velocity formula for the actual matched profile. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedProfile_deriv_eq_inner (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : r < innerBoundaryRadius) :
    deriv (radialMatchedProfile n z) r=
      deriv (radialShootingInnerComplex n (profileMatchingParameter z)) r := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Iio_mem_nhds hr] with t ht
  exact ite_eq_left ht.le

theorem radialMatchedProfile_derivative_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (deriv (radialMatchedProfile n z)) (Icc 0 R) := by
  intro r hr
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    have hB : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
    have hI := radialShootingInner_derivative_continuousOn n (profileMatchingParameter z)
      0 (show (0 : ℝ) ∈ Icc 0 innerBoundaryRadius from ⟨le_rfl,hB.le⟩)
    have hN : Icc (0 : ℝ) innerBoundaryRadius ∈ nhdsWithin 0 (Icc 0 R) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB)] with t ht htB
      exact ⟨ht.1,htB.le⟩
    apply (hI.mono_of_mem_nhdsWithin hN).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB)] with t ht
      exact radialMatchedProfile_deriv_eq_inner n z t ht
    · exact radialMatchedProfile_deriv_eq_inner n z 0 hB
  · have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hp).contDiffAt
      (Ioi_mem_nhds hp)
    exact (hs.derivWithin (m := 0) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuousAt.continuousWithinAt

theorem radialMatchedWeightedFlux_average (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R) :
    radialWeightedFlux (radialMatchedProfile n z) R=
      (6-2*radialShootingA n)*R*
        radialAverage (fun t => Complex.normSq (radialMatchedProfile n z t)) R := by
  apply radialWeightedFlux_average (n+radialInnerShootingThreshold)
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) R hR
  · exact (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
  · exact radialMatchedProfile_derivative_continuousOn n z hX hz R
  · intro r hr
    exact radialMatchedProfile_differentiable n z hX hz r
  · intro r hr
    have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hr.1).contDiffAt
      (Ioi_mem_nhds hr.1)
    exact (hs.derivWithin (m := 1) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  · intro r hr
    exact radialMatchedProfile_stationary n z hX hz r hr.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPressureIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact weighted pressure in terms of the outgoing canonical amplitude. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : innerBoundaryRadius < r) :
    let m := n+radialInnerShootingThreshold
    let Z := radialExteriorCanonical (radialShootingNu m z) m (radialShootingM z)
      (Real.log innerBoundaryRadius)
    r^2*(‖radialMatchedProfile n z r‖^(2*m)/radialShootingA n)=
      2*(m : ℝ)*‖(Z (Real.log r)).1‖^(2*m) := by
  intro m Z
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hmp : 0 < m := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hν : radialShootingNu m z=
      -1/(m : ℂ)+2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
    unfold radialShootingNu radialShootingQ
    ring
  have he : ‖radialMatchedProfile n z r‖^(2*m)=
      (1/r^2)*‖(Z (Real.log r)).1‖^(2*m) := by
    simp only [radialMatchedProfile,ite_eq_right hr.not_ge,radialShootingExteriorProfile,
      radialPhysicalExterior,norm_mul,mul_pow]
    rw [hν,radialPhysicalFactor_norm_power m hmp _ r hrp]
    simp only [Z,hν,m]
  rw [he]
  unfold radialShootingA
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmp.ne'
  change r^2*((1/r^2)*‖(Z (Real.log r)).1‖^(2*m)/(1/(2*(m : ℝ))))=_
  field_simp [hrp.ne',hm0]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingInnerAverage
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual inner profile obeys the regular complex derivative integral. -/

open Set
namespace DefocusingNLS

theorem radialShootingInner_derivative_zero (n : ℕ) (w : RadialShootingDisk) :
    deriv (radialShootingInnerComplex n w) 0=0 := by
  have hH := radialShootingInnerAmplitude_spec n w
  have hh := radial_coupled_polar_deriv (radialShootingInnerData n w)
    (radialShootingInnerAmplitude n w) hH 0
    ⟨le_rfl,by rw [radialShootingInnerData_R]; linarith [innerBoundaryRadius_bounds.1]⟩
  rw [radialShootingInnerData_R] at hh
  change deriv (radialShootingInnerComplex n w) 0=_ at hh
  rw [hh]
  simp [radialPolarSlope,hH.2.2.2.1.deriv,radialPhaseSpeed,radialVelocity]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedInnerAmplitude
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Inner pressure bounds and endpoint data for the actual matched amplitude. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedAmplitude_eq_inner (n : ℕ) (z : ProfileMatchingBall) (r : ℝ)
    (hr : r ∈ Icc 0 innerBoundaryRadius) :
    ‖radialMatchedProfile n z r‖=radialShootingInnerAmplitude n (profileMatchingParameter z) r := by
  rw [radialMatchedProfile,ite_eq_left hr.2]
  exact radialShootingInner_norm n (profileMatchingParameter z) r hr

theorem radialMatchedAmplitude_inner_bounds (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    ‖radialMatchedProfile n z r‖ ∈ Icc (999/1000 : ℝ) 1 ∧
      ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) ≤ (1/2 : ℝ) := by
  rw [radialMatchedAmplitude_eq_inner n z r hr]
  have hi := (radialShootingInnerAmplitude_spec n (profileMatchingParameter z)).2.2.2.2.1 r
    (by simpa only [radialShootingInnerData_R] using hr)
  rw [radialShootingInnerData_p] at hi
  simp only [Nat.add_sub_cancel] at hi
  refine ⟨⟨?_,hi.1.2⟩,hi.2⟩
  have hl := (radialShootingInnerData n (profileMatchingParameter z)).lo_lower
  linarith [hi.1.1]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMassConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of a profile gives uniform convergence of its mass weight. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralMass_uniform (R : ℝ) (Q : ℕ → ℝ → ℂ) (Q₀ : ℝ → ℂ)
    (hQ₀ : ContinuousOn Q₀ (Icc 0 R))
    (hQ : TendstoUniformlyOn Q Q₀ atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n r => ‖Q n r‖^2) (fun r => ‖Q₀ r‖^2)
      atTop (Icc 0 R) := by
  have hn := uniformContinuous_norm.comp_tendstoUniformlyOn hQ
  have hc := hQ₀.norm
  have hp := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (hn.tendstoLocallyUniformlyOn.mul₀ hn.tendstoLocallyUniformlyOn hc hc)
  convert hp using 1 <;> first | (with_reducible_and_instances rfl) | (ext <;> simp [pow_two])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedProfileLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched profiles converge on each fixed ball, including their mass weights. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_mass_uniform_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (R : ℝ) :
    TendstoUniformlyOn (fun i r => ‖radialMatchedProfile (s i) (z i) r‖^2)
      (fun r => ‖radialMatchedFreeProfile z₀ r‖^2) atTop (Icc 0 R) :=
  spectralMass_uniform R _ _ (radialMatchedFreeProfile_continuousOn s hs z z₀ hz hX hm R)
    (radialMatchedProfile_uniform_limit s hs z z₀ hz R)

theorem radialMatchedFreeProfile_inner_lower (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    (999/1000 : ℝ) ≤ ‖radialMatchedFreeProfile z₀ r‖ := by
  have h := (radialMatchedProfile_uniform_limit s hs z z₀ hz innerBoundaryRadius).tendsto_at hr
  exact ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp h)
    (Eventually.of_forall (fun i => (radialMatchedAmplitude_inner_bounds (s i) (z i) r hr).1.1))

theorem radialMatchedFreeProfile_ne_zero (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℝ) (hr : 0 ≤ r) :
    radialMatchedFreeProfile z₀ r ≠ 0 := by
  by_cases hi : r ≤ innerBoundaryRadius
  · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (radialMatchedFreeProfile_inner_lower s hs z z₀ hz r ⟨hr,hi⟩))
  · obtain ⟨δ,ρ,hδ,_,_,_,_,hlower⟩ := radialShooting_free_annulus z₀
    rw [radialMatchedFreeProfile,ite_eq_right hi,radialShootingFreeExterior]
    apply mul_ne_zero (Complex.exp_ne_zero _)
    exact norm_pos_iff.mp (hδ.trans (hlower (Real.log r)
      (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) (lt_of_not_ge hi).le)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralContinuousWeight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous positive mass densities yield the coefficients of the harmonic form. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralContinuousWeight_lower (R : ℝ) (q : ℝ → ℝ) (hq : Continuous q)
    (M : ℝ) (hM : ∀ r ∈ Icc 0 R, ‖q r‖ ≤ M)
    (c : ℝ) (hc : ∀ r ∈ Icc 0 R, c ≤ q r) :
    (∀ᵐ r ∂radialPressureMeasure R,
      c ≤ (spectralContinuousWeight R q hq M hM).density r) ∧
    (∀ᵐ r ∂spectralAngularMeasure R,
      c ≤ (spectralContinuousWeight R q hq M hM).density r) := by
  constructor
  · unfold radialPressureMeasure
    apply (ae_withDensity_iff (by fun_prop)).2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr _
    exact hc r hr
  · unfold spectralAngularMeasure
    apply (ae_withDensity_iff (by fun_prop)).2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr _
    exact hc r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralUniformError
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A scalar error sequence for uniformly converging bounded coefficients. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralUniform_error_bound {s : Set ℝ} (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : TendstoUniformlyOn f g atTop s)
    (hb : ∀ n, ∃ B : ℝ, ∀ r ∈ s, ‖f n r-g r‖ ≤ B) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n r, r ∈ s → ‖f n r-g r‖ ≤ δ n := by
  let A := fun n => insert (0 : ℝ) ((fun r => ‖f n r-g r‖) '' s)
  have hne (n : ℕ) : (A n).Nonempty := ⟨0,mem_insert _ _⟩
  have hbd (n : ℕ) : BddAbove (A n) := by
    obtain ⟨B,hB⟩ := hb n
    refine ⟨max 0 B,?_⟩
    rintro y (rfl | ⟨r,hr,rfl⟩)
    · exact le_max_left _ _
    · exact (hB r hr).trans (le_max_right _ _)
  let δ := fun n => sSup (A n)
  have hδ (n : ℕ) : 0 ≤ δ n := le_csSup (hbd n) (mem_insert _ _)
  refine ⟨δ,hδ,?_,fun n r hr => le_csSup (hbd n) (mem_insert_of_mem _ ⟨r,hr,rfl⟩)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hf) (ε/2) (half_pos hε)] with n hn
  have he : δ n ≤ ε/2 := by
    apply csSup_le (hne n)
    rintro y (rfl | ⟨r,hr,rfl⟩)
    · exact (half_pos hε).le
    · have hh : ‖f n r-g r‖ < ε/2 := by
        simpa only [dist_eq_norm,norm_sub_rev] using hn r hr
      exact hh.le
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (hδ n)] using
    he.trans_lt (half_lt_self hε)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralUniformWeightBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A positive limiting density supplies uniform coercivity of its nearby weights. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralUniform_positive_bounds (R : ℝ) (q : ℕ → ℝ → ℝ) (q₀ : ℝ → ℝ)
    (hq₀ : ContinuousOn q₀ (Icc 0 R)) (hp : ∀ r ∈ Icc 0 R, 0 < q₀ r)
    (hlim : TendstoUniformlyOn q q₀ atTop (Icc 0 R)) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧
      (∀ r ∈ Icc 0 R, c ≤ q₀ r ∧ ‖q₀ r‖ ≤ M) ∧
      ∀ᶠ n in atTop, ∀ r ∈ Icc 0 R, c ≤ q n r ∧ ‖q n r‖ ≤ M := by
  obtain ⟨c,hc,hc₀⟩ := isCompact_Icc.exists_forall_le' hq₀ hp
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hq₀.norm
  let M := max 0 B+1
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  have hbn (r : ℝ) (hr : r ∈ Icc 0 R) : ‖q₀ r‖ ≤ B := hB ⟨r,hr,rfl⟩
  refine ⟨c/2,M,half_pos hc,hM,?_,?_⟩
  · intro r hr
    exact ⟨(half_le_self hc.le).trans (hc₀ r hr),
      (hbn r hr).trans (by dsimp [M] <;> linarith [le_max_right (0 : ℝ) B])⟩
  · have he := (Metric.tendstoUniformlyOn_iff.mp hlim) (min (c/2) 1)
      (lt_min (half_pos hc) zero_lt_one)
    filter_upwards [he] with n hn r hr
    have hd : ‖q n r-q₀ r‖ < min (c/2) 1 := by
      simpa only [dist_eq_norm,norm_sub_rev] using hn r hr
    constructor
    · have hx := (le_abs_self (q₀ r-q n r)).trans (le_of_lt (by
        simpa only [Real.norm_eq_abs,abs_sub_comm] using hd))
      have hy := hc₀ r hr
      have hz := min_le_left (c/2) (1 : ℝ)
      linarith
    · have ht := norm_le_norm_sub_add (q n r) (q₀ r)
      have hz := min_le_right (c/2) (1 : ℝ)
      have hb := hbn r hr
      dsimp only [M]
      linarith [le_max_right (0 : ℝ) B]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeightLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive limiting and uniformly coercive mass weights for the actual matched family. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatched_uniform_weight_bounds (R : ℝ) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧
      (∀ r ∈ Icc 0 R, c ≤ ‖radialMatchedFreeProfile z₀ r‖^2 ∧
        ‖‖radialMatchedFreeProfile z₀ r‖^2‖ ≤ M) ∧
      ∀ᶠ i in atTop, ∀ r ∈ Icc 0 R, c ≤ ‖radialMatchedProfile (s i) (z i) r‖^2 ∧
        ‖‖radialMatchedProfile (s i) (z i) r‖^2‖ ≤ M := by
  apply spectralUniform_positive_bounds R
    (fun i r => ‖radialMatchedProfile (s i) (z i) r‖^2)
    (fun r => ‖radialMatchedFreeProfile z₀ r‖^2)
    ((radialMatchedFreeProfile_continuousOn s hs z z₀ hz hX hm R).norm.pow 2)
  · intro r hr
    exact sq_pos_of_pos (norm_pos_iff.mpr (radialMatchedFreeProfile_ne_zero s hs z z₀ hz r hr.1))
  · exact radialMatched_mass_uniform_limit s hs z z₀ hz hX hm R

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformAnnulus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed upper and lower annulus bounds for the full compact outgoing family. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShooting_uniform_annulus :
    ∃ κ ρ : ℝ, 0 < κ ∧ ρ < 1 ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      ∀ t : ℝ, Real.log innerBoundaryRadius ≤ t →
        κ ≤ ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ∧
        ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ≤ ρ := by
  classical
  by_contra h
  let ε : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε] <;> positivity
  have hf (k N : ℕ) : ∃ n, N ≤ n ∧ ∃ z : ProfileMatchingBall, ∃ t : ℝ,
      Real.log innerBoundaryRadius ≤ t ∧
      ¬ (ε k ≤ ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ∧
        ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ≤ 1-ε k) := by
    by_contra hh
    apply h
    refine ⟨ε k,1-ε k,hε k,by linarith [hε k],eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn z t ht
    by_contra hb
    exact hh ⟨n,hn,z,t,ht,hb⟩
  choose f hf z t ht hbad using hf
  let a : ℕ → ℕ := Nat.rec 0 (fun i b => f i b+1)
  let s : ℕ → ℕ := fun i => f i (a i)
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun i => by
    have hh := hf (i+1) (a (i+1))
    change f i (a i) < f (i+1) (a (i+1))
    have ha : a (i+1)=f i (a i)+1 := rfl
    exact (show f i (a i) < a (i+1) by rw [ha]; omega).trans_le hh)
  obtain ⟨z₀,σ,hσ,hz⟩ := CompactSpace.tendsto_subseq (fun i => z i (a i))
  have hν := radialShootingNu_subsequence_tendsto (s ∘ σ) (hs.comp hσ)
    (fun i => z (σ i) (a (σ i))) z₀ hz
  have hm := continuous_radialShootingM.continuousAt.tendsto.comp hz
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hconv := (radialExteriorCanonical_H_limit_subsequence (s ∘ σ) (hs.comp hσ)
    (fun i => radialShootingNu (s (σ i)) (z (σ i) (a (σ i))))
    (fun i => radialShootingM (z (σ i) (a (σ i))))
    (radialShootingQ z₀) (radialShootingM z₀) (by simp [radialShootingQ])
    hν hm δ ρ (Real.log innerBoundaryRadius) hδ hδm hsmall hρ hupper hlower).2
  have hεlim : Tendsto (fun i => ε (σ i)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have he1 := hεlim.eventually (gt_mem_nhds (show (0 : ℝ)<δ/2 by positivity))
  have he2 := hεlim.eventually (gt_mem_nhds (show (0 : ℝ)<1-ρ by linarith))
  have hu := (Metric.tendstoUniformlyOn_iff.mp hconv) (δ/2) (by positivity)
  obtain ⟨i,hi1,hi2,hiu⟩ := (he1.and (he2.and hu)).exists
  let ti := t (σ i) (a (σ i))
  let F := radialExteriorCanonical (radialShootingNu (s (σ i)) (z (σ i) (a (σ i))))
    (s (σ i)) (radialShootingM (z (σ i) (a (σ i)))) (Real.log innerBoundaryRadius) ti
  let F₀ := radialFreeSlowJet (radialShootingQ z₀) (radialShootingM z₀) ti
  have hti : Real.log innerBoundaryRadius ≤ ti := ht (σ i) (a (σ i))
  have hdist : dist F₀ F < δ/2 := hiu ti hti
  have hnorm : |‖F₀.1‖-‖F.1‖| ≤ dist F₀ F := by
    calc
      _ ≤ ‖F₀.1-F.1‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖F₀-F‖ := norm_fst_le (F₀-F)
      _ = dist F₀ F := (dist_eq_norm _ _).symm
  have hu0 := hupper ti hti
  have hl0 := hlower ti hti
  have hn := abs_le.mp hnorm
  apply hbad (σ i) (a (σ i))
  change ε (σ i) ≤ ‖F.1‖ ∧ ‖F.1‖ ≤ 1-ε (σ i)
  change ‖F₀.1‖+2*δ ≤ ρ at hu0
  change δ < ‖F₀.1‖ at hl0
  constructor <;> linarith [hn.1,hn.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformExteriorPressure
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual exterior pressure is uniformly small after multiplication by r². -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r : ℝ, innerBoundaryRadius < r →
      r^2*(‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n) < ε := by
  obtain ⟨κ,ρ,_hκ,hρ,hann⟩ := radialShooting_uniform_annulus
  let q := max ρ 0
  have hq : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := max_lt hρ (by norm_num)
  have hq2 : q^2 < 1 := by nlinarith
  let N := fun n : ℕ => n+radialInnerShootingThreshold
  have hN : StrictMono N := fun _ _ hij => Nat.add_lt_add_right hij _
  have hdecay : Tendsto (fun n => 2*((N n : ℝ)*(q^2)^(N n))) atTop (nhds 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_self_mul_const_pow_of_lt_one (sq_nonneg q) hq2).comp
        hN.tendsto_atTop).const_mul 2
  filter_upwards [hN.tendsto_atTop.eventually hann,
    hdecay.eventually (gt_mem_nhds hε)] with n hn he z r hr
  let Z := radialExteriorCanonical (radialShootingNu (N n) z) (N n) (radialShootingM z)
    (Real.log innerBoundaryRadius)
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hF : ‖(Z (Real.log r)).1‖ ≤ q :=
    (hn z (Real.log r) (Real.log_le_log
      (by linarith [innerBoundaryRadius_bounds.1]) hr.le)).2.trans (le_max_left _ _)
  rw [radialMatched_exterior_pressure n z r hr]
  calc
    _ ≤ 2*(N n : ℝ)*q^(2*N n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF _) (by positivity)
    _ = 2*((N n : ℝ)*(q^2)^(N n)) := by rw [pow_mul]; ring
    _ < ε := he

theorem radialMatched_global_pressure_bound :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r : ℝ, 0 ≤ r →
      ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) ≤ 1 := by
  filter_upwards [radialMatched_exterior_pressure_small 1 (by norm_num)] with n hn z r hr
  by_cases hi : r ≤ innerBoundaryRadius
  · exact ((radialMatchedAmplitude_inner_bounds n z r ⟨hr,hi⟩).2).trans (by norm_num)
  · have hrb : innerBoundaryRadius < r := lt_of_not_ge hi
    have hb := hn z r hrb
    have ha := radialShootingA_bounds n (profileMatchingParameter z)
    have hq : 0 ≤ ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n := div_nonneg (by positivity) ha.1.le
    have hr2 : 1 ≤ r^2 := by nlinarith [innerBoundaryRadius_bounds.1]
    have hq1 : ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n < 1 := by nlinarith
    exact ((div_lt_one ha.1).mp hq1).le.trans ha.2.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureSmallness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform smallness of the transported pressure in the form used by Hardy's inequality. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingA_tendsto_zero :
    Tendsto radialShootingA atTop (nhds 0) := by
  have hs : Tendsto (fun n : ℕ => n+radialInnerShootingThreshold) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  have hh := ((tendsto_one_div_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (nhds 0)).comp hs).div_const 2
  have he : radialShootingA=(fun n : ℕ => (1/((n+radialInnerShootingThreshold : ℕ) : ℝ))/2) := by
    funext n
    unfold radialShootingA
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  simpa only [Function.comp_def,zero_div] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFluxLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The transport coefficient converges by its mass-average identity, including
the origin; no derivative convergence across the pressure layer is used. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeightedFlux_average_nonneg (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) (r : ℝ) (hr : 0 ≤ r) :
    radialWeightedFlux (radialMatchedProfile n z) r=
      (6-2*radialShootingA n)*(r*
        radialAverage (fun t => ‖radialMatchedProfile n z t‖^2) r) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hd := radialMatchedProfile_deriv_eq_inner n z 0
      (show 0 < innerBoundaryRadius by linarith [innerBoundaryRadius_bounds.1])
    rw [radialShootingInner_derivative_zero] at hd
    simp [radialWeightedFlux,hd]
  · simpa only [Complex.sq_norm,mul_assoc] using
      radialMatchedWeightedFlux_average n z hX hm r hp

theorem radialUniform_const_mul (R : ℝ) (c : ℕ → ℝ) (c₀ : ℝ)
    (hc : Tendsto c atTop (𝓝 c₀)) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) (hf : TendstoUniformlyOn f g atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n r => c n*f n r) (fun r => c₀*g r) atTop (Icc 0 R) := by
  let : CompactSpace (Icc (0 : ℝ) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hd : Tendsto (fun n : ℕ => (n,n)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_id
  have hp : TendstoUniformly (fun n (r : Icc (0 : ℝ) R) => (c n,f n r))
      (fun r : Icc (0 : ℝ) R => (c₀,g r)) atTop := by
    intro u hu
    exact hd.eventually ((hc.tendstoUniformly_const.prodMk
      (tendstoUniformlyOn_iff_restrict.mp hf)) u hu)
  have ht := radial_compact_transform_limit
    (fun n (r : Icc (0 : ℝ) R) => (c n,f n r))
    (fun r : Icc (0 : ℝ) R => (c₀,g r))
    (continuous_const.prodMk (hg.comp continuous_subtype_val)) hp
    (fun p : Icc (0 : ℝ) R × (ℝ × ℝ) => p.2.1*p.2.2)
    (fun _ => by fun_prop)
  exact tendstoUniformlyOn_iff_restrict.mpr ht

theorem radialMatchedWeightedFlux_uniform_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun i r => radialWeightedFlux (radialMatchedProfile (s i) (z i)) r)
      (fun r => 6*(r*radialAverage (fun t => ‖radialMatchedFreeProfile z₀ t‖^2) r))
      atTop (Icc 0 R) := by
  let f := fun i r => ‖radialMatchedProfile (s i) (z i) r‖^2
  let g := fun r => ‖radialMatchedFreeProfile z₀ r‖^2
  have hg : Continuous g := (radialMatchedFreeProfile_continuous s hs z z₀ hz hX hm).norm.pow 2
  have hf : ∀ i, ContinuousOn (f i) (Icc 0 R) := fun i =>
    ((radialMatchedProfile_differentiable (s i) (z i) (hX i) (hm i)).continuous.norm.pow 2).continuousOn
  have havg := radial_derivative_integral_uniform R hR f g hf hg.continuousOn
    (radialMatched_mass_uniform_limit s hs z z₀ hz hX hm R)
  have hc : Tendsto (fun i => 6-2*radialShootingA (s i)) atTop (𝓝 6) := by
    simpa only [Function.comp_def,mul_zero,sub_zero] using
      tendsto_const_nhds.sub ((radialShootingA_tendsto_zero.comp hs.tendsto_atTop).const_mul 2)
  have ht := radialUniform_const_mul R _ 6 hc _ _
    (continuous_id.mul (continuous_radialAverage g hg)) havg
  apply ht.congr
  exact Eventually.of_forall (fun i r hr =>
    (radialMatchedWeightedFlux_average_nonneg (s i) (z i) (hX i) (hm i) r hr.1).symm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralComplexMultiplierLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform radial coefficient convergence gives complex operator-norm
convergence of the multipliers used in the lower-order pencil. -/

open MeasureTheory Set Filter Topology
namespace DefocusingNLS

theorem spectralL2ComplexMultiplier_difference_norm (μ : Measure ℝ) (q p : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (hp : AEStronglyMeasurable p μ)
    (M N : ℝ) (hbq : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (hbp : ∀ᵐ r ∂μ, ‖p r‖ ≤ N)
    (δ : ℝ) (hδ : ∀ᵐ r ∂μ, ‖q r-p r‖ ≤ δ) (u : Lp ℂ 2 μ) :
    ‖spectralL2ComplexMultiplier μ q hq M hbq u-
      spectralL2ComplexMultiplier μ p hp N hbp u‖ ≤ δ*‖u‖ :=
  spectralL2Weight_difference_norm μ q p hq hp M N hbq hbp δ hδ u

theorem spectralL2ComplexMultiplier_difference_opNorm (μ : Measure ℝ) (q p : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (hp : AEStronglyMeasurable p μ)
    (M N : ℝ) (hbq : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (hbp : ∀ᵐ r ∂μ, ‖p r‖ ≤ N)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ᵐ r ∂μ, ‖q r-p r‖ ≤ δ) :
    ‖spectralL2ComplexMultiplier μ q hq M hbq-
      spectralL2ComplexMultiplier μ p hp N hbp‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ0
  intro u
  exact spectralL2ComplexMultiplier_difference_norm μ q p hq hp M N hbq hbp δ hδ u

theorem spectralRadialWeightMultiplier_tendsto (R : ℝ)
    (w : ℕ → SpectralHarmonicWeight R) (w₀ : SpectralHarmonicWeight R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hw : ∀ n, ∀ᵐ r ∂radialPressureMeasure R,
      ‖(w n).density r-w₀.density r‖ ≤ δ n) :
    Tendsto (fun n => spectralRadialWeightMultiplier R (w n)) atTop
      (𝓝 (spectralRadialWeightMultiplier R w₀)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hδ0
  intro n
  exact spectralL2ComplexMultiplier_difference_opNorm (radialPressureMeasure R)
    (w n).density w₀.density (w n).radial_measurable w₀.radial_measurable
    (w n).bound w₀.bound (w n).radial_bound w₀.radial_bound (δ n) (hδ n) (hw n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralContinuousMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous coefficients on the fixed ball, with their actual L²
multipliers and the operator-norm consequence of uniform convergence. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem spectralContinuousCoefficient_bound (R : ℝ) (q : ℝ → ℝ)
    (hq : Continuous q) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖q r‖ ≤ (spectralContinuousCoefficient R q hq).bound :=
  Classical.choose_spec (isCompact_Icc.bddAbove_image hq.norm.continuousOn)
    (mem_image_of_mem _ hr)

theorem spectralContinuousMultiplier_tendsto (R : ℝ) (q : ℕ → ℝ → ℝ) (q₀ : ℝ → ℝ)
    (hq : ∀ n, Continuous (q n)) (hq₀ : Continuous q₀)
    (hlim : TendstoUniformlyOn q q₀ atTop (Icc 0 R)) :
    Tendsto (fun n => spectralRadialWeightMultiplier R
      (spectralContinuousCoefficient R (q n) (hq n))) atTop
      (𝓝 (spectralRadialWeightMultiplier R (spectralContinuousCoefficient R q₀ hq₀))) := by
  obtain ⟨δ,hδ,hδ0,hδb⟩ := spectralUniform_error_bound q q₀ hlim (fun n =>
    ⟨(spectralContinuousCoefficient R (q n) (hq n)).bound+
      (spectralContinuousCoefficient R q₀ hq₀).bound, fun r hr =>
        (norm_sub_le _ _).trans (add_le_add
          (spectralContinuousCoefficient_bound R (q n) (hq n) r hr)
          (spectralContinuousCoefficient_bound R q₀ hq₀ r hr))⟩)
  apply spectralRadialWeightMultiplier_tendsto R _ _ δ hδ hδ0
  intro n
  exact radialPressureMeasure_bound R (δ n) _ (hδb n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedMultiplierLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The mass and transport multipliers of the actual matched family. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatched_massMultiplier_tendsto (R : ℝ) :
    Tendsto (fun i => spectralRadialWeightMultiplier R
      (spectralContinuousCoefficient R (radialMatchedMassFunction (s i) (z i))
        (radialMatchedMassFunction_continuous (s i) (z i) (hX i) (hm i)))) atTop
      (𝓝 (spectralRadialWeightMultiplier R
        (spectralContinuousCoefficient R (radialMatchedFreeMassFunction z₀)
          (radialMatchedFreeMassFunction_continuous s hs z z₀ hz hX hm)))) := by
  apply spectralContinuousMultiplier_tendsto
  exact radialMatched_mass_uniform_limit s hs z z₀ hz hX hm R

theorem radialMatched_transportMultiplier_tendsto (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun i => spectralRadialWeightMultiplier R
      (spectralContinuousCoefficient R (radialMatchedTransportFunction (s i) (z i))
        (radialMatchedTransportFunction_continuous (s i) (z i) (hX i) (hm i)))) atTop
      (𝓝 (spectralRadialWeightMultiplier R
        (spectralContinuousCoefficient R (radialMatchedFreeTransportFunction z₀)
          (radialMatchedFreeTransportFunction_continuous s hs z z₀ hz hX hm)))) := by
  apply spectralContinuousMultiplier_tendsto
  have ht := radialMatchedWeightedFlux_uniform_limit s hs z z₀ hz hX hm R hR
  exact ht.congr (Eventually.of_forall (fun i r hr =>
    radialMatchedWeightedFlux_average_nonneg (s i) (z i) (hX i) (hm i) r hr.1))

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

theorem spectralRieszObservation_tendsto {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℕ → StrongDual ℝ E →L[ℝ] Z) (T₀ : StrongDual ℝ E →L[ℝ] Z)
    (hT : Tendsto T atTop (𝓝 T₀)) :
    Tendsto (fun n => (T n).comp (spectralRealRiesz E))
      atTop (𝓝 (T₀.comp (spectralRealRiesz E))) := by
  exact ((ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) Z).continuous₂.continuousAt.tendsto).comp
    (hT.prodMk_nhds tendsto_const_nhds)

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem observedComplexInverse_tendsto (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R) :
    Tendsto (s.observedComplexInverse ell (hl.trans hlR)) atTop
      (𝓝 (s.observedComplexLimit ell hl hlR)) := by
  have h := spectralRieszObservation_tendsto (E := SpectralHarmonicPair ell R)
    (Z := SpectralRadialObservationSpace R) _ _ (s.observedInverse_tendsto ell hl hlR)
  let A := ContinuousLinearMap.restrictScalarsIsometry ℂ
    (SpectralHarmonicPair ell R) (SpectralRadialObservationSpace R) ℝ ℝ
  apply A.isometry.tendsto_nhds_iff.mpr
  exact h

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactPencil
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The compact analytic pencil produced by the weighted pressure inverse. -/

open Filter Topology
namespace DefocusingNLS
theorem spectralComposition_tendsto {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : ℕ → F →L[ℂ] G) (T₀ : F →L[ℂ] G)
    (K : ℕ → E →L[ℂ] F) (K₀ : E →L[ℂ] F)
    (hT : Tendsto T atTop (𝓝 T₀)) (hK : Tendsto K atTop (𝓝 K₀)) :
    Tendsto (fun n => (T n).comp (K n)) atTop (𝓝 (T₀.comp K₀)) := by
  exact ((ContinuousLinearMap.compL ℂ E F G).continuous₂.continuousAt.tendsto).comp
    (hT.prodMk_nhds hK)

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem compactPencil_compact (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hR : 0 < R) (n : ℕ)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) :
    IsCompactOperator (s.compactPencil ell hR n K) := by
  exact (spectralHarmonicObservation_compact ell R hR).comp_clm
    ((spectralHarmonicPenaltyInverseComplex ell R (s.weight n) s.lower s.lower_pos
      (s.radial_lower n) (s.angular_lower n) (s.pressure n) (s.pressure_measurable n)
      (s.pressure_bound n) (s.pressure_nonneg n) (s.scale n) (s.scale_pos n)).comp K)

theorem compactPencil_tendsto (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : ℕ → SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (K₀ : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (hK : Tendsto K atTop (𝓝 K₀)) :
    Tendsto (fun n => s.compactPencil ell (hl.trans hlR) n (K n)) atTop
      (𝓝 (s.limitPencil ell hl hlR K₀)) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  change Tendsto (fun n => (s.observedComplexInverse ell (hl.trans hlR) n).comp (K n))
    atTop (𝓝 ((s.observedComplexLimit ell hl hlR).comp K₀))
  exact spectralComposition_tendsto (E := SpectralRadialObservationSpace R)
    (F := SpectralHarmonicPair ell R) (G := SpectralRadialObservationSpace R)
    _ _ K K₀ (s.observedComplexInverse_tendsto ell hl hlR) hK

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Operator-norm continuity of the lower-order weak equation. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralSandwich_tendsto {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : F →L[ℂ] G) (B : E →L[ℂ] F)
    (Q : ℕ → F →L[ℂ] F) (Q₀ : F →L[ℂ] F)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) :
    Tendsto (fun n => (A.comp (Q n)).comp B) atTop (𝓝 ((A.comp Q₀).comp B)) := by
  exact spectralComposition_tendsto _ _ _ _
    (spectralComposition_tendsto (fun _ => A) A Q Q₀ tendsto_const_nhds hQ)
    tendsto_const_nhds

theorem spectralWeakOperator_tendsto {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V D : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q A : ℕ → F →L[ℂ] F)
    (Q₀ A₀ : F →L[ℂ] F)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hA : Tendsto A atTop (𝓝 A₀))
    (c ζ : ℕ → ℂ) (c₀ ζ₀ : ℂ)
    (hc : Tendsto c atTop (𝓝 c₀)) (hζ : Tendsto ζ atTop (𝓝 ζ₀))
    (B : ℕ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (B₀ : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun n => spectralWeakOperator V D T (Q n) (A n) (c n) (ζ n) (B n))
      atTop (𝓝 (spectralWeakOperator V D T Q₀ A₀ c₀ ζ₀ B₀)) := by
  let RV := spectralPairRiesz V
  let RD := spectralPairRiesz D
  let RT := spectralPairRiesz T
  let P := ContinuousLinearMap.fst ℂ (F × F) (ℂ × ℂ)
  let H := ContinuousLinearMap.snd ℂ (F × F) (ℂ × ℂ)
  let J := spectralPairSkew (F)
  have hQQ : Tendsto (fun n => (Q n).prodMap (Q n)) atTop (𝓝 (Q₀.prodMap Q₀)) :=
    ((ContinuousLinearMap.prodMapL ℂ (F) (F)
      (F) (F)).continuous.continuousAt.tendsto).comp
        (hQ.prodMk_nhds hQ)
  have hAA : Tendsto (fun n => (A n).prodMap (A n)) atTop (𝓝 (A₀.prodMap A₀)) :=
    ((ContinuousLinearMap.prodMapL ℂ (F) (F)
      (F) (F)).continuous.continuousAt.tendsto).comp
        (hA.prodMk_nhds hA)
  have hmass := spectralSandwich_tendsto RV P _ _ hQQ
  have hskew := spectralSandwich_tendsto RV (J.comp P) _ _ hQQ
  have htransport := spectralSandwich_tendsto RD (J.comp P) _ _ hAA
  have hboundary := spectralSandwich_tendsto RT H B B₀ hB
  exact ((hmass.add ((hc.sub hζ).smul hskew)).add htransport).add hboundary

theorem spectralLowerOrderOperator_tendsto (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q A : ℕ → SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R)
    (Q₀ A₀ : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hA : Tendsto A atTop (𝓝 A₀))
    (c ζ : ℕ → ℂ) (c₀ ζ₀ : ℂ)
    (hc : Tendsto c atTop (𝓝 c₀)) (hζ : Tendsto ζ atTop (𝓝 ζ₀))
    (B : ℕ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (B₀ : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun n => spectralLowerOrderOperator ell R hR (Q n) (A n) (c n) (ζ n) (B n))
      atTop (𝓝 (spectralLowerOrderOperator ell R hR Q₀ A₀ c₀ ζ₀ B₀)) := by
  unfold spectralLowerOrderOperator
  exact spectralWeakOperator_tendsto _ _ _ _ _ _ _ hQ hA _ _ _ _ hc hζ _ _ hB

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFreeSubunit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting profile is uniformly subunit away from its flat core. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeExterior_norm (z : ProfileMatchingBall) (r : ℝ) :
    ‖radialShootingFreeExterior z r‖=
      ‖(radialFreeSlowJet (radialShootingQ z) (radialShootingM z) (Real.log r)).1‖ := by
  rw [radialShootingFreeExterior,norm_mul]
  have he : ‖Complex.exp ((-2*radialShootingQ z)*(Real.log r : ℂ))‖=1 := by
    simp [Complex.norm_exp,radialShootingQ,Complex.mul_re,Complex.mul_im]
  rw [he,one_mul]

theorem radialMatchedFreeProfile_subunit (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) < r) :
    ‖radialMatchedFreeProfile z r‖ < 1 := by
  by_cases hi : r ≤ innerBoundaryRadius
  · rw [radialMatchedFreeProfile,ite_eq_left hi,ite_eq_right (not_le.mpr hr)]
    obtain ⟨hb,hl,hu,hlu,hwidth,_⟩ := radialShooting_geometry (profileMatchingParameter z)
    obtain ⟨hJ,hFI,hGI,hbound,_⟩ := radialFreeInnerJet_spec (profileMatchingParameter z)
    exact radial_free_modulus_lt_one _ _ _ hb hl hu hlu hwidth _ _ hJ.fst hJ.snd
      hFI hGI (fun t _ => hbound t) r ⟨hr,hi⟩
  · rw [radialMatchedFreeProfile,ite_eq_right hi,radialShootingFreeExterior_norm]
    obtain ⟨δ,ρ,hδ,_,_,hρ,hupper,_⟩ := radialShooting_free_annulus z
    have hb := hupper (Real.log r)
      (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) (lt_of_not_ge hi).le)
    linarith

theorem radialMatchedFreeProfile_uniform_subunit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (R d : ℝ) (hd : 0 < d) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ r ∈ Icc (radialShootingR (profileMatchingParameter z₀)+d) R,
      ‖radialMatchedFreeProfile z₀ r‖ ≤ ρ := by
  let l := radialShootingR (profileMatchingParameter z₀)
  have hl : 0 ≤ l+d := by
    have h := (radialShooting_geometry (profileMatchingParameter z₀)).2.1
    dsimp [l]
    linarith
  have hc := (radialMatchedFreeProfile_continuousOn s hs z z₀ hz hX hm R).mono
    (show Icc (l+d) R ⊆ Icc 0 R from fun r hr => ⟨hl.trans hr.1,hr.2⟩)
  obtain ⟨δ,hδ,hbound⟩ := isCompact_Icc.exists_forall_le'
    (continuousOn_const.sub hc.norm)
    (fun r hr => sub_pos.mpr (radialMatchedFreeProfile_subunit z₀ r (by
      change l < r
      linarith [hr.1])))
  refine ⟨1-δ,by linarith,fun r hr => ?_⟩
  have hb := hbound r hr
  change δ ≤ 1-‖radialMatchedFreeProfile z₀ r‖ at hb
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingPressureLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weak-star pressure convergence for the actual inner shooting family. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem radialShootingInner_pressure_weakstar (s : ℕ → ℕ) (hs : StrictMono s)
    (w : ℕ → RadialShootingDisk) (w₀ : RadialShootingDisk)
    (hw : Tendsto w atTop (𝓝 w₀)) (φ : ℝ → ℝ)
    (hφ : Integrable φ (radialPressureMeasure innerBoundaryRadius)) :
    Tendsto (fun i => ∫ r, (radialShootingInnerAmplitude (s i) (w i) r)^
      (2*(s i+radialInnerShootingThreshold))*φ r ∂radialPressureMeasure innerBoundaryRadius)
      atTop (𝓝 (∫ r, (Iic (radialShootingR w₀)).indicator
        (fun _ : ℝ => radialShootingB w₀) r*φ r ∂radialPressureMeasure innerBoundaryRadius)) := by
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
  have hconv := radial_coupled_pressure_weakstar innerBoundaryRadius (radialShootingR w₀)
    (radialShootingB w₀) innerBoundaryRadius_lower hu hR₀ hslt hwidth hb₀
    (fun r => (radialFreeInnerJet w₀ r).1) (fun r => (radialFreeInnerJet w₀ r).2)
    hJ.fst hJ.snd hFI hGI (fun r _ => hbound r)
    (fun i => radialShootingInnerData (s i) (w i)) (fun i => radialShootingInnerData_R (s i) (w i))
    (fun i => radialShootingInnerAmplitude (s i) (w i))
    (fun i => by simpa only [radialShootingInnerData_R] using
      radialShootingInnerAmplitude_spec (s i) (w i)) hp hc hb hlo φ hφ
  simpa only [radialShootingInnerData_p,Nat.add_sub_cancel] using hconv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPressureLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weak-star pressure convergence on the full fixed matching ball. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure_uniform_zero (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) :
    TendstoUniformlyOn (fun i r => ‖radialMatchedProfile (s i) (z i) r‖^
      (2*(s i+radialInnerShootingThreshold))) (fun _ => (0 : ℝ)) atTop
      (Ioi innerBoundaryRadius) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hs.tendsto_atTop.eventually (radialMatched_exterior_pressure_small ε hε)]
    with i hi r hr
  have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
  let P := ‖radialMatchedProfile (s i) (z i) r‖^(2*(s i+radialInnerShootingThreshold))
  have hP : 0 ≤ P := by positivity
  have hq : 0 ≤ P/radialShootingA (s i) := div_nonneg hP ha.1.le
  have h1 : P ≤ P/radialShootingA (s i) := by
    apply (le_div_iff₀ ha.1).2
    exact mul_le_of_le_one_right hP ha.2.le
  have hr' : innerBoundaryRadius < r := hr
  have hr2 : 1 ≤ r^2 := by nlinarith [innerBoundaryRadius_bounds.1]
  have h2 := mul_le_mul_of_nonneg_right hr2 hq
  have h2' : P/radialShootingA (s i) ≤ r^2*(P/radialShootingA (s i)) := by
    simpa only [one_mul] using h2
  have h3 := hi (z i) r hr
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hP]
  exact h1.trans_lt (h2'.trans_lt h3)

theorem radialMatched_pressure_weakstar (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (R : ℝ) (hR : innerBoundaryRadius ≤ R) (φ : ℝ → ℝ)
    (hφ : Integrable φ (radialPressureMeasure R)) :
    Tendsto (fun i => ∫ r, ‖radialMatchedProfile (s i) (z i) r‖^
      (2*(s i+radialInnerShootingThreshold))*φ r ∂radialPressureMeasure R) atTop
      (𝓝 (∫ r, (Iic (radialShootingR (profileMatchingParameter z₀))).indicator
        (fun _ : ℝ => radialShootingB (profileMatchingParameter z₀)) r*φ r
          ∂radialPressureMeasure R)) := by
  let P := fun i r => ‖radialMatchedProfile (s i) (z i) r‖^
    (2*(s i+radialInnerShootingThreshold))
  let μ := radialPressureMeasure R
  have hμ : μ.restrict (Iic innerBoundaryRadius)=radialPressureMeasure innerBoundaryRadius :=
    radialPressureMeasure_restrict R innerBoundaryRadius hR
  have hPmeas (i : ℕ) : AEStronglyMeasurable (P i) μ :=
    ((radialMatchedProfile_differentiable (s i) (z i) (hX i) (hm i)).continuous.norm.pow _).aestronglyMeasurable
  have hb : ∀ᶠ i in atTop, ∀ᵐ r ∂μ, ‖P i r‖ ≤ 1 := by
    filter_upwards [hs.tendsto_atTop.eventually radialMatched_global_pressure_bound] with i hi
    apply radialPressureMeasure_bound
    intro r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ P i r by positivity)]
    exact hi (z i) r hr.1
  have hI := radialShootingInner_pressure_weakstar s hs
    (fun i => profileMatchingParameter (z i)) (profileMatchingParameter z₀)
    (continuous_profileMatchingParameter.continuousAt.tendsto.comp hz) φ
    (by simpa only [← hμ] using hφ.restrict (s := Iic innerBoundaryRadius))
  have heI (i : ℕ) :
      (∫ r, P i r*φ r ∂μ.restrict (Iic innerBoundaryRadius))=
        ∫ r, (radialShootingInnerAmplitude (s i) (profileMatchingParameter (z i)) r)^
          (2*(s i+radialInnerShootingThreshold))*φ r
            ∂radialPressureMeasure innerBoundaryRadius := by
    rw [hμ]
    apply integral_congr_ae
    apply (ae_withDensity_iff (by fun_prop)).2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr _
    rw [show P i r = _ from congrArg (fun a : ℝ => a^(2*(s i+radialInnerShootingThreshold)))
      (radialMatchedAmplitude_eq_inner (s i) (z i) r hr)]
  have hO : Tendsto (fun i => ∫ r in Ioi innerBoundaryRadius, P i r*φ r ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict (Ioi innerBoundaryRadius))
      (F := fun i r => P i r*φ r) (f := fun _ => (0 : ℝ)) (fun r => ‖φ r‖)
      (Eventually.of_forall (fun i => (hPmeas i).restrict.mul hφ.aestronglyMeasurable.restrict))
      (by
        filter_upwards [hb] with i hi
        filter_upwards [ae_restrict_of_ae hi] with r hr
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hr)
      hφ.norm.restrict
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        simpa only [zero_mul] using
          ((radialMatched_exterior_pressure_uniform_zero s hs z).tendsto_at hr).mul_const (φ r))
    simpa only [integral_zero] using ht
  have hgeo := radialShooting_geometry (profileMatchingParameter z₀)
  rw [radialPressureMeasure_step_integral _ _ _ (by linarith [hgeo.2.1]) hgeo.2.2.2.1] at hI
  rw [radialPressureMeasure_step_integral _ _ _ (by linarith [hgeo.2.1])
    (hgeo.2.2.2.1.trans hR)]
  have hsum := hI.add hO
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [hb] with i hi
  have hint : Integrable (fun r => P i r*φ r) μ := hφ.bdd_mul (hPmeas i) hi
  rw [← heI]
  simpa only [compl_Iic] using integral_add_compl measurableSet_Iic hint

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSubunitPressure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure divided by its small scale vanishes uniformly where the limiting amplitude is subunit. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralSubunit_scaled_power_uniform {s : Set ℝ} (H : ℕ → ℝ → ℝ) (H₀ : ℝ → ℝ)
    (hH : TendstoUniformlyOn H H₀ atTop s) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbound : ∀ r ∈ s, ‖H₀ r‖ ≤ ρ) (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
    TendstoUniformlyOn (fun n r => (p n : ℝ)*(H n r)^(p n)) (fun _ => 0) atTop s := by
  let q := (ρ+1)/2
  have hq0 : 0 ≤ q := by dsimp [q] <;> positivity
  have hq1 : q < 1 := by dsimp [q] <;> linarith
  have hgap : 0 < q-ρ := by dsimp [q] <;> linarith
  have hclose : ∀ᶠ n in atTop, ∀ r ∈ s, ‖H n r‖ ≤ q := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hH) (q-ρ) hgap] with n hn r hr
    have hd : ‖H n r-H₀ r‖ < q-ρ := by
      simpa only [dist_eq_norm,norm_sub_rev] using hn r hr
    exact (norm_le_norm_sub_add (H n r) (H₀ r)).trans (by linarith [hbound r hr])
  have hdecay : Tendsto (fun n => (p n : ℝ)*q^(p n)) atTop (𝓝 0) :=
    (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).comp hp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hclose,hdecay.eventually (Iio_mem_nhds hε)] with n hn hb r hr
  rw [dist_zero_left,norm_mul,norm_pow,Real.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn r hr) (p n))
    (Nat.cast_nonneg (p n))).trans_lt hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPowerPressureAway
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exterior small-pressure hypothesis follows from subunit amplitude
convergence. The scale is the reciprocal of the nonlinear exponent. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralPower_pressure_away (R L K : ℝ) (hK : 0 ≤ K)
    (w : ℕ → SpectralHarmonicWeight R)
    (hw : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, ‖(w n).density r‖ ≤ K)
    (H : ℕ → ℝ → ℝ) (H₀ : ℝ → ℝ)
    (hH : TendstoUniformlyOn H H₀ atTop (Icc 0 R ∩ Ioi L))
    (hunit : ∀ n r, r ∈ Icc 0 R ∩ Ioi L → ‖H n r‖ ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbound : ∀ r ∈ Icc 0 R ∩ Ioi L, ‖H₀ r‖ ≤ ρ)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
    ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ r ∂radialPressureMeasure R, L < r →
        ‖(1/(p n : ℝ))⁻¹*((w n).density r*(H n r)^(p n))‖ ≤ η n := by
  have ht := spectralSubunit_scaled_power_uniform H H₀ hH ρ hρ hρ1 hbound p hp
  have hb (n : ℕ) : ∃ B : ℝ, ∀ r ∈ Icc 0 R ∩ Ioi L,
      ‖(p n : ℝ)*(H n r)^(p n)-(0 : ℝ)‖ ≤ B := by
    refine ⟨p n,fun r hr => ?_⟩
    rw [sub_zero,norm_mul,norm_pow,Real.norm_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hunit n r hr))
  obtain ⟨δ,hδ,hδ0,hδb⟩ := spectralUniform_error_bound
    (fun n r => (p n : ℝ)*(H n r)^(p n)) (fun _ => 0) ht hb
  refine ⟨fun n => K*δ n,fun n => mul_nonneg hK (hδ n),?_,?_⟩
  · simpa only [mul_zero] using hδ0.const_mul K
  · intro n
    have hr : ∀ᵐ r ∂radialPressureMeasure R, r ∈ Icc 0 R := by
      unfold radialPressureMeasure
      apply (ae_withDensity_iff (by fun_prop)).2
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr _
      exact hr
    filter_upwards [hw n,hr] with r hwr hr hL
    have hd : ‖(p n : ℝ)*(H n r)^(p n)‖ ≤ δ n := by
      simpa only [sub_zero] using hδb n r ⟨hr,hL⟩
    calc
      _ = ‖(w n).density r‖*‖(p n : ℝ)*(H n r)^(p n)‖ := by
        simp only [one_div,inv_inv,norm_mul]
        ring
      _ ≤ K*δ n := mul_le_mul hwr hd (norm_nonneg _) hK

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPenaltyFamily
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched profiles instantiate every coefficient hypothesis of the
singular pressure-inverse limit; no operator convergence is assumed here. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_penaltyFamily (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (R : ℝ) (hR : innerBoundaryRadius ≤ R) :
    ∃ N : ℕ, ∃ F : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z₀)),
      (∀ i, (F.weight i).density=fun r => ‖radialMatchedProfile (s (i+N)) (z (i+N)) r‖^2) ∧
      F.limitWeight.density=(fun r => ‖radialMatchedFreeProfile z₀ r‖^2) ∧
      (∀ i, F.pressure i=fun r => ‖radialMatchedProfile (s (i+N)) (z (i+N)) r‖^
        (2*(s (i+N)+radialInnerShootingThreshold))) ∧
      (∀ i, F.scale i=radialShootingA (s (i+N))) ∧
      F.corePressure=radialShootingB (profileMatchingParameter z₀) := by
  obtain ⟨c,M,hc,hM,hlim,hbounds⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hbounds.and (hs.tendsto_atTop.eventually radialMatched_global_pressure_bound))
  let t := fun i => s (i+N)
  let y := fun i => z (i+N)
  have ht : StrictMono t := fun i j hij => hs (Nat.add_lt_add_right hij N)
  have hshift : Tendsto (fun i : ℕ => i+N) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  have hy : Tendsto y atTop (𝓝 z₀) := hz.comp hshift
  have hXt (i : ℕ) : HasRadialExterior (radialShootingNu (t i+radialInnerShootingThreshold) (y i))
      (t i+radialInnerShootingThreshold) (radialShootingM (y i)) (Real.log innerBoundaryRadius) := hX (i+N)
  have hmt (i : ℕ) : radialMatchingMap (t i) (y i)=0 := hm (i+N)
  let q := fun i r => ‖radialMatchedProfile (t i) (y i) r‖^2
  let q₀ := fun r => ‖radialMatchedFreeProfile z₀ r‖^2
  let p := fun i => 2*(t i+radialInnerShootingThreshold)
  let P := fun i r => ‖radialMatchedProfile (t i) (y i) r‖^(p i)
  have hq (i : ℕ) : Continuous (q i) :=
    (radialMatchedProfile_differentiable (t i) (y i) (hXt i) (hmt i)).continuous.norm.pow 2
  have hq₀ : Continuous q₀ := (radialMatchedFreeProfile_continuous s hs z z₀ hz hX hm).norm.pow 2
  have hqb (i : ℕ) : ∀ r ∈ Icc 0 R, ‖q i r‖ ≤ M :=
    fun r hr => ((hN (i+N) (by omega)).1 r hr).2
  have hql (i : ℕ) : ∀ r ∈ Icc 0 R, c ≤ q i r :=
    fun r hr => ((hN (i+N) (by omega)).1 r hr).1
  let w := fun i => spectralContinuousWeight R (q i) (hq i) M (hqb i)
  let w₀ := spectralContinuousWeight R q₀ hq₀ M (fun r hr => (hlim r hr).2)
  have hwl (i : ℕ) := spectralContinuousWeight_lower R (q i) (hq i) M (hqb i) c (hql i)
  have hw₀l := spectralContinuousWeight_lower R q₀ hq₀ M (fun r hr => (hlim r hr).2)
    c (fun r hr => (hlim r hr).1)
  have hqu := radialMatched_mass_uniform_limit t ht y z₀ hy hXt hmt R
  obtain ⟨δ,hδ,hδ0,hδb⟩ := spectralUniform_error_bound q q₀ hqu (fun i =>
    ⟨2*M,fun r hr => (norm_sub_le (q i r) (q₀ r)).trans (by
      have h1 := hqb i r hr
      have h2 := (hlim r hr).2
      linarith)⟩)
  have hp : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun i => by dsimp [p]; omega) ht.tendsto_atTop
  have hp0 (i : ℕ) : 0 < p i := by
    have h := radialShootingInner_power_pos (t i) (profileMatchingParameter (y i))
    dsimp [p]
    omega
  have hPb (i : ℕ) : ∀ r ∈ Icc 0 R, ‖P i r‖ ≤ 1 := by
    intro r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ P i r by positivity)]
    exact (hN (i+N) (by omega)).2 (y i) r hr.1
  have hPmeas (i : ℕ) : AEStronglyMeasurable (P i) (radialPressureMeasure R) :=
    ((radialMatchedProfile_differentiable (t i) (y i) (hXt i) (hmt i)).continuous.norm.pow _).aestronglyMeasurable
  have haw : ∀ d : ℝ, 0 < d → ∃ η : ℕ → ℝ, (∀ i, 0 ≤ η i) ∧
      Tendsto η atTop (𝓝 0) ∧ ∀ i, ∀ᵐ r ∂radialPressureMeasure R,
        radialShootingR (profileMatchingParameter z₀)+d < r →
          ‖(1/(p i : ℝ))⁻¹*((w i).density r*P i r)‖ ≤ η i := by
    intro d hd
    obtain ⟨ρ,hρ,hρb⟩ := radialMatchedFreeProfile_uniform_subunit t ht y z₀ hy hXt hmt R d hd
    apply spectralPower_pressure_away R (radialShootingR (profileMatchingParameter z₀)+d)
      M hM w (fun i => (w i).radial_bound)
      (fun i r => ‖radialMatchedProfile (t i) (y i) r‖)
      (fun r => ‖radialMatchedFreeProfile z₀ r‖)
      ((uniformContinuous_norm.comp_tendstoUniformlyOn
        (radialMatchedProfile_uniform_limit t ht y z₀ hy R)).mono inter_subset_left)
      ?_ (max ρ 0) (le_max_right _ _) (max_lt hρ (by norm_num)) ?_ p hp
    · intro i r hr
      rw [norm_norm]
      apply (pow_le_one_iff_of_nonneg (norm_nonneg _) (hp0 i).ne').mp
      simpa only [P,norm_pow,norm_norm] using hPb i r hr.1
    · intro r hr
      rw [norm_norm]
      exact (hρb r ⟨hr.2.le,hr.1.2⟩).trans (le_max_left _ _)
  let F : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z₀)) := {
    weight := w
    limitWeight := w₀
    lower := c
    lower_pos := hc
    radial_lower := fun i => (hwl i).1
    angular_lower := fun i => (hwl i).2
    limit_radial_lower := hw₀l.1
    limit_angular_lower := hw₀l.2
    error := δ
    error_nonneg := hδ
    error_zero := hδ0
    radial_error := fun i => radialPressureMeasure_bound R (δ i) _ (hδb i)
    angular_error := fun i => by
      unfold spectralAngularMeasure
      apply (ae_withDensity_iff (by fun_prop)).2
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr _
      exact hδb i r hr
    pressure := P
    pressure_measurable := hPmeas
    pressure_bound := fun i => radialPressureMeasure_bound R 1 _ (hPb i)
    pressure_nonneg := fun i => Eventually.of_forall (fun r => by positivity)
    scale := fun i => 1/(p i : ℝ)
    scale_pos := fun i => one_div_pos.mpr (Nat.cast_pos.mpr (hp0 i))
    scale_zero := (tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0)).comp hp
    corePressure := radialShootingB (profileMatchingParameter z₀)
    corePressure_pos := by have hb := (radialShooting_geometry (profileMatchingParameter z₀)).1; linarith [hb.1]
    pressure_weak := fun φ hφ => radialMatched_pressure_weakstar t ht y z₀ hy hXt hmt R hR φ hφ
    pressure_away := haw }
  refine ⟨N,F,fun _ => rfl,rfl,fun _ => rfl,?_,rfl⟩
  intro i
  dsimp [F,p,radialShootingA,t]
  push_cast
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakParameterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual weak operators converge when the spectral parameter also varies. -/

open Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeakOperator_parameter_tendsto (ell : ℕ) (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (R : ℝ) (hR : 0 < R)
    (ζ : ℕ → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ atTop (𝓝 ζ₀)) (B : ℕ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (B₀ : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun i => radialMatchedWeakOperator (s i) ell (z i) (hX i) (hm i) R hR (ζ i) (B i))
      atTop (𝓝 (radialMatchedLimitWeakOperator ell z₀
        (radialMatchedFreeMassFunction_continuous s hs z z₀ hz hX hm) R hR ζ₀ B₀)) := by
  have hr : Tendsto (fun i => 6-2*radialShootingA (s i)) atTop (𝓝 (6 : ℝ)) := by
    simpa only [Function.comp_def,mul_zero,sub_zero] using
      tendsto_const_nhds.sub ((radialShootingA_tendsto_zero.comp hs.tendsto_atTop).const_mul 2)
  have hc : Tendsto (fun i => ((6-2*radialShootingA (s i) : ℝ) : ℂ)) atTop (𝓝 (6 : ℂ)) := by
    exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  unfold radialMatchedWeakOperator radialMatchedLimitWeakOperator
  apply spectralLowerOrderOperator_tendsto
  · exact radialMatched_massMultiplier_tendsto s hs z z₀ hz hX hm R
  · exact radialMatched_transportMultiplier_tendsto s hs z z₀ hz hX hm R hR.le
  · exact hc
  · exact hζ
  · exact hB

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactKernelLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalized kernel vectors persist under operator-norm convergence to a compact operator. -/

open Set Filter Topology
namespace DefocusingNLS

theorem compact_kernel_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (v : ℕ → E) (hv : ∀ n, ‖v n‖=1) (he : ∀ n, K n (v n)=v n) :
    ∃ v₀ : E, ‖v₀‖=1 ∧ K₀ v₀=v₀ := by
  have hb (n : ℕ) : v n ∈ Metric.closedBall (0 : E) 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hv n] using (le_refl (1 : ℝ))
  have hcomp := hc.isCompact_closure_image_closedBall 1
  obtain ⟨v₀,_,φ,hφ,ht⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem K₀ (hb n)))
  have hzero : Tendsto (fun n => v n-K₀ (v n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖K n-K₀‖)
    · intro n
      have hn := (K n-K₀).le_opNorm (v n)
      simpa only [FunLike.coe_sub,Pi.sub_apply,he n,hv n,mul_one] using hn
    · have hconst : Tendsto (fun _ : ℕ => K₀) atTop (𝓝 K₀) := tendsto_const_nhds
      simpa only [sub_self,norm_zero] using (hK.sub hconst).norm
  have ht' : Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
    have hs := (hzero.comp hφ.tendsto_atTop).add ht
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using hs
  have hn : ‖v₀‖=1 := by
    apply tendsto_nhds_unique ht'.norm
    simpa only [hv] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hfix : K₀ v₀=v₀ :=
    tendsto_nhds_unique (K₀.continuous.continuousAt.tendsto.comp ht') ht
  exact ⟨v₀,hn,hfix⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactKernelExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Absence of a limiting compact kernel excludes nearby kernels. -/

open Filter Topology
namespace DefocusingNLS

theorem compact_kernel_eventually_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (hzero : ∀ v, K₀ v=v → v=0) :
    ∀ᶠ n in atTop, ∀ v, K n v=v → v=0 := by
  have hunit : ∀ᶠ n in atTop, ¬∃ v, ‖v‖=1 ∧ K n v=v := by
    by_contra h
    have hf : ∃ᶠ n in atTop, ∃ v, ‖v‖=1 ∧ K n v=v := by
      exact h
    obtain ⟨φ,hφ,hv⟩ := exists_seq_forall_of_frequently hf
    choose v hvn hve using hv
    obtain ⟨v₀,hn,he⟩ := compact_kernel_limit (K ∘ φ) K₀ (hK.comp hφ) hc v hvn hve
    rw [hzero v₀ he,norm_zero] at hn
    exact zero_ne_one hn
  filter_upwards [hunit] with n hn v hv
  by_contra hne
  apply hn
  refine ⟨((‖v‖ : ℂ)⁻¹) • v,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  · rw [map_smul,hv]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compactness and holomorphy also hold for the constrained limiting pencil. -/

open Filter Topology
namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

theorem limitPencil_compact (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) :
    IsCompactOperator (s.limitPencil ell hl hlR K) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  apply isCompactOperator_of_tendsto
    (s.compactPencil_tendsto ell hl hlR (fun _ => K) K tendsto_const_nhds)
  exact Eventually.of_forall (fun n => s.compactPencil_compact ell (hl.trans hlR) n K)

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Absence of limiting weak kernels is stable for the actual penalty pencil. -/

open Filter Topology
namespace DefocusingNLS.SpectralPenaltyFamily

theorem compactPencil_eventually_kernel_zero {R L : ℝ}
    (s : SpectralPenaltyFamily R L) (ell : ℕ) (hL : 0 < L) (hLR : L < R)
    (K : ℕ → SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (K₀ : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (hK : Tendsto K atTop (𝓝 K₀))
    (hzero : ∀ v, s.limitPencil ell hL hLR K₀ v=v → v=0) :
    ∀ᶠ n in atTop, ∀ v, s.compactPencil ell (hL.trans hLR) n (K n) v=v → v=0 := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact compact_kernel_eventually_zero _ _ (s.compactPencil_tendsto ell hL hLR K K₀ hK)
    (s.limitPencil_compact ell hL hLR K₀) hzero

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPencilExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero free matching determinant excludes nearby matched weak kernels.
The weights and pressure may be supplied by `radialMatched_penaltyFamily`. -/

open Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedPencil_eventually_kernel_zero
    (ell : ℕ) (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (hz₁ : z₀.val.1=0) (hz₀ : diskProfile (profileMatchingParameter z₀)=0)
    (R : ℝ) (hLR : radialShootingR (profileMatchingParameter z₀)<R)
    (F : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z₀)))
    (hmass : F.limitWeight.density=radialMatchedFreeMassFunction z₀)
    (ζ : ℕ → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ atTop (𝓝 ζ₀))
    (hζ₀ : -(1/32 : ℝ)≤ζ₀.re)
    (B : ℕ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (B₀ : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : Tendsto B atTop (𝓝 B₀))
    (hBoundary : B₀=spectralFluxBoundary R (radialMatchedFreeMassFunction z₀ R)
      (radialMatchedFreeTransportFunction z₀ R)
      (spectralGaugeRobin (radialShootingFreeExterior z₀ R) (deriv (radialShootingFreeExterior z₀) R)
        (spectralJetRobin
          (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R)
          (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R))))
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R)) ≠ 0)
    (hD : spectralSlowDeterminant ell (radialShootingB (profileMatchingParameter z₀))
      ((radialShootingR (profileMatchingParameter z₀))^2/4) ζ₀ ≠ 0) :
    let hR := (radialMatchedCore_radius_pos z₀).trans hLR
    ∀ᶠ i in atTop, ∀ v, F.compactPencil ell hR i
      (radialMatchedWeakOperator (s i) ell (z i) (hX i) (hm i) R hR (ζ i) (B i)) v=v → v=0 := by
  let hR := (radialMatchedCore_radius_pos z₀).trans hLR
  let hc := radialMatchedFreeMassFunction_continuous s hs z z₀ hz hX hm
  apply F.compactPencil_eventually_kernel_zero ell (radialMatchedCore_radius_pos z₀) hLR
    (fun i => radialMatchedWeakOperator (s i) ell (z i) (hX i) (hm i) R hR (ζ i) (B i))
    (radialMatchedLimitWeakOperator ell z₀ hc R hR ζ₀ B₀)
    (radialMatchedWeakOperator_parameter_tendsto ell s hs z z₀ hz hX hm R hR ζ ζ₀ hζ B B₀ hB)
  intro v hv
  by_contra hne
  exact hD (radialMatchedLimit_kernel_slowDeterminant_of_boundary ell z₀ hz₁ hz₀ hc R hLR
    F hmass ζ₀ hζ₀ v hne hdet B₀ hBoundary hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPhysicalExclusion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The checked singular pencil limit excludes actual classical eigenmodes,
with the physical outgoing Robin condition and actual profile coefficients. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedPhysical_eventually_zero
    (ell : ℕ) (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (hz₁ : z₀.val.1=0) (hz₀ : diskProfile (profileMatchingParameter z₀)=0)
    (R : ℝ) (hLR : radialShootingR (profileMatchingParameter z₀)<R)
    (F : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z₀)))
    (hmass : F.limitWeight.density=radialMatchedFreeMassFunction z₀)
    (hw : ∀ i, (F.weight i).density=radialMatchedMassFunction (s i) (z i))
    (hp : ∀ i, F.pressure i=fun r =>
      ‖radialMatchedProfile (s i) (z i) r‖^(2*(s i+radialInnerShootingThreshold)))
    (ha : ∀ i, F.scale i=radialShootingA (s i))
    (ζ : ℕ → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ atTop (𝓝 ζ₀))
    (hζ₀ : -(1/32 : ℝ)≤ζ₀.re)
    (M : ℕ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (B₀ : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : Tendsto (fun i => spectralFluxBoundary R (radialMatchedMassFunction (s i) (z i) R)
      (radialMatchedTransportFunction (s i) (z i) R)
      (spectralGaugeRobin (radialMatchedProfile (s i) (z i) R)
        (deriv (radialMatchedProfile (s i) (z i)) R) (M i))) atTop (𝓝 B₀))
    (hBoundary : B₀=spectralFluxBoundary R (radialMatchedFreeMassFunction z₀ R)
      (radialMatchedFreeTransportFunction z₀ R)
      (spectralGaugeRobin (radialShootingFreeExterior z₀ R) (deriv (radialShootingFreeExterior z₀) R)
        (spectralJetRobin
          (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R)
          (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R))))
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R)) ≠ 0)
    (hD : spectralSlowDeterminant ell (radialShootingB (profileMatchingParameter z₀))
      ((radialShootingR (profileMatchingParameter z₀))^2/4) ζ₀ ≠ 0) :
    ∀ᶠ i in atTop, ∀ f g : ℝ → ℂ, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      IsHarmonicRadialEigenpair (radialShootingA (s i))
        (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
        (radialMatchedProfile (s i) (z i)) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) (ζ i) f g →
      (deriv f R,deriv g R)=M i (f R,g R) →
      ∀ r ∈ Ioc 0 R, f r=0 ∧ g r=0 := by
  let hR := (radialMatchedCore_radius_pos z₀).trans hLR
  have hk := radialMatchedPencil_eventually_kernel_zero ell s hs z z₀ hz hX hm
    hz₁ hz₀ R hLR F hmass ζ ζ₀ hζ hζ₀ _ B₀ hB hBoundary hdet hD
  filter_upwards [hk] with i hi
  intro f g hf hg he hM
  have hn : ¬ ∃ r ∈ Ioc 0 R, f r ≠ 0 ∨ g r ≠ 0 := by
    intro hne
    obtain ⟨v,hv,hfix⟩ := radialMatchedPhysical_pencil (s i) ell i (z i) (hX i) (hm i)
      R _ hR F (hw i) (hp i) (ha i) (ζ i) f g hf hg he hne (M i) hM
    exact hv (hi v hfix)
  intro r hr
  constructor
  · by_contra h
    exact hn ⟨r,hr,Or.inl h⟩
  · by_contra h
    exact hn ⟨r,hr,Or.inr h⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCanonicalExclusion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Canonical columns and the actual penalty family instantiate every
coefficient and boundary limit in physical eigenmode exclusion. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatchedCanonical_exclusion_with_det_oai
    (ell : ℕ) (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (hz₁ : z₀.val.1=0) (hz₀ : diskProfile (profileMatchingParameter z₀)=0)
    (ζ : ℕ → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ atTop (𝓝 ζ₀))
    (hζ₀ : -(1/32 : ℝ)≤ζ₀.re)
    (hD : spectralSlowDeterminant ell (radialShootingB (profileMatchingParameter z₀))
      ((radialShootingR (profileMatchingParameter z₀))^2/4) ζ₀ ≠ 0) (R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ innerBoundaryRadius < R ∧ ∃ Y Z : ℕ → ℂ → ℝ → E₄,
      (∀ᶠ i in atTop,
        IsCanonicalHolomorphicColumn (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
          ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i))
          (s i+radialInnerShootingThreshold) (Real.log innerBoundaryRadius) (1,0) (Y i) ∧
        IsCanonicalHolomorphicColumn (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
          ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i))
          (s i+radialInnerShootingThreshold) (Real.log innerBoundaryRadius) (0,1) (Z i)) ∧
      let ν := fun i => radialShootingNu (s i+radialInnerShootingThreshold) (z i)
      let M := fun i => spectralJetRobin
        (spectralPhysicalPair (ν i-2*ζ i) (star (ν i)-2*ζ i) (Y i (ζ i)) R)
        (spectralPhysicalPair (ν i-2*ζ i) (star (ν i)-2*ζ i) (Z i (ζ i)) R)
      ∀ᶠ i in atTop, spectralValueDet
        (spectralPhysicalValueMap (spectralPhysicalPair (ν i-2*ζ i) (star (ν i)-2*ζ i) (Y i (ζ i)) R))
        (spectralPhysicalValueMap (spectralPhysicalPair (ν i-2*ζ i) (star (ν i)-2*ζ i) (Z i (ζ i)) R)) ≠ 0 ∧
        ∀ f g : ℝ → ℂ, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
        IsHarmonicRadialEigenpair (radialShootingA (s i))
          (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
          (radialMatchedProfile (s i) (z i)) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) (ζ i) f g →
        (deriv f R,deriv g R)=M i (f R,g R) →
        ∀ r ∈ Ioc 0 R, f r=0 ∧ g r=0 := by
  obtain ⟨R,hRR,hR,Y,Z,hYZ,hdet,hB,hactual⟩ := radialMatchedCanonicalBoundary_with_det s hs z z₀ hz hX hm
    ell ζ ζ₀ hζ hζ₀ (max R₀ (radialShootingR (profileMatchingParameter z₀)+1))
  have hLR : radialShootingR (profileMatchingParameter z₀)<R := by
    have h := (le_max_right R₀ (radialShootingR (profileMatchingParameter z₀)+1)).trans hRR
    linarith
  let ν := fun i => radialShootingNu (s i+radialInnerShootingThreshold) (z i)
  let M := fun i => spectralJetRobin
    (spectralPhysicalPair (ν i-2*ζ i) (star (ν i)-2*ζ i) (Y i (ζ i)) R)
    (spectralPhysicalPair (ν i-2*ζ i) (star (ν i)-2*ζ i) (Z i (ζ i)) R)
  let B₀ := spectralFluxBoundary R (radialMatchedFreeMassFunction z₀ R)
    (radialMatchedFreeTransportFunction z₀ R)
    (spectralGaugeRobin (radialShootingFreeExterior z₀ R) (deriv (radialShootingFreeExterior z₀) R)
      (spectralJetRobin
        (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R)
        (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z₀)) ζ₀ R)))
  change Tendsto (fun i => spectralFluxBoundary R (radialMatchedMassFunction (s i) (z i) R)
    (radialMatchedTransportFunction (s i) (z i) R)
    (spectralGaugeRobin (radialMatchedProfile (s i) (z i) R)
      (deriv (radialMatchedProfile (s i) (z i)) R) (M i))) atTop (𝓝 B₀) at hB
  obtain ⟨N,F,hw,hmass,hp,ha,_⟩ := radialMatched_penaltyFamily s hs z z₀ hz hX hm R hR.le
  let t := fun i => s (i+N)
  let y := fun i => z (i+N)
  have ht : StrictMono t := fun i j hij => hs (Nat.add_lt_add_right hij N)
  have hshift : Tendsto (fun i : ℕ => i+N) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  have hy : Tendsto y atTop (𝓝 z₀) := hz.comp hshift
  have hXt (i : ℕ) : HasRadialExterior (radialShootingNu (t i+radialInnerShootingThreshold) (y i))
      (t i+radialInnerShootingThreshold) (radialShootingM (y i)) (Real.log innerBoundaryRadius) := hX (i+N)
  have hmt (i : ℕ) : radialMatchingMap (t i) (y i)=0 := hm (i+N)
  have he := radialMatchedPhysical_eventually_zero ell t ht y z₀ hy hXt hmt hz₁ hz₀
    R hLR F hmass hw hp ha (fun i => ζ (i+N)) ζ₀ (hζ.comp hshift) hζ₀
    (fun i => M (i+N)) B₀ (hB.comp hshift) rfl hdet hD
  refine ⟨R,(le_max_left _ _).trans hRR,hR,Y,Z,hYZ,?_⟩
  dsimp only
  rw [← map_add_atTop_eq_nat N]
  exact (hshift.eventually hactual).and he

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedCanonical_exclusion_with_det_oai := @OAI.DefocusingNLS.radialMatchedCanonical_exclusion_with_det_oai
