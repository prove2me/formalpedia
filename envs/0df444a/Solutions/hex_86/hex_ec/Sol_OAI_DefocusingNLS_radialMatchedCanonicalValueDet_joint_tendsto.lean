-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedCanonicalValueDet_joint_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:53.297166+00:00
-- url     : https://prove2.me/submissions/2406f216-271d-4d5f-8dd0-06c937ecf840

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
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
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
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSequenceExtension
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend an indexed family without changing its values on increasing powers. -/

open Filter Topology
namespace DefocusingNLS

theorem radialIndexedExtension_apply {E : Type*} (s : ℕ → ℕ) (hs : StrictMono s)
    (v w : ℕ → E) (i : ℕ) : radialIndexedExtension s v w (s i)=v i := by
  classical
  rw [radialIndexedExtension,dite_eq_left (show ∃ k, s k=s i from ⟨i,rfl⟩)]
  congr 1
  exact hs.injective (Classical.choose_spec (show ∃ k, s k=s i from ⟨i,rfl⟩))

theorem radialIndexedExtension_constant_tendsto {E : Type*} [TopologicalSpace E]
    (s : ℕ → ℕ) (hs : StrictMono s) (v : ℕ → E) (w : E)
    (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (radialIndexedExtension s v (fun _ => w)) atTop (𝓝 w) := by
  classical
  intro U hU
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hv.eventually hU)
  apply eventually_atTop.mpr
  refine ⟨s K,fun n hn => ?_⟩
  by_cases he : ∃ i, s i=n
  · rw [radialIndexedExtension,dite_eq_left he]
    exact hK _ (hs.le_iff_le.mp (by rw [Classical.choose_spec he]; exact hn))
  · simpa only [radialIndexedExtension,dite_eq_right he] using mem_of_mem_nhds hU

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorUniformRemainder
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed sufficiently high expansion order gives a uniformly bounded
weighted remainder for the canonical profiles along the singular limit. -/

open Polynomial Set Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorCanonical_uniform_remainder
    (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (j : ℕ) (hj : radialExteriorMatrixBound ν₀ < 2*(j : ℝ)) :
    ∃ T C : ℝ, 0 ≤ T ∧ L ≤ T ∧ 0 ≤ C ∧
      ∃ v : ℕ → ℝ →ᵇ ℂ × ℂ, ∃ w : ℝ →ᵇ ℂ × ℂ,
        Tendsto v atTop (𝓝 w) ∧ (∀ n, ‖v n‖ ≤ C) ∧
        ∀ᶠ n in atTop, ∀ t, T ≤ t →
          ‖(radialExteriorCanonical (ν n) n (m n) L t).1‖ ≤ ‖m₀‖+δ ∧
          ‖radialExteriorPolynomialFunction (radialExteriorExpansion (ν n) n (m n) j) t‖ ≤ ‖m₀‖+δ ∧
          radialExteriorCanonical (ν n) n (m n) L t=
            radialPolynomialJet (radialExteriorExpansion (ν n) n (m n) j) t+
              radialExteriorUnweight (2*(j : ℝ)) (v n) t := by
  let κ : ℝ := 2*(j : ℝ)
  have hκ0 : 0 < κ := (radialExteriorMatrixBound_pos ν₀).trans hj
  have hm01 : ‖m₀‖ < 1 := by linarith
  have hB : Tendsto (fun n => radialExteriorMatrixBound (ν n)) atTop
      (𝓝 (radialExteriorMatrixBound ν₀)) := by
    have hc : Continuous radialExteriorMatrixBound := by unfold radialExteriorMatrixBound; fun_prop
    exact hc.continuousAt.tendsto.comp hν
  have hmargin : ∀ᶠ n in atTop, radialExteriorMatrixBound (ν n)+
      radialExteriorCutoffRate n m₀ δ < κ := by
    have hh := hB.add (radialExteriorCutoffRate_tendsto m₀ δ hδ.le hsmall)
    rw [add_zero] at hh
    exact hh.eventually (gt_mem_nhds hj)
  let P := fun n => radialExteriorExpansion (ν n) n (m n) j
  let Q := radialFreeExpansion ν₀ m₀ j
  obtain ⟨T,hT,R,R₀,hR,_hR₀,hr⟩ :=
    exists_radialExterior_bounded_residual_family ν m ν₀ m₀ hν hm hm01 j
  let f : ℕ → ℝ → ℂ := fun n => boundedRadialPolynomialAfter T (P n)
  let r := fun n => boundedRadialResidualAfter T (R n)
  obtain ⟨v,w,hvw,_,_,hv⟩ := exists_radialExterior_convergent_corrections κ ν ν₀ m₀ δ hν
    hδ.le hsmall hj f (fun n => (boundedRadialPolynomialAfter T (P n)).continuous) r (boundedRadialResidualAfter T R₀) hr
  let Z := fun n t => radialPolynomialJet (P n) t+radialExteriorUnweight κ (v n) t
  let Z₀ := fun t => radialPolynomialJet Q t+radialExteriorUnweight κ w t
  have hZ : TendstoUniformlyOn Z Z₀ atTop (Ici (0 : ℝ)) :=
    radialExterior_corrected_jet_uniform_limit κ hκ0.le ν m ν₀ m₀ hν hm hm01 j v w hvw
  have hZ₀lim : Tendsto Z₀ atTop (𝓝 (m₀,0)) := by
    simpa only [Q,radialFreeExpansion_constant] using
      radialExterior_corrected_jet_tendsto κ hκ0 Q w
  have hP : TendstoUniformlyOn (fun n => radialPolynomialJet (P n)) (radialPolynomialJet Q)
      atTop (Ici (0 : ℝ)) := radialPolynomialJet_uniform_limit P Q j
    (Eventually.of_forall (fun _ => radialExteriorExpansion_degree _ _ _ _))
    (radialFreeExpansion_degree _ _ _) (fun k _ =>
      radialExteriorExpansion_coefficient_limit ν m ν₀ m₀ hν hm hm01 j k)
  have hQlim : Tendsto (radialPolynomialJet Q) atTop (𝓝 (m₀,0)) := by
    simpa only [Q,radialFreeExpansion_constant] using radialPolynomialJet_tendsto Q
  obtain ⟨SP,_,hSP⟩ := radial_uniform_tail_near_limit (fun n => radialPolynomialJet (P n))
    (radialPolynomialJet Q) (m₀,0) δ hδ hP hQlim
  obtain ⟨SF,_,hSF⟩ := radial_uniform_tail_near_limit Z Z₀ (m₀,0) δ hδ hZ hZ₀lim
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto v hvw).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg (v 0)).trans (hC _ (mem_range_self 0))
  let S := max L (max T (max SP SF))
  have hSL : L ≤ S := le_max_left _ _
  have hST : T ≤ S := (le_max_left T _).trans (le_max_right L _)
  have hSSP : SP ≤ S := (le_max_left SP SF).trans
    ((le_max_right T _).trans (le_max_right L _))
  have hSSF : SF ≤ S := (le_max_right SP SF).trans
    ((le_max_right T _).trans (le_max_right L _))
  refine ⟨S,C,hT.trans hST,hSL,hC0,v,w,hvw,(fun n => hC _ (mem_range_self n)),?_⟩
  have hmB : ∀ᶠ n in atTop, ‖m n‖ ≤ ‖m₀‖+2*δ :=
    (hm.norm.eventually (gt_mem_nhds (by linarith : ‖m₀‖ < ‖m₀‖+2*δ))).mono
      (fun _ h => h.le)
  filter_upwards [hX,hv,hSP,hSF,hmargin,hmB] with n hXn hvn hpn hfn hmn hmb t ht
  have hcZ : Continuous (Z n) := continuous_radialExterior_polynomialCorrection _ _ _
  have hdZ : ∀ t, S ≤ t → HasDerivAt (Z n) (radialExteriorODEField (ν n) n t (Z n t)) t := by
    intro t ht
    have hpn' : ‖radialExteriorPolynomialFunction (P n) t-m₀‖ ≤ δ :=
      ((norm_fst_le (radialPolynomialJet (P n) t-(m₀,0))).trans_lt
        (hpn t (hSSP.trans ht))).le
    have hfn' : ‖(Z n t).1-m₀‖ ≤ δ :=
      ((norm_fst_le (Z n t-(m₀,0))).trans_lt (hfn t (hSSF.trans ht))).le
    have hd := radialExterior_tail_cutoff_removal (ν n) m₀ n j δ T (P n) (R n)
      (hR n) (v n) t (hST.trans ht) hpn' hfn' (hvn.2.2 t)
    exact hd.1.prodMk hd.2
  have hexp : HasRadialOutgoingExpansion (ν n) n (m n) (Z n) := by
    refine ⟨j,v n,S,?_,fun _ _ => rfl⟩
    have hrate : (2*(n : ℝ)+1)*‖m n‖^(2*n) ≤ radialExteriorCutoffRate n m₀ δ := by
      unfold radialExteriorCutoffRate
      have hb : 0 ≤ (2*(n : ℝ)+1)*(‖m₀‖+2*δ)^(2*n) := by positivity
      calc
        (2*(n : ℝ)+1)*‖m n‖^(2*n) ≤ (2*(n : ℝ)+1)*(‖m₀‖+2*δ)^(2*n) := by gcongr
        _ ≤ _ := by nlinarith
    exact (add_le_add le_rfl hrate).trans_lt hmn
  obtain ⟨hc,he,hd⟩ := radialExteriorCanonical_spec hXn
  have heq := radialExterior_outgoing_unique (ν n) n (m n) S _ (Z n) hc hcZ
    (fun t ht => (hd t (hSL.trans ht)).2) hdZ he hexp t ht
  refine ⟨?_,?_,heq⟩
  · rw [heq]
    have hb := (norm_fst_le (Z n t-(m₀,0))).trans_lt (hfn t (hSSF.trans ht))
    change ‖(Z n t).1-m₀‖ < δ at hb
    calc
      ‖(Z n t).1‖ ≤ ‖(Z n t).1-m₀‖+‖m₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((Z n t).1-m₀) m₀
      _ ≤ ‖m₀‖+δ := by linarith
  · have hb := (norm_fst_le (radialPolynomialJet (P n) t-(m₀,0))).trans_lt
      (hpn t (hSSP.trans ht))
    change ‖radialExteriorPolynomialFunction (P n) t-m₀‖ < δ at hb
    calc
      ‖radialExteriorPolynomialFunction (P n) t‖ ≤
          ‖radialExteriorPolynomialFunction (P n) t-m₀‖+‖m₀‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (radialExteriorPolynomialFunction (P n) t-m₀) m₀
      _ ≤ ‖m₀‖+δ := by linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorBoundedRemainder
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coefficient functions and weighted remainders for the actual
canonical profile, with one common subunit bound. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorCanonical_bounded_remainder
    (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (j : ℕ) (hj : radialExteriorMatrixBound ν₀ < 2*(j : ℝ)) :
    ∃ T ρ C : ℝ, 0 ≤ T ∧ L ≤ T ∧ 0 < ρ ∧ ρ < 1 ∧ 0 ≤ C ∧
      ∃ q e : ℕ → ℝ →ᵇ ℂ,
        (∀ n, ‖e n‖ ≤ C) ∧ (∀ n t, ‖q n t‖ ≤ ρ) ∧
        ∀ᶠ n in atTop, ∀ t, T ≤ t →
          q n t=(radialExteriorCanonical (ν n) n (m n) L t).1 ∧
          ‖radialExteriorPolynomialFunction (radialExteriorExpansion (ν n) n (m n) j) t‖ ≤ ρ ∧
          q n t-radialExteriorPolynomialFunction (radialExteriorExpansion (ν n) n (m n) j) t=
            (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e n t := by
  classical
  obtain ⟨T,C,hT,hLT,hC,v,w,_hvw,hv,hdata⟩ :=
    radialExteriorCanonical_uniform_remainder ν m ν₀ m₀ hν hm δ L hδ hsmall hX j hj
  let ρ := ‖m₀‖+δ
  have hρ : 0 < ρ := by dsimp [ρ] <;> positivity
  have hρ1 : ρ < 1 := by dsimp [ρ] <;> linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hX.and hdata)
  let e : ℕ → ℝ →ᵇ ℂ := fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (v n t).1) (v n).continuous.fst C
      (fun t => (norm_fst_le _).trans (((v n).norm_coe_le_norm t).trans (hv n)))
  let q : ℕ → ℝ →ᵇ ℂ := fun n => if hn : N ≤ n then
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => (radialExteriorCanonical (ν n) n (m n) L (max T t)).1)
      (((radialExteriorCanonical_spec (hN n hn).1).1.fst).comp (continuous_const.max continuous_id))
      ρ (fun t => ((hN n hn).2 (max T t) (le_max_left _ _)).1)
    else 0
  have he (n : ℕ) : ‖e n‖ ≤ C := by
    apply (BoundedContinuousFunction.norm_le hC).mpr
    intro t
    exact (norm_fst_le _).trans (((v n).norm_coe_le_norm t).trans (hv n))
  have hq (n : ℕ) (t : ℝ) : ‖q n t‖ ≤ ρ := by
    by_cases hn : N ≤ n
    · change ‖(if hn : N ≤ n then _ else (0 : ℝ →ᵇ ℂ)) t‖ ≤ _
      rw [dite_eq_left hn]
      exact ((hN n hn).2 (max T t) (le_max_left _ _)).1
    · simp only [q,dite_eq_right hn]
      change ‖(0 : ℂ)‖ ≤ ρ
      simpa only [norm_zero] using hρ.le
  refine ⟨T,ρ,C,hT,hLT,hρ,hρ1,hC,q,e,he,hq,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  have hqt : q n t=(radialExteriorCanonical (ν n) n (m n) L t).1 := by
    dsimp only [q]
    rw [dite_eq_left hn]
    change (radialExteriorCanonical (ν n) n (m n) L (max T t)).1=_
    rw [max_eq_right ht]
  refine ⟨hqt,((hN n hn).2 t ht).2.1,?_⟩
  rw [hqt]
  have hh := congrArg Prod.fst (((hN n hn).2 t ht).2.2)
  rw [hh]
  simp only [radialPolynomialJet,Prod.fst_add,radialExteriorUnweight,
    Prod.smul_fst,Complex.real_smul,add_sub_cancel_left]
  rfl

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

theorem circularTail_difference (κ : ℝ) (hκ : 0 < κ) (g h : CircularTailSpace) :
    ‖circularTail κ hκ g-circularTail κ hκ h‖ ≤ ‖g-h‖/κ := by
  change max ‖boundedRadialExteriorTail κ hκ g.1-boundedRadialExteriorTail κ hκ h.1‖
    ‖star (boundedRadialExteriorTail κ hκ (star g.2))-
      star (boundedRadialExteriorTail κ hκ (star h.2))‖ ≤ _
  apply max_le
  · exact (boundedRadialExteriorTail_difference κ hκ g.1 h.1).trans
      (div_le_div_of_nonneg_right (norm_fst_le (g-h)) hκ.le)
  · rw [← star_sub,norm_star]
    have hh := boundedRadialExteriorTail_difference κ hκ (star g.2) (star h.2)
    rw [← star_sub,norm_star] at hh
    exact hh.trans (div_le_div_of_nonneg_right (norm_snd_le (g-h)) hκ.le)

theorem circularTailEvaluation_sub (v w : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (v-w) t=circularTailEvaluation v t-circularTailEvaluation w t := rfl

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coupled source fields for the two circular tail equations. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem boundedCircularSource_evaluation (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (boundedCircularSource L C hL N hN hN0 hLip v) t=
      N t (circularTailEvaluation v t) := rfl

theorem boundedCircularSource_norm (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) : ‖boundedCircularSource L C hL N hN hN0 hLip v‖ ≤ L*‖v‖+C := by
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro t
    exact (norm_fst_le _).trans (circularSource_bound L C hL N hN0 hLip v t)
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro t
    exact (norm_snd_le _).trans (circularSource_bound L C hL N hN0 hLip v t)

theorem boundedCircularSource_difference (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (u v : CircularTailSpace) :
    ‖boundedCircularSource L C hL N hN hN0 hLip u-
      boundedCircularSource L C hL N hN hN0 hLip v‖ ≤ L*‖u-v‖ := by
  have hb (t : ℝ) : ‖N t (circularTailEvaluation u t)-N t (circularTailEvaluation v t)‖ ≤ L*‖u-v‖ := by
    apply (hLip t _ _).trans
    apply mul_le_mul_of_nonneg_left _ hL
    rw [← circularTailEvaluation_sub]
    exact circularTailEvaluation_norm (u-v) t
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro t
    exact (norm_fst_le (N t (circularTailEvaluation u t)-N t (circularTailEvaluation v t))).trans (hb t)
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro t
    exact (norm_snd_le (N t (circularTailEvaluation u t)-N t (circularTailEvaluation v t))).trans (hb t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularPicard
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coupled circular tail equation has a unique bounded weighted solution. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPicard_difference (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (u v : CircularTailSpace) :
    ‖circularPicard κ L C hκ hL N hN hN0 hLip u-
      circularPicard κ L C hκ hL N hN hN0 hLip v‖ ≤ (L/κ)*‖u-v‖ := by
  calc
    _ ≤ ‖boundedCircularSource L C hL N hN hN0 hLip u-
        boundedCircularSource L C hL N hN hN0 hLip v‖/κ := circularTail_difference κ hκ _ _
    _ ≤ (L*‖u-v‖)/κ := div_le_div_of_nonneg_right
      (boundedCircularSource_difference L C hL N hN hN0 hLip u v) hκ.le
    _ = _ := by ring

theorem circularPicard_contracting (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L) (hLκ : L < κ)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ContractingWith ⟨L/κ,div_nonneg hL hκ.le⟩ (circularPicard κ L C hκ hL N hN hN0 hLip) := by
  refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
  · change L/κ < 1
    exact (div_lt_one hκ).mpr hLκ
  · intro u v
    rw [dist_eq_norm,dist_eq_norm]
    exact circularPicard_difference κ L C hκ hL N hN hN0 hLip u v

theorem existsUnique_circularTail (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L) (hLκ : L < κ)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ∃! v : CircularTailSpace, circularPicard κ L C hκ hL N hN hN0 hLip v=v := by
  let P := circularPicard κ L C hκ hL N hN hN0 hLip
  have hP := circularPicard_contracting κ L C hκ hL hLκ N hN hN0 hLip
  exact ⟨hP.fixedPoint P,hP.fixedPoint_isFixedPt,fun _ hv => hP.fixedPoint_unique hv⟩

theorem circularTail_fixedPoint_bound (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hLκ : L < κ) (hC : 0 ≤ C)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) (hv : circularPicard κ L C hκ hL N hN hN0 hLip v=v) :
    ‖v‖ ≤ C/(κ-L) := by
  have hb := circularTail_norm κ hκ (boundedCircularSource L C hL N hN hN0 hLip v)
  change ‖circularPicard κ L C hκ hL N hN hN0 hLip v‖ ≤ _ at hb
  rw [hv] at hb
  have hsource := boundedCircularSource_norm L C hL hC N hN hN0 hLip v
  have hh : κ*‖v‖ ≤ L*‖v‖+C := by
    have hh := (le_div_iff₀ hκ).mp (hb.trans (div_le_div_of_nonneg_right hsource hκ.le))
    nlinarith
  apply (le_div_iff₀ (sub_pos.mpr hLκ)).mpr
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularExistence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bounded weighted solution of the coupled circular differential equation. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_circular_weighted_ODE (κ L C : ℝ) (hκ : 0 < κ)
    (hL : 0 ≤ L) (hLκ : L < κ) (hC : 0 ≤ C)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ∃ v : CircularTailSpace, ‖v‖ ≤ C/(κ-L) ∧
      circularPicard κ L C hκ hL N hN hN0 hLip v=v ∧
      ∀ t, HasDerivAt (circularTailEvaluation v)
        (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
          N t (circularTailEvaluation v t)) t := by
  obtain ⟨v,hv,_⟩ := existsUnique_circularTail κ L C hκ hL hLκ N hN hN0 hLip
  refine ⟨v,circularTail_fixedPoint_bound κ L C hκ hL hLκ hC N hN hN0 hLip v hv,hv,?_⟩
  intro t
  have hd := circularTail_hasDerivAt κ hκ (boundedCircularSource L C hL N hN hN0 hLip v) t
  change circularTail κ hκ (boundedCircularSource L C hL N hN hN0 hLip v)=v at hv
  rw [hv] at hd
  have hs := boundedCircularSource_evaluation L C hL N hN hN0 hLip v t
  apply hd.congr_deriv
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    circularTailEvaluation,circularLeadingField]
  · exact congrArg (fun y : ℂ × ℂ =>
      κ • v.1 t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.1 t).2)+y) (congrArg Prod.fst hs)
  · exact congrArg (fun y : ℂ × ℂ =>
      κ • v.2 t+(0,Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.2 t).2)+y) (congrArg Prod.snd hs)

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

theorem spectralOutgoingPolynomial_residual_factor (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    ∃ R : ℂ[X] × ℂ[X], ∀ t : ℝ,
      radialExteriorPolynomialFunction
        (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).1 t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*radialExteriorPolynomialFunction R.1 t ∧
      radialExteriorPolynomialFunction
        (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).2 t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*radialExteriorPolynomialFunction R.2 t := by
  obtain ⟨hp,hm⟩ := spectralOutgoingPolynomial_residual νp νm η m P c j
  obtain ⟨Rp,hRp⟩ := hp
  obtain ⟨Rm,hRm⟩ := hm
  refine ⟨(Rp,Rm),?_⟩
  intro t
  constructor
  · simp only [radialExteriorPolynomialFunction,hRp,eval_mul,eval_pow,eval_X]
    congr 1
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring
  · simp only [radialExteriorPolynomialFunction,hRm,eval_mul,eval_pow,eval_X]
    congr 1
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted correction for the actual coupled circular coefficient field. -/

namespace DefocusingNLS

theorem exists_circular_correction (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M κ : ℝ) (q : ℝ → ℂ) (hq : Continuous q) (hqM : ∀ t, ‖q t‖ ≤ M)
    (hκ : circularFieldBound νp νm η m M < κ) (r : CircularTailSpace) :
    ∃ v : CircularTailSpace,
      ‖v‖ ≤ ‖r‖/(κ-circularFieldBound νp νm η m M) ∧
      ∀ t, HasDerivAt (circularTailEvaluation v)
        (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
          circularBoundedField νp νm η m (q t) (circularTailEvaluation v t)+
          circularTailEvaluation r t) t := by
  let L := circularFieldBound νp νm η m M
  let N := fun t z => circularBoundedField νp νm η m (q t) z+circularTailEvaluation r t
  have hL : 0 ≤ L := circularFieldBound_nonneg νp νm η m M
  have hκ0 : 0 < κ := lt_of_le_of_lt hL hκ
  have hN : Continuous (Function.uncurry N) := by
    exact ((circularBoundedField_continuous νp νm η m).comp
      ((hq.comp continuous_fst).prodMk continuous_snd)).add
      ((circularTailEvaluation_continuous r).comp continuous_fst)
  have hN0 : ∀ t, ‖N t 0‖ ≤ ‖r‖ := by
    intro t
    dsimp [N]
    rw [circularBoundedField_zero,zero_add]
    exact circularTailEvaluation_norm r t
  have hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖ := by
    intro t z w
    simpa only [N,add_sub_add_right_eq_sub] using
      circularBoundedField_difference νp νm η m hm M (q t) (hqM t) z w
  obtain ⟨v,hv,_,hd⟩ := exists_circular_weighted_ODE κ L ‖r‖ hκ0 hL hκ (norm_nonneg r)
    N hN hN0 hLip
  refine ⟨v,hv,?_⟩
  intro t
  simpa only [N,add_assoc] using hd t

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

theorem exists_circularPolynomial_solution (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (M κ T : ℝ) (q : ℝ → ℂ)
    (hq : Continuous q) (hqM : ∀ t, ‖q t‖ ≤ M)
    (hκ : circularFieldBound νp νm η m M < κ) (r : CircularTailSpace)
    (hr : ∀ t, T ≤ t → Real.exp (-κ*t) • circularTailEvaluation r t=
      (circularBoundedField νp νm η m (q t) (circularPolynomialJet U t)-
       circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
         (circularPolynomialJet U t))-
        circularPolynomialResidualJet νp νm η m P U t) :
    ∃ v : CircularTailSpace,
      ‖v‖ ≤ ‖r‖/(κ-circularFieldBound νp νm η m M) ∧
      ∀ t, T ≤ t →
      HasDerivAt (fun s => circularPolynomialJet U s+circularUnweight κ v s)
        (circularLeadingField t (circularPolynomialJet U t+circularUnweight κ v t)+
          circularBoundedField νp νm η m (q t)
            (circularPolynomialJet U t+circularUnweight κ v t)) t := by
  obtain ⟨v,hv,hd⟩ := exists_circular_correction νp νm η m hm M κ q hq hqM hκ r
  refine ⟨v,hv,?_⟩
  intro t ht
  apply circularPolynomial_corrected νp νm η m P U (circularUnweight κ v) (q t) t
  simpa only [hr t ht,add_sub_assoc] using
    circularUnweight_hasDerivAt κ t νp νm η m (q t) v (circularTailEvaluation r t) (hd t)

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

theorem circularBoundedField_coefficient_lipschitz (m : ℕ) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ νp νm η q p : ℂ, ‖q‖ ≤ M → ‖p‖ ≤ M → ∀ z : E₄,
      ‖circularBoundedField νp νm η m q z-circularBoundedField νp νm η m p z‖ ≤
        K*‖q-p‖*‖z‖ := by
  obtain ⟨K,hK,hLip⟩ := spectralCoefficient_lipschitz m M
  refine ⟨2*K,by positivity,?_⟩
  intro νp νm η q p hq hp z
  let A := spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p
  let B := spectralCrossCoefficient m q-spectralCrossCoefficient m p
  have hAB : ‖(A,B)‖ ≤ K*‖q-p‖ := hLip q p hq hp
  have hA : ‖A‖ ≤ K*‖q-p‖ := (norm_fst_le (A,B)).trans hAB
  have hB : ‖B‖ ≤ K*‖q-p‖ := (norm_snd_le (A,B)).trans hAB
  rw [circularBoundedField_coefficient_difference]
  calc
    _ ≤ (‖A‖+‖B‖)*‖z‖ := circularCoefficientAction_norm A B z
    _ ≤ (2*K*‖q-p‖)*‖z‖ := by gcongr; nlinarith
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularForcing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded normalized forcing from the actual profile expansion error. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_circularBounded (F : ℝ → E₄) (hF : Continuous F)
    (M : ℝ) (hFM : ∀ t, ‖F t‖ ≤ M) :
    ∃ r : CircularTailSpace, ∀ t, circularTailEvaluation r t=F t := by
  let r₁ : ℝ →ᵇ ℂ × ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (F t).1) hF.fst M (fun t => (norm_fst_le (F t)).trans (hFM t))
  let r₂ : ℝ →ᵇ ℂ × ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (F t).2) hF.snd M (fun t => (norm_snd_le (F t)).trans (hFM t))
  exact ⟨(r₁,r₂),fun _ => rfl⟩

theorem exists_circular_weighted_coefficient_error (νp νm η : ℂ) (m : ℕ)
    (M κ : ℝ) (q p : ℝ → ℂ) (hq : Continuous q) (hp : Continuous p)
    (hqM : ∀ t, ‖q t‖ ≤ M) (hpM : ∀ t, ‖p t‖ ≤ M)
    (e : ℝ →ᵇ ℂ) (Z : CircularTailSpace)
    (hqe : ∀ t, 0 ≤ t → q t-p t=(Real.exp (-κ*t) : ℂ)*e t) :
    ∃ r : CircularTailSpace, ∀ t, 0 ≤ t →
      circularTailEvaluation r t=Real.exp (κ*t) •
        (circularBoundedField νp νm η m (q t) (circularTailEvaluation Z t)-
         circularBoundedField νp νm η m (p t) (circularTailEvaluation Z t)) := by
  obtain ⟨K,hK,hLip⟩ := circularBoundedField_coefficient_lipschitz m M
  let F : ℝ → E₄ := fun t => Real.exp (κ*max t 0) •
    (circularBoundedField νp νm η m (q (max t 0)) (circularTailEvaluation Z (max t 0))-
     circularBoundedField νp νm η m (p (max t 0)) (circularTailEvaluation Z (max t 0)))
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have hZ := (circularTailEvaluation_continuous Z).comp hmax
  have hexp : Continuous (fun t : ℝ => Real.exp (κ*max t 0)) := by fun_prop
  have hF : Continuous F :=
    hexp.smul
      (((circularBoundedField_continuous νp νm η m).comp ((hq.comp hmax).prodMk hZ)).sub
       ((circularBoundedField_continuous νp νm η m).comp ((hp.comp hmax).prodMk hZ)))
  have hbound : ∀ t, ‖F t‖ ≤ K*‖e‖*‖Z‖ := by
    intro t
    let s := max t 0
    have hs : 0 ≤ s := le_max_right t 0
    have he : Real.exp (κ*s)*Real.exp (-κ*s)=1 := by
      rw [← Real.exp_add]
      simp
    have hdiff : ‖q s-p s‖ ≤ Real.exp (-κ*s)*‖e‖ := by
      rw [hqe s hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (e.norm_coe_le_norm s) (Real.exp_nonneg _)
    change ‖Real.exp (κ*s) • (_ : E₄)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (κ*s)*(K*‖q s-p s‖*‖circularTailEvaluation Z s‖) :=
        mul_le_mul_of_nonneg_left (hLip νp νm η (q s) (p s) (hqM s) (hpM s) _)
          (Real.exp_nonneg _)
      _ ≤ Real.exp (κ*s)*(K*(Real.exp (-κ*s)*‖e‖)*‖Z‖) := by
        gcongr
        exact circularTailEvaluation_norm Z s
      _ = K*‖e‖*‖Z‖ := by
        calc
          _ = (Real.exp (κ*s)*Real.exp (-κ*s))*(K*‖e‖*‖Z‖) := by ring
          _ = _ := by rw [he,one_mul]
  obtain ⟨r,hr⟩ := exists_circularBounded F hF (K*‖e‖*‖Z‖) hbound
  refine ⟨r,?_⟩
  intro t ht
  simpa only [F,max_eq_left ht] using hr t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem exists_circular_normalized_residual (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    ∃ r : CircularTailSpace, ∀ t, 0 ≤ t →
      Real.exp (-(2*(j : ℝ))*t) • circularTailEvaluation r t=
        -circularPolynomialResidualJet νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j) t := by
  obtain ⟨R,hR⟩ := spectralOutgoingPolynomial_residual_factor νp νm η m P c j
  refine ⟨(boundedRadialResidual R.1,boundedRadialResidual R.2),?_⟩
  intro t ht
  simp only [circularTailEvaluation,boundedRadialResidual_apply,
    boundedRadialPolynomial_nonneg _ t ht,circularPolynomialResidualJet,
    Prod.smul_mk,Prod.neg_mk,smul_zero,neg_zero,Complex.real_smul,
    mul_neg,(hR t).1,(hR t).2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingExistence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact normalized slow columns for a profile with the required finite expansion. -/

open Filter
open scoped BoundedContinuousFunction
open Polynomial
namespace DefocusingNLS

theorem exists_circular_outgoing_expansion (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (M : ℝ) (q : ℝ → ℂ)
    (hq : Continuous q) (hqM : ∀ t, ‖q t‖ ≤ M)
    (hj : circularFieldBound νp νm η m M < 2*(j : ℝ)) (e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t-radialExteriorPolynomialFunction P t=
      (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t) :
    ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      HasDerivAt (fun s => circularPolynomialJet
        (spectralOutgoingPolynomial νp νm η m P c j) s+circularUnweight (2*(j : ℝ)) v s)
        (circularLeadingField t (circularPolynomialJet
          (spectralOutgoingPolynomial νp νm η m P c j) t+circularUnweight (2*(j : ℝ)) v t)+
          circularBoundedField νp νm η m (q t) (circularPolynomialJet
            (spectralOutgoingPolynomial νp νm η m P c j) t+circularUnweight (2*(j : ℝ)) v t)) t := by
  let U := spectralOutgoingPolynomial νp νm η m P c j
  let Z := boundedCircularPolynomialJet U
  let p := boundedRadialPolynomial P
  have hpM : ∀ t, ‖p t‖ ≤ max M ‖p‖ :=
    fun t => (p.norm_coe_le_norm t).trans (le_max_right _ _)
  have hqM' : ∀ t, ‖q t‖ ≤ max M ‖p‖ :=
    fun t => (hqM t).trans (le_max_left _ _)
  obtain ⟨rE,hrE⟩ := exists_circular_weighted_coefficient_error νp νm η m
    (max M ‖p‖) (2*(j : ℝ)) q p hq p.continuous hqM' hpM e Z (by
      intro t ht
      simpa only [p,boundedRadialPolynomial_nonneg P t ht] using hqe t ht)
  obtain ⟨rR,hrR⟩ := exists_circular_normalized_residual νp νm η m P c j
  have hr : ∀ t, 0 ≤ t →
      Real.exp (-(2*(j : ℝ))*t) • circularTailEvaluation (rE+rR) t=
        (circularBoundedField νp νm η m (q t) (circularPolynomialJet U t)-
          circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
            (circularPolynomialJet U t))-circularPolynomialResidualJet νp νm η m P U t := by
    intro t ht
    have he : Real.exp (-(2*(j : ℝ))*t)*Real.exp ((2*(j : ℝ))*t)=1 := by
      rw [← Real.exp_add]
      simp
    have hadd : circularTailEvaluation (rE+rR) t=
        circularTailEvaluation rE t+circularTailEvaluation rR t := rfl
    rw [hadd,smul_add,hrE t ht,smul_smul,he,one_smul,hrR t ht]
    rw [show circularTailEvaluation Z t=circularPolynomialJet U t from
      boundedCircularPolynomialJet_eq U t ht]
    rw [show p t=radialExteriorPolynomialFunction P t from
      boundedRadialPolynomial_nonneg P t ht]
    rfl
  obtain ⟨v,_,hv⟩ := exists_circularPolynomial_solution νp νm η m hm P U M
    (2*(j : ℝ)) 0 q hq hqM hj (rE+rR) hr
  exact ⟨v,hv⟩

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSubunitCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform decay of the actual two spectral potential coefficients on the
exterior subunit annulus. The polynomial factor in the power is retained. -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate

theorem spectralSubunitCoefficient_decay (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ => (2*(n : ℝ)+1)*ρ^(2*n)) atTop (𝓝 0) := by
  have hq : ρ^2 < 1 := pow_lt_one₀ hρ hρ1 (by decide : 2 ≠ 0)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hq
  have hn := tendsto_self_mul_const_pow_of_lt_one (sq_nonneg ρ) hq
  convert (hn.const_mul 2).add hp using 1
  · funext n
    rw [pow_mul]
    ring
  · norm_num

theorem spectralCoefficient_norm_sum (m : ℕ) (hm : 1 ≤ m) (q : ℂ) :
    ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖=
      (2*(m : ℝ)+1)*‖q‖^(2*m) := by
  rw [spectralDiagonalCoefficient_norm,spectralCrossCoefficient_norm m hm]
  ring

theorem spectralCoefficient_subunit_bound (m : ℕ) (hm : 1 ≤ m) (q : ℂ)
    (ρ : ℝ) (hq : ‖q‖ ≤ ρ) :
    ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖ ≤
      (2*(m : ℝ)+1)*ρ^(2*m) := by
  rw [spectralCoefficient_norm_sum m hm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hq _) (by positivity)

theorem spectralCoefficient_zero (m : ℕ) (hm : 1 ≤ m) :
    spectralDiagonalCoefficient m 0=0 ∧ spectralCrossCoefficient m 0=0 := by
  have hmn : m ≠ 0 := by omega
  simp [spectralDiagonalCoefficient,spectralCrossCoefficient,hmn]

theorem radialShooting_spectralCoefficients_uniform_small :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ t : ℝ,
        Real.log innerBoundaryRadius ≤ t →
          ‖spectralDiagonalCoefficient n
            (radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
              (Real.log innerBoundaryRadius) t).1‖+
          ‖spectralCrossCoefficient n
            (radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
              (Real.log innerBoundaryRadius) t).1‖ ≤ δ n := by
  obtain ⟨κ,ρ,hκ,hρ,he⟩ := radialShooting_uniform_annulus
  let σ := max ρ 0
  have hσ : 0 ≤ σ := le_max_right _ _
  have hσ1 : σ < 1 := max_lt hρ (by norm_num)
  refine ⟨fun n => (2*(n : ℝ)+1)*σ^(2*n),fun n => by positivity,
    spectralSubunitCoefficient_decay σ hσ hσ1,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with n hn hm z t ht
  exact spectralCoefficient_subunit_bound n hm _ σ ((hn z t ht).2.trans (le_max_left _ _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldParameterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Operator-norm convergence of the bounded spectral field when the
nonlinear coefficient pair vanishes and the two exponents converge. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularExponentDifference_nonneg (νp νm μp μm : ℂ) :
    0 ≤ circularExponentDifference νp νm μp μm := by
  unfold circularExponentDifference
  positivity

theorem circularExponentDifference_tendsto (νp νm : ℕ → ℂ) (μp μm : ℂ)
    (hp : Tendsto νp atTop (𝓝 μp)) (hm : Tendsto νm atTop (𝓝 μm)) :
    Tendsto (fun n => circularExponentDifference (νp n) (νm n) μp μm) atTop (𝓝 0) := by
  have hp' := ((hp.mul (hp.add_const 10)).sub_const (μp*(μp+10))).norm
  have hm' := ((hm.mul (hm.add_const 10)).sub_const (μm*(μm+10))).norm
  simpa only [circularExponentDifference,sub_self,norm_zero,mul_zero,add_zero] using
    (((hp.sub_const μp).norm.const_mul 2).add hp').add
      (((hm.sub_const μm).norm.const_mul 2).add hm')

theorem circularBoundedField_exponent_bound (νp νm μp μm η : ℂ) (m : ℕ)
    (q : ℂ) (z : E₄) :
    ‖circularBoundedField νp νm η m q z-circularBoundedField μp μm η m q z‖ ≤
      circularExponentDifference νp νm μp μm*‖z‖ := by
  have he : circularBoundedField νp νm η m q z-circularBoundedField μp μm η m q z=
      ((0,-(2*(νp-μp))*z.1.2-(νp*(νp+10)-μp*(μp+10))*z.1.1),
       (0,-(2*(νm-μm))*z.2.2-(νm*(νm+10)-μm*(μm+10))*z.2.1)) := by
    apply Prod.ext <;> apply Prod.ext <;> simp only [circularBoundedField,Prod.fst_sub,Prod.snd_sub]
    all_goals ring
  have hrow (a b x y : ℂ) (hx : ‖x‖ ≤ ‖z‖) (hy : ‖y‖ ≤ ‖z‖) :
      ‖-(2*a)*x-b*y‖ ≤ (2*‖a‖+‖b‖)*‖z‖ := by
    calc
      _ ≤ ‖-(2*a)*x‖+‖b*y‖ := norm_sub_le _ _
      _ = (2*‖a‖)*‖x‖+‖b‖*‖y‖ := by simp only [norm_mul,norm_neg,Complex.norm_ofNat]
      _ ≤ (2*‖a‖)*‖z‖+‖b‖*‖z‖ := by gcongr
      _ = _ := by ring
  have hp := hrow (νp-μp) (νp*(νp+10)-μp*(μp+10)) z.1.2 z.1.1
    ((norm_snd_le _).trans (norm_fst_le z)) ((norm_fst_le _).trans (norm_fst_le z))
  have hm := hrow (νm-μm) (νm*(νm+10)-μm*(μm+10)) z.2.2 z.2.1
    ((norm_snd_le _).trans (norm_snd_le z)) ((norm_fst_le _).trans (norm_snd_le z))
  rw [he]
  change max (max ‖(0 : ℂ)‖ _) (max ‖(0 : ℂ)‖ _) ≤ _
  simp only [norm_zero,max_eq_right (norm_nonneg _)]
  apply max_le
  · exact hp.trans (mul_le_mul_of_nonneg_right (by unfold circularExponentDifference; exact le_add_of_nonneg_right (by positivity)) (norm_nonneg z))
  · exact hm.trans (mul_le_mul_of_nonneg_right (by unfold circularExponentDifference; exact le_add_of_nonneg_left (by positivity)) (norm_nonneg z))

theorem circularBoundedField_free_bound (νp νm μp μm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℂ) (δ : ℝ)
    (hq : ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖ ≤ δ) (z : E₄) :
    ‖circularBoundedField νp νm η m q z-circularBoundedField μp μm η 1 0 z‖ ≤
      (circularExponentDifference νp νm μp μm+δ)*‖z‖ := by
  have he : circularBoundedField μp μm η m 0 z=circularBoundedField μp μm η 1 0 z := by
    simp only [circularBoundedField,(spectralCoefficient_zero m hm).1,
      (spectralCoefficient_zero m hm).2,(spectralCoefficient_zero 1 (by omega)).1,
      (spectralCoefficient_zero 1 (by omega)).2]
  have hc : ‖circularBoundedField μp μm η m q z-circularBoundedField μp μm η m 0 z‖ ≤ δ*‖z‖ := by
    rw [circularBoundedField_coefficient_difference,(spectralCoefficient_zero m hm).1,
      (spectralCoefficient_zero m hm).2,sub_zero,sub_zero]
    exact (circularCoefficientAction_norm _ _ z).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg z))
  calc
    _ ≤ ‖circularBoundedField νp νm η m q z-circularBoundedField μp μm η m q z‖+
        ‖circularBoundedField μp μm η m q z-circularBoundedField μp μm η 1 0 z‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ circularExponentDifference νp νm μp μm*‖z‖+δ*‖z‖ := by
      rw [← he]
      exact add_le_add (circularBoundedField_exponent_bound _ _ _ _ _ _ _ _) hc
    _ = _ := by ring

theorem circularFieldOperator_free_bound (νp νm μp μm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hq : ∀ t, ‖spectralDiagonalCoefficient m (q t)‖+‖spectralCrossCoefficient m (q t)‖ ≤ δ) :
    ‖circularFieldOperator νp νm η m hm q-circularFieldOperator μp μm η 1 (by omega) 0‖ ≤
      circularExponentDifference νp νm μp μm+δ := by
  let C := circularExponentDifference νp νm μp μm+δ
  have hC : 0 ≤ C := add_nonneg (circularExponentDifference_nonneg _ _ _ _) hδ
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have hb (t : ℝ) := (circularBoundedField_free_bound νp νm μp μm η m hm (q t) δ (hq t)
    (circularTailEvaluation v t)).trans
    (mul_le_mul_of_nonneg_left (circularTailEvaluation_norm v t) hC)
  change max ‖(circularFieldOperator νp νm η m hm q v-
      circularFieldOperator μp μm η 1 (by omega) 0 v).1‖
    ‖(circularFieldOperator νp νm η m hm q v-
      circularFieldOperator μp μm η 1 (by omega) 0 v).2‖ ≤ C*‖v‖
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg v))).2
    intro t
    exact (norm_fst_le _).trans (hb t)
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg v))).2
    intro t
    exact (norm_snd_le _).trans (hb t)

attribute [local instance] OAI.DefocusingNLS.circularOperatorNormed
theorem circularFieldOperator_free_tendsto (νp νm : ℕ → ℂ) (μp μm η : ℂ)
    (hp : Tendsto νp atTop (𝓝 μp)) (hn : Tendsto νm atTop (𝓝 μm))
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n) (q : ℕ → ℝ →ᵇ ℂ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hq : ∀ᶠ n in atTop, ∀ t,
      ‖spectralDiagonalCoefficient (m n) (q n t)‖+‖spectralCrossCoefficient (m n) (q n t)‖ ≤ δ n) :
    Tendsto (fun n => circularFieldOperator (νp n) (νm n) η (m n) (hm n) (q n)) atTop
      (𝓝 (circularFieldOperator μp μm η 1 (by omega) 0)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim := (circularExponentDifference_tendsto νp νm μp μm hp hn).add hδ0
  simp only [add_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (hq.mono (fun n he => circularFieldOperator_free_bound _ _ _ _ _ _ _ _ _ (hδ n) he)) hlim

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedCoefficientAction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coefficient errors acting on the approximate outgoing columns.
Vanishing coefficient errors give vanishing normalized forcing. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedCircularCoefficientAction_evaluation (A B : ℝ →ᵇ ℂ) (Z : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (boundedCircularCoefficientAction A B Z) t=
      circularCoefficientAction (A t) (B t) (circularTailEvaluation Z t) := rfl

theorem boundedCircularCoefficientAction_norm (A B : ℝ →ᵇ ℂ) (Z : CircularTailSpace) :
    ‖boundedCircularCoefficientAction A B Z‖ ≤ (‖A‖+‖B‖)*‖Z‖ := by
  have hb (t : ℝ) : ‖circularCoefficientAction (A t) (B t) (circularTailEvaluation Z t)‖ ≤
      (‖A‖+‖B‖)*‖Z‖ := by
    exact (circularCoefficientAction_norm _ _ _).trans
      (mul_le_mul (add_le_add (A.norm_coe_le_norm t) (B.norm_coe_le_norm t))
        (circularTailEvaluation_norm Z t) (norm_nonneg _) (by positivity))
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro t
    exact (norm_fst_le _).trans (hb t)
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro t
    exact (norm_snd_le _).trans (hb t)

theorem boundedCircularCoefficientAction_tendsto_zero (A B : ℕ → ℝ →ᵇ ℂ)
    (Z : ℕ → CircularTailSpace) (Z₀ : CircularTailSpace)
    (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0))
    (hZ : Tendsto Z atTop (𝓝 Z₀)) :
    Tendsto (fun n => boundedCircularCoefficientAction (A n) (B n) (Z n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n => boundedCircularCoefficientAction_norm (A n) (B n) (Z n))
  simpa only [norm_zero,add_zero,zero_mul] using (hA.norm.add hB.norm).mul hZ.norm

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialCoefficientLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed coefficients of both linearized odd-power polynomials vanish as
the exponent grows and the background polynomial remains strictly subunit. -/

open Polynomial Filter Topology
namespace DefocusingNLS

theorem spectralPolynomial_circle_bound (P : ℂ[X]) (m : ℕ) (hm : 1 ≤ m)
    (ε ρ : ℝ) (hρ : 0 ≤ ρ)
    (hP : ∀ z : ℂ, ‖z‖=ε → ‖P.eval z‖ ≤ ρ) (z : ℂ) (hz : ‖z‖=ε) :
    ‖(spectralDiagonalPolynomial m P).eval z‖ ≤ (2*(m : ℝ)+1)*ρ^(2*m) ∧
    ‖(spectralCrossPolynomial m P).eval z‖ ≤ (2*(m : ℝ)+1)*ρ^(2*m) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval z=star (P.eval (star z)) := by
    simpa using (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (star z))
  have hp := hP z hz
  have hs := hP (star z) (by simpa only [norm_star] using hz)
  have hdiag : ‖(spectralDiagonalPolynomial m P).eval z‖ ≤ ((m : ℝ)+1)*ρ^(2*m) := by
    simp only [spectralDiagonalPolynomial,eval_mul,eval_C,eval_pow,hc,
      norm_mul,norm_pow,norm_star,Complex.norm_natCast]
    simp only [Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ((m : ℝ)+1)*ρ^m*ρ^m := by gcongr
      _ = _ := by rw [mul_assoc,← pow_add]; congr 2; omega
  have hcross : ‖(spectralCrossPolynomial m P).eval z‖ ≤ (m : ℝ)*ρ^(2*m) := by
    simp only [spectralCrossPolynomial,eval_mul,eval_C,eval_pow,hc,
      norm_mul,norm_pow,norm_star,Complex.norm_natCast]
    calc
      _ ≤ (m : ℝ)*ρ^(m+1)*ρ^(m-1) := by gcongr
      _ = _ := by rw [mul_assoc,← pow_add]; congr 2; omega
  constructor
  · exact hdiag.trans (mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m] : (m : ℝ)+1 ≤ 2*(m : ℝ)+1)
      (pow_nonneg hρ _))
  · exact hcross.trans (mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m] : (m : ℝ) ≤ 2*(m : ℝ)+1)
      (pow_nonneg hρ _))

theorem spectralPolynomial_coefficient_limit (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d k : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ j, j ≤ d → Tendsto (fun n => (P n).coeff j) atTop (𝓝 (Q.coeff j)))
    (hzero : ‖Q.coeff 0‖ < 1) :
    Tendsto (fun n => (spectralDiagonalPolynomial n (P n)).coeff k) atTop (𝓝 0) ∧
    Tendsto (fun n => (spectralCrossPolynomial n (P n)).coeff k) atTop (𝓝 0) := by
  obtain ⟨ε,ρ,hε,_hε1,hρ,hρ1,hcircle⟩ :=
    radialPolynomial_eventually_subunit_circle P Q d hdeg hP hzero
  have hlim : Tendsto (fun n : ℕ => ((2*(n : ℝ)+1)*ρ^(2*n))/ε^k) atTop (𝓝 0) := by
    simpa only [zero_div] using (spectralSubunitCoefficient_decay ρ hρ hρ1).div_const (ε^k)
  have hbound : ∀ᶠ n in atTop,
      ‖(spectralDiagonalPolynomial n (P n)).coeff k‖ ≤ ((2*(n : ℝ)+1)*ρ^(2*n))/ε^k ∧
      ‖(spectralCrossPolynomial n (P n)).coeff k‖ ≤ ((2*(n : ℝ)+1)*ρ^(2*n))/ε^k := by
    filter_upwards [hcircle,eventually_ge_atTop 1] with n hn hmn
    have hB : 0 ≤ (2*(n : ℝ)+1)*ρ^(2*n) := by positivity
    have hb := fun z hz => spectralPolynomial_circle_bound (P n) n hmn ε ρ hρ
      (fun w hw => hn w hw.le) z hz
    exact ⟨(le_div_iff₀ (pow_pos hε k)).mpr
      (radialPolynomial_coefficient_scaled_bound _ ε _ hε.le hB (fun z hz => (hb z hz).1) k),
      (le_div_iff₀ (pow_pos hε k)).mpr
      (radialPolynomial_coefficient_scaled_bound _ ε _ hε.le hB (fun z hz => (hb z hz).2) k)⟩
  exact ⟨squeeze_zero_norm' (hbound.mono (fun _ h => h.1)) hlim,
    squeeze_zero_norm' (hbound.mono (fun _ h => h.2)) hlim⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingPolynomialLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The finite normalized outgoing expansions converge to the decoupled
free expansions. No convergence of regular columns through the core is used. -/

open Polynomial Filter Topology
namespace DefocusingNLS

theorem spectralPolynomial_mul_zero_coefficient_limit (A U : ℕ → ℂ[X]) (U₀ : ℂ[X])
    (hA : ∀ k, Tendsto (fun n => (A n).coeff k) atTop (𝓝 0))
    (hU : ∀ k, Tendsto (fun n => (U n).coeff k) atTop (𝓝 (U₀.coeff k))) (k : ℕ) :
    Tendsto (fun n => (A n*U n).coeff k) atTop (𝓝 0) := by
  simp only [Polynomial.coeff_mul]
  simpa only [zero_mul,Finset.sum_const_zero] using
    (tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal k) (fun i _ => (hA i.1).mul (hU i.2)))

theorem spectralPolynomialResidual_zero_coefficient_limit
    (h η : ℂ) (ν : ℕ → ℂ) (ν₀ : ℂ) (hν : Tendsto ν atTop (𝓝 ν₀))
    (A B U V : ℕ → ℂ[X]) (U₀ V₀ : ℂ[X])
    (hA : ∀ k, Tendsto (fun n => (A n).coeff k) atTop (𝓝 0))
    (hB : ∀ k, Tendsto (fun n => (B n).coeff k) atTop (𝓝 0))
    (hU : ∀ k, Tendsto (fun n => (U n).coeff k) atTop (𝓝 (U₀.coeff k)))
    (hV : ∀ k, Tendsto (fun n => (V n).coeff k) atTop (𝓝 (V₀.coeff k))) (k : ℕ) :
    Tendsto (fun n => (spectralPolynomialResidual h (ν n) η (A n) (B n) (U n) (V n)).coeff k)
      atTop (𝓝 ((spectralPolynomialResidual h ν₀ η 0 0 U₀ V₀).coeff k)) := by
  have hAU := spectralPolynomial_mul_zero_coefficient_limit A U U₀ hA hU k
  have hBV := spectralPolynomial_mul_zero_coefficient_limit B V V₀ hB hV k
  have h₁ := ((hU k).const_mul (-2*(k : ℂ))).const_mul (-2*(k : ℂ))
  have h₂ := ((hν.const_mul 2).add_const 10).mul ((hU k).const_mul (-2*(k : ℂ)))
  have h₃ := ((hν.mul (hν.add_const 10)).sub_const η).mul (hU k)
  have h₄ := ((hU (k+1)).mul_const ((k+1 : ℕ) : ℂ)).const_mul (h*Complex.I)
  have ht := (((h₁.add h₂).add h₃).sub h₄ |>.sub hAU).sub hBV
  simpa only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,zero_mul,sub_zero,
    Nat.cast_add,Nat.cast_one] using ht

theorem spectralStarPolynomial_zero_coefficient_limit (A : ℕ → ℂ[X])
    (hA : ∀ k, Tendsto (fun n => (A n).coeff k) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => (Polynomial.mapRingHom (starRingEnd ℂ) (A n)).coeff k)
      atTop (𝓝 0) := by
  simpa only [Polynomial.coe_mapRingHom,Polynomial.coeff_map,starRingEnd_apply,star_zero,Function.comp_def] using
    (continuous_star.continuousAt.tendsto.comp (hA k))

theorem spectralOutgoingPolynomial_coefficient_limit
    (νp νm : ℕ → ℂ) (νp₀ νm₀ η : ℂ)
    (hp : Tendsto νp atTop (𝓝 νp₀)) (hm : Tendsto νm atTop (𝓝 νm₀))
    (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k)))
    (hzero : ‖Q.coeff 0‖ < 1) (c : ℂ × ℂ) (j k : ℕ) :
    Tendsto (fun n => (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j).1.coeff k)
      atTop (𝓝 ((spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j).1.coeff k)) ∧
    Tendsto (fun n => (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j).2.coeff k)
      atTop (𝓝 ((spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j).2.coeff k)) := by
  have hA := fun k => (spectralPolynomial_coefficient_limit P Q d k hdeg hP hzero).1
  have hB := fun k => (spectralPolynomial_coefficient_limit P Q d k hdeg hP hzero).2
  induction j generalizing k with
  | zero => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | succ j ih =>
    let Up := fun n => (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j).1
    let Um := fun n => (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j).2
    let Vp := (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j).1
    let Vm := (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j).2
    have hRp := spectralPolynomialResidual_zero_coefficient_limit 1 η νp νp₀ hp
      (fun n => spectralDiagonalPolynomial n (P n)) (fun n => spectralCrossPolynomial n (P n))
      Up Um Vp Vm hA hB (fun k => (ih k).1) (fun k => (ih k).2) j
    have hRm := spectralPolynomialResidual_zero_coefficient_limit (-1) η νm νm₀ hm
      (fun n => Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial n (P n)))
      (fun n => Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial n (P n)))
      Um Up Vm Vp (spectralStarPolynomial_zero_coefficient_limit _ hA)
      (spectralStarPolynomial_zero_coefficient_limit _ hB) (fun k => (ih k).2) (fun k => (ih k).1) j
    constructor
    · simp only [spectralOutgoingPolynomial,coeff_add,coeff_monomial]
      by_cases he : j+1=k
      · simp only [he,ite_true, if_true]
        have hd := (ih k).1.add (hRp.div_const (Complex.I*(j+1 : ℕ)))
        simpa only [he,Up,Um,Vp,Vm,spectralPolynomialResidualPair,
          spectralDiagonalPolynomial,spectralCrossPolynomial,zero_pow (by decide : 1 ≠ 0),
          zero_pow (by decide : 2 ≠ 0),one_pow,mul_zero,zero_mul,map_zero] using hd
      · simp only [he,ite_false, if_false,add_zero]
        exact (ih k).1
    · simp only [spectralOutgoingPolynomial,coeff_add,coeff_monomial]
      by_cases he : j+1=k
      · simp only [he,ite_true, if_true]
        have hd := (ih k).2.add (hRm.div_const (-Complex.I*(j+1 : ℕ)))
        simpa only [he,Up,Um,Vp,Vm,spectralPolynomialResidualPair,
          spectralDiagonalPolynomial,spectralCrossPolynomial,zero_pow (by decide : 1 ≠ 0),
          zero_pow (by decide : 2 ≠ 0),one_pow,mul_zero,zero_mul,map_zero] using hd
      · simp only [he,ite_false, if_false,add_zero]
        exact (ih k).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedPolynomialLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient limits imply norm convergence of the bounded
polynomial jets used in the actual outgoing forcing. -/

open Filter Topology Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialPolynomial_tendsto (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ n, (P n).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hP : ∀ k, Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k))) :
    Tendsto (fun n => boundedRadialPolynomial (P n)) atTop (𝓝 (boundedRadialPolynomial Q)) := by
  have he : (fun n => boundedRadialPolynomial (P n))=
      fun n => ∑ k ∈ Finset.range (d+1), (P n).coeff k • boundedRadialPolynomial (X^k) := by
    funext n
    exact boundedRadialPolynomial_finite (P n) d (hdeg n)
  rw [he,boundedRadialPolynomial_finite Q d hQ]
  exact tendsto_finsetSum _ (fun k _ => (hP k).smul_const _)

theorem boundedCircularPolynomialComponent_tendsto (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ n, (P n).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hP : ∀ k, Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k))) :
    Tendsto (fun n => boundedCircularPolynomialComponent (P n)) atTop
      (𝓝 (boundedCircularPolynomialComponent Q)) := by
  have hp := boundedRadialPolynomial_tendsto P Q d hdeg hQ hP
  have he := boundedRadialPolynomial_tendsto
    (fun n => radialPolynomialEuler (P n)) (radialPolynomialEuler Q) d
    (fun n => radialPolynomialEuler_degree (P n) d (hdeg n))
    (radialPolynomialEuler_degree Q d hQ)
    (fun k => by simpa only [radialPolynomialEuler_coeff] using (hP k).const_mul (-2*(k : ℂ)))
  have hlim := (tendsto_iff_norm_sub_tendsto_zero.mp hp).max
    (tendsto_iff_norm_sub_tendsto_zero.mp he)
  simp only [max_self] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro n
  apply (BoundedContinuousFunction.norm_le (le_max_of_le_left (norm_nonneg _))).mpr
  intro t
  change max ‖boundedRadialPolynomial (P n) t-boundedRadialPolynomial Q t‖
    ‖boundedRadialPolynomial (radialPolynomialEuler (P n)) t-
      boundedRadialPolynomial (radialPolynomialEuler Q) t‖ ≤ _
  exact max_le_max
    ((boundedRadialPolynomial (P n)-boundedRadialPolynomial Q).norm_coe_le_norm t)
    ((boundedRadialPolynomial (radialPolynomialEuler (P n))-
      boundedRadialPolynomial (radialPolynomialEuler Q)).norm_coe_le_norm t)

theorem boundedCircularPolynomialJet_tendsto
    (U : ℕ → ℂ[X] × ℂ[X]) (V : ℂ[X] × ℂ[X]) (d : ℕ)
    (hdeg : ∀ n, (U n).1.natDegree ≤ d ∧ (U n).2.natDegree ≤ d)
    (hV : V.1.natDegree ≤ d ∧ V.2.natDegree ≤ d)
    (hU : ∀ k, Tendsto (fun n => (U n).1.coeff k) atTop (𝓝 (V.1.coeff k)) ∧
      Tendsto (fun n => (U n).2.coeff k) atTop (𝓝 (V.2.coeff k))) :
    Tendsto (fun n => boundedCircularPolynomialJet (U n)) atTop
      (𝓝 (boundedCircularPolynomialJet V)) := by
  exact (boundedCircularPolynomialComponent_tendsto (fun n => (U n).1) V.1 d
    (fun n => (hdeg n).1) hV.1 (fun k => (hU k).1)).prodMk_nhds
    (boundedCircularPolynomialComponent_tendsto (fun n => (U n).2) V.2 d
      (fun n => (hdeg n).2) hV.2 (fun k => (hU k).2))

theorem spectralOutgoing_bounded_jet_tendsto
    (νp νm : ℕ → ℂ) (νp₀ νm₀ η : ℂ)
    (hp : Tendsto νp atTop (𝓝 νp₀)) (hm : Tendsto νm atTop (𝓝 νm₀))
    (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k)))
    (hzero : ‖Q.coeff 0‖ < 1) (c : ℂ × ℂ) (j : ℕ) :
    Tendsto (fun n => boundedCircularPolynomialJet
      (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j)) atTop
      (𝓝 (boundedCircularPolynomialJet (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j))) := by
  exact boundedCircularPolynomialJet_tendsto _ _ j
    (fun _ => spectralOutgoingPolynomial_degree _ _ _ _ _ _ _)
    (spectralOutgoingPolynomial_degree _ _ _ _ _ _ _)
    (spectralOutgoingPolynomial_coefficient_limit νp νm νp₀ νm₀ η hp hm P Q d hdeg hP hzero c j)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSubunitDifference
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A quantitative Lipschitz constant for the spectral coefficient pair.
It tends to zero on a fixed subunit disk, even after division by the
exponential order of the profile remainder. -/

open Filter Topology
namespace DefocusingNLS

theorem spectral_power_difference_bound (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖z^n-w^n‖ ≤ ((n : ℝ)*ρ^n/ρ)*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : z^(n+1)-w^(n+1)=z^n*(z-w)+(z^n-w^n)*w := by ring
    rw [he]
    calc
      _ ≤ ‖z^n*(z-w)‖+‖(z^n-w^n)*w‖ := norm_add_le _ _
      _ = ‖z‖^n*‖z-w‖+‖z^n-w^n‖*‖w‖ := by simp only [norm_mul,norm_pow]
      _ ≤ ρ^n*‖z-w‖+(((n : ℝ)*ρ^n/ρ)*‖z-w‖)*ρ := by
        gcongr
      _ = (((n+1 : ℕ) : ℝ)*ρ^(n+1)/ρ)*‖z-w‖ := by
        rw [pow_succ,Nat.cast_add,Nat.cast_one]
        field_simp
        ring

theorem spectral_mixed_power_difference_bound (a b : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖z^a*(star z)^b-w^a*(star w)^b‖ ≤ (((a+b : ℕ) : ℝ)*ρ^(a+b)/ρ)*‖z-w‖ := by
  have hp := spectral_power_difference_bound a ρ hρ z w hz hw
  have hs := spectral_power_difference_bound b ρ hρ (star z) (star w)
    (by simpa only [norm_star] using hz) (by simpa only [norm_star] using hw)
  simp only [← star_sub,norm_star] at hs
  have he : z^a*(star z)^b-w^a*(star w)^b=
      (z^a-w^a)*(star z)^b+w^a*((star z)^b-(star w)^b) := by ring
  rw [he]
  calc
    _ ≤ ‖(z^a-w^a)*(star z)^b‖+‖w^a*((star z)^b-(star w)^b)‖ := norm_add_le _ _
    _ = ‖z^a-w^a‖*‖z‖^b+‖w‖^a*‖(star z)^b-(star w)^b‖ := by
      simp only [norm_mul,norm_pow,norm_star]
    _ ≤ (((a : ℝ)*ρ^a/ρ)*‖z-w‖)*ρ^b+ρ^a*(((b : ℝ)*ρ^b/ρ)*‖z-w‖) := by
      gcongr
    _ = _ := by rw [pow_add,Nat.cast_add]; ring

theorem spectralCoefficient_subunit_difference (m : ℕ) (hm : 1 ≤ m)
    (ρ : ℝ) (hρ : 0 < ρ) (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖spectralDiagonalCoefficient m z-spectralDiagonalCoefficient m w‖+
      ‖spectralCrossCoefficient m z-spectralCrossCoefficient m w‖ ≤
      (2*(m : ℝ)*(2*(m : ℝ)+1)*ρ^(2*m)/ρ)*‖z-w‖ := by
  have hp := spectral_mixed_power_difference_bound m m ρ hρ z w hz hw
  have hmixed := spectral_mixed_power_difference_bound (m+1) (m-1) ρ hρ z w hz hw
  have he : m+1+(m-1)=2*m := by omega
  have he' : m+m=2*m := by omega
  rw [he'] at hp
  rw [he] at hmixed
  have hdiag : ‖spectralDiagonalCoefficient m z-spectralDiagonalCoefficient m w‖ ≤
      ((m : ℝ)+1)*(((2*m : ℕ) : ℝ)*ρ^(2*m)/ρ)*‖z-w‖ := by
    have heq : spectralDiagonalCoefficient m z-spectralDiagonalCoefficient m w=
        ((m+1 : ℕ) : ℂ)*(z^m*(star z)^m-w^m*(star w)^m) := by
      simp only [spectralDiagonalCoefficient]
      ring
    rw [heq,norm_mul,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ((m : ℝ)+1)*((((2*m : ℕ) : ℝ)*ρ^(2*m)/ρ)*‖z-w‖) := by gcongr
      _ = _ := by ring
  have hcross : ‖spectralCrossCoefficient m z-spectralCrossCoefficient m w‖ ≤
      (m : ℝ)*(((2*m : ℕ) : ℝ)*ρ^(2*m)/ρ)*‖z-w‖ := by
    have heq : spectralCrossCoefficient m z-spectralCrossCoefficient m w=
        (m : ℂ)*(z^(m+1)*(star z)^(m-1)-w^(m+1)*(star w)^(m-1)) := by
      simp only [spectralCrossCoefficient]
      ring
    rw [heq,norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (m : ℝ)*((((2*m : ℕ) : ℝ)*ρ^(2*m)/ρ)*‖z-w‖) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ((m : ℝ)+1)*(((2*m : ℕ) : ℝ)*ρ^(2*m)/ρ)*‖z-w‖+
        (m : ℝ)*(((2*m : ℕ) : ℝ)*ρ^(2*m)/ρ)*‖z-w‖ := add_le_add hdiag hcross
    _ = _ := by push_cast <;> ring

theorem spectralCoefficient_difference_rate_tendsto (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ => 2*(n : ℝ)*(2*(n : ℝ)+1)*ρ^(2*n)/ρ) atTop (𝓝 0) := by
  have hq : ρ^2 < 1 := pow_lt_one₀ hρ.le hρ1 (by decide : 2 ≠ 0)
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 (sq_nonneg ρ) hq
  have h₁ := tendsto_self_mul_const_pow_of_lt_one (sq_nonneg ρ) hq
  convert ((h₂.const_mul 4).add (h₁.const_mul 2)).div_const ρ using 1
  · funext n
    rw [pow_mul]
    ring
  · norm_num

theorem spectralCoefficient_weighted_difference (m : ℕ) (hm : 1 ≤ m)
    (ρ : ℝ) (hρ : 0 < ρ) (q p e : ℂ) (κ t : ℝ)
    (hq : ‖q‖ ≤ ρ) (hp : ‖p‖ ≤ ρ)
    (he : q-p=(Real.exp (-κ*t) : ℂ)*e) :
    ‖(Real.exp (κ*t) : ℂ)*(spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p)‖+
      ‖(Real.exp (κ*t) : ℂ)*(spectralCrossCoefficient m q-spectralCrossCoefficient m p)‖ ≤
      (2*(m : ℝ)*(2*(m : ℝ)+1)*ρ^(2*m)/ρ)*‖e‖ := by
  have hb := spectralCoefficient_subunit_difference m hm ρ hρ q p hq hp
  have hn : ‖q-p‖=Real.exp (-κ*t)*‖e‖ := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (κ*t))
  have hexp : Real.exp (κ*t)*Real.exp (-κ*t)=1 := by rw [← Real.exp_add]; simp
  rw [hn] at hh
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ = Real.exp (κ*t)*(‖spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p‖+
        ‖spectralCrossCoefficient m q-spectralCrossCoefficient m p‖) := by ring
    _ ≤ Real.exp (κ*t)*((2*(m : ℝ)*(2*(m : ℝ)+1)*ρ^(2*m)/ρ)*(Real.exp (-κ*t)*‖e‖)) := hh
    _ = (Real.exp (κ*t)*Real.exp (-κ*t))*
        (2*(m : ℝ)*(2*(m : ℝ)+1)*ρ^(2*m)/ρ)*‖e‖ := by ring
    _ = _ := by rw [hexp,one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedCoefficientLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized coefficient error tends to zero in the bounded-function
norm when the profile's weighted expansion remainder stays bounded. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_spectral_weighted_coefficient_limit
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n) (hmTop : Tendsto m atTop atTop)
    (q p : ℕ → ℝ → ℂ) (hq : ∀ n, Continuous (q n)) (hp : ∀ n, Continuous (p n))
    (κ T ρ C : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (e : ℕ → ℝ →ᵇ ℂ) (he : ∀ n, ‖e n‖ ≤ C)
    (hqb : ∀ n t, T ≤ t → ‖q n t‖ ≤ ρ)
    (hpb : ∀ n t, T ≤ t → ‖p n t‖ ≤ ρ)
    (hqp : ∀ n t, T ≤ t → q n t-p n t=(Real.exp (-κ*t) : ℂ)*e n t) :
    ∃ A B : ℕ → ℝ →ᵇ ℂ, Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ n t, T ≤ t →
        A n t=(Real.exp (κ*t) : ℂ)*
          (spectralDiagonalCoefficient (m n) (q n t)-spectralDiagonalCoefficient (m n) (p n t)) ∧
        B n t=(Real.exp (κ*t) : ℂ)*
          (spectralCrossCoefficient (m n) (q n t)-spectralCrossCoefficient (m n) (p n t)) := by
  let δ := fun n => 2*(m n : ℝ)*(2*(m n : ℝ)+1)*ρ^(2*m n)/ρ
  have hδ (n : ℕ) : 0 ≤ δ n := by dsimp [δ] <;> positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    (spectralCoefficient_difference_rate_tendsto ρ hρ hρ1).comp hmTop
  let f := fun n t => (Real.exp (κ*max T t) : ℂ)*
    (spectralDiagonalCoefficient (m n) (q n (max T t))-
      spectralDiagonalCoefficient (m n) (p n (max T t)))
  let g := fun n t => (Real.exp (κ*max T t) : ℂ)*
    (spectralCrossCoefficient (m n) (q n (max T t))-
      spectralCrossCoefficient (m n) (p n (max T t)))
  have hf (n : ℕ) : Continuous (f n) := by
    dsimp [f,spectralDiagonalCoefficient]
    fun_prop
  have hg (n : ℕ) : Continuous (g n) := by
    dsimp [g,spectralCrossCoefficient]
    fun_prop
  have hb (n : ℕ) (t : ℝ) : ‖f n t‖+‖g n t‖ ≤ δ n*C := by
    have ht : T ≤ max T t := le_max_left _ _
    have hh := spectralCoefficient_weighted_difference (m n) (hm n) ρ hρ
      (q n (max T t)) (p n (max T t)) (e n (max T t)) κ (max T t)
      (hqb n _ ht) (hpb n _ ht) (hqp n _ ht)
    exact hh.trans (mul_le_mul_of_nonneg_left ((e n).norm_coe_le_norm (max T t) |>.trans (he n)) (hδ n))
  let A := fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (f n) (hf n) (δ n*C) (fun t => (le_add_of_nonneg_right (norm_nonneg (g n t))).trans (hb n t))
  let B := fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (g n) (hg n) (δ n*C) (fun t => (le_add_of_nonneg_left (norm_nonneg (f n t))).trans (hb n t))
  have hA (n : ℕ) : ‖A n‖ ≤ δ n*C := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (hδ n) hC)).mpr
    intro t
    exact (le_add_of_nonneg_right (norm_nonneg (g n t))).trans (hb n t)
  have hB (n : ℕ) : ‖B n‖ ≤ δ n*C := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (hδ n) hC)).mpr
    intro t
    exact (le_add_of_nonneg_left (norm_nonneg (f n t))).trans (hb n t)
  have hlim : Tendsto (fun n => δ n*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hδ0.mul_const C
  refine ⟨A,B,squeeze_zero_norm hA hlim,squeeze_zero_norm hB hlim,?_⟩
  intro n t ht
  constructor
  · change f n t = _
    dsimp only [f]
    rw [max_eq_right ht]
  · change g n t = _
    dsimp only [g]
    rw [max_eq_right ht]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEventualCoefficientLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite initial indices do not affect the weighted coefficient limit. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_spectral_weighted_coefficient_limit_eventually
    (m : ℕ → ℕ) (hmTop : Tendsto m atTop atTop)
    (q p : ℕ → ℝ → ℂ) (hq : ∀ n, Continuous (q n)) (hp : ∀ n, Continuous (p n))
    (κ T ρ C : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (e : ℕ → ℝ →ᵇ ℂ)
    (he : ∀ᶠ n in atTop, 1 ≤ m n ∧ ‖e n‖ ≤ C ∧ ∀ t, T ≤ t →
      ‖q n t‖ ≤ ρ ∧ ‖p n t‖ ≤ ρ ∧
        q n t-p n t=(Real.exp (-κ*t) : ℂ)*e n t) :
    ∃ A B : ℕ → ℝ →ᵇ ℂ, Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ t, T ≤ t →
        A n t=(Real.exp (κ*t) : ℂ)*
          (spectralDiagonalCoefficient (m n) (q n t)-spectralDiagonalCoefficient (m n) (p n t)) ∧
        B n t=(Real.exp (κ*t) : ℂ)*
          (spectralCrossCoefficient (m n) (q n t)-spectralCrossCoefficient (m n) (p n t)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hs (n : ℕ) := hN (n+N) (by omega)
  obtain ⟨A,B,hA,hB,hAB⟩ := exists_spectral_weighted_coefficient_limit
    (fun n => m (n+N)) (fun n => (hs n).1) (hmTop.comp (tendsto_add_atTop_nat N))
    (fun n => q (n+N)) (fun n => p (n+N)) (fun n => hq (n+N)) (fun n => hp (n+N))
    κ T ρ C hρ hρ1 hC (fun n => e (n+N)) (fun n => (hs n).2.1)
    (fun n t ht => ((hs n).2.2 t ht).1)
    (fun n t ht => ((hs n).2.2 t ht).2.1)
    (fun n t ht => ((hs n).2.2 t ht).2.2)
  refine ⟨fun n => A (n-N),fun n => B (n-N),
    hA.comp (tendsto_sub_atTop_nat N),hB.comp (tendsto_sub_atTop_nat N),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  simpa only [Nat.sub_add_cancel hn] using hAB (n-N) t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialUniformLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform polynomial estimates needed for the normalized outgoing residual.
High polynomial degrees of the nonlinear coefficients are allowed. -/

open Filter Topology Set Polynomial
namespace DefocusingNLS

theorem spectralPolynomial_subunit_uniform_limit (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k)))
    (hzero : ‖Q.coeff 0‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      TendstoUniformlyOn (fun n z => (spectralDiagonalPolynomial n (P n)).eval z) (fun _ => 0)
        atTop (Metric.closedBall (0 : ℂ) ε) ∧
      TendstoUniformlyOn (fun n z => (spectralCrossPolynomial n (P n)).eval z) (fun _ => 0)
        atTop (Metric.closedBall (0 : ℂ) ε) := by
  obtain ⟨ε,ρ,hε,hε1,hρ,hρ1,hcircle⟩ :=
    radialPolynomial_eventually_subunit_circle P Q d hdeg hP hzero
  have hδ := spectralSubunitCoefficient_decay ρ hρ hρ1
  refine ⟨ε,hε,hε1,?_,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hcircle,eventually_ge_atTop 1,hδ.eventually (gt_mem_nhds hη)] with n hn hmn hd z hz
    rw [dist_zero_left]
    exact (radialPolynomial_eval_le_of_circle _ ε _ hε
      (fun w hw => (spectralPolynomial_circle_bound (P n) n hmn ε ρ hρ
        (fun v hv => hn v hv.le) w hw).1) z
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).trans_lt hd
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hcircle,eventually_ge_atTop 1,hδ.eventually (gt_mem_nhds hη)] with n hn hmn hd z hz
    rw [dist_zero_left]
    exact (radialPolynomial_eval_le_of_circle _ ε _ hε
      (fun w hw => (spectralPolynomial_circle_bound (P n) n hmn ε ρ hρ
        (fun v hv => hn v hv.le) w hw).2) z
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).trans_lt hd

theorem spectralPolynomial_mul_uniform_zero (A U : ℕ → ℂ[X]) (U₀ : ℂ[X])
    (d : ℕ) (ε : ℝ) (hε : ε ≤ 1)
    (hA : TendstoUniformlyOn (fun n z => (A n).eval z) (fun _ => 0)
      atTop (Metric.closedBall (0 : ℂ) ε))
    (hdeg : ∀ᶠ n in atTop, (U n).natDegree ≤ d)
    (hU : ∀ k, k ≤ d → Tendsto (fun n => (U n).coeff k) atTop (𝓝 (U₀.coeff k))) :
    TendstoUniformlyOn (fun n z => (A n*U n).eval z) (fun _ => 0)
      atTop (Metric.closedBall (0 : ℂ) ε) := by
  obtain ⟨B,hB,hcoeff⟩ := radialPolynomial_coefficients_eventually_bounded U U₀ d hU
  let C := ((d+1 : ℕ) : ℝ)*B
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  have heval : ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) ε, ‖(U n).eval z‖ ≤ C := by
    filter_upwards [hdeg,hcoeff] with n hn hc z hz
    have hz1 : ‖z‖ ≤ 1 := (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz : ‖z‖ ≤ ε).trans hε
    calc
      _ ≤ ∑ k ∈ Finset.range (d+1), ‖(U n).coeff k‖ := radialPolynomial_eval_sum_bound _ d hn z hz1
      _ ≤ ∑ k ∈ Finset.range (d+1), B := Finset.sum_le_sum (fun k hk => hc k (by
        have := Finset.mem_range.mp hk
        omega))
      _ = C := by simp [C]
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hηC : 0 < η/(C+1) := div_pos hη (by linarith)
  filter_upwards [heval,(Metric.tendstoUniformlyOn_iff.mp hA) (η/(C+1)) hηC] with n hn ha z hz
  have ha' : ‖(A n).eval z‖ < η/(C+1) := by simpa only [dist_zero_left] using ha z hz
  have hh : ‖(A n).eval z‖*(C+1) < η := (lt_div_iff₀ (by linarith)).mp ha'
  rw [dist_zero_left,eval_mul,norm_mul]
  calc
    _ ≤ ‖(A n).eval z‖*C := mul_le_mul_of_nonneg_left (hn z hz) (norm_nonneg _)
    _ ≤ ‖(A n).eval z‖*(C+1) := by gcongr; linarith
    _ < η := hh

theorem spectralPolynomial_star_uniform_zero (A : ℕ → ℂ[X]) (ε : ℝ)
    (hA : TendstoUniformlyOn (fun n z => (A n).eval z) (fun _ => 0)
      atTop (Metric.closedBall (0 : ℂ) ε)) :
    TendstoUniformlyOn (fun n z => (Polynomial.mapRingHom (starRingEnd ℂ) (A n)).eval z)
      (fun _ => 0) atTop (Metric.closedBall (0 : ℂ) ε) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hA) η hη] with n hn z hz
  have he : (Polynomial.mapRingHom (starRingEnd ℂ) (A n)).eval z=star ((A n).eval (star z)) := by
    simpa using (Polynomial.eval_map_apply (p := A n) (starRingEnd ℂ) (star z))
  rw [dist_zero_left,he,norm_star]
  have hz' : star z ∈ Metric.closedBall (0 : ℂ) ε := by
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using hz
  simpa only [dist_zero_left] using hn (star z) hz'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedResidualLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the exactly normalized residuals of the outgoing
columns. This controls all high nonlinear polynomial coefficients together. -/

open Filter Topology Set Polynomial
namespace DefocusingNLS

theorem spectralLinearResidual_degree (h ν η : ℂ) (U : ℂ[X]) (d : ℕ)
    (hU : U.natDegree ≤ d) : (spectralLinearResidual h ν η U).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h0 : U.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hU.trans_lt hk)
  have h1 : U.coeff (k+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [spectralLinearResidual,spectralPolynomialResidual,coeff_sub,coeff_add,
    coeff_C_mul,radialPolynomialEuler_coeff,coeff_derivative,zero_mul,sub_zero,h0,h1,mul_zero,add_zero]

theorem spectralLinearResidual_coefficient_limit (h η : ℂ) (ν : ℕ → ℂ) (ν₀ : ℂ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (U : ℕ → ℂ[X]) (U₀ : ℂ[X])
    (hU : ∀ k, Tendsto (fun n => (U n).coeff k) atTop (𝓝 (U₀.coeff k))) (k : ℕ) :
    Tendsto (fun n => (spectralLinearResidual h (ν n) η (U n)).coeff k) atTop
      (𝓝 ((spectralLinearResidual h ν₀ η U₀).coeff k)) := by
  exact spectralPolynomialResidual_zero_coefficient_limit h η ν ν₀ hν
    (fun _ => 0) (fun _ => 0) U (fun _ => 0) U₀ 0
    (fun _ => by simpa only [coeff_zero] using tendsto_const_nhds (x := (0 : ℂ)))
    (fun _ => by simpa only [coeff_zero] using tendsto_const_nhds (x := (0 : ℂ))) hU
    (fun _ => tendsto_const_nhds) k

theorem spectralPolynomialResidual_uniform_limit (h η : ℂ) (ν : ℕ → ℂ) (ν₀ : ℂ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (A B U V : ℕ → ℂ[X]) (U₀ V₀ : ℂ[X])
    (d : ℕ) (ε : ℝ) (hε : ε ≤ 1)
    (hA : TendstoUniformlyOn (fun n z => (A n).eval z) (fun _ => 0)
      atTop (Metric.closedBall (0 : ℂ) ε))
    (hB : TendstoUniformlyOn (fun n z => (B n).eval z) (fun _ => 0)
      atTop (Metric.closedBall (0 : ℂ) ε))
    (hdeg : ∀ n, (U n).natDegree ≤ d ∧ (V n).natDegree ≤ d)
    (hdeg₀ : U₀.natDegree ≤ d)
    (hU : ∀ k, Tendsto (fun n => (U n).coeff k) atTop (𝓝 (U₀.coeff k)))
    (hV : ∀ k, Tendsto (fun n => (V n).coeff k) atTop (𝓝 (V₀.coeff k))) :
    TendstoUniformlyOn
      (fun n z => (spectralPolynomialResidual h (ν n) η (A n) (B n) (U n) (V n)).eval z)
      (fun z => (spectralLinearResidual h ν₀ η U₀).eval z)
      atTop (Metric.closedBall (0 : ℂ) ε) := by
  have hL := radialPolynomial_eval_tendstoUniformly
    (fun n => spectralLinearResidual h (ν n) η (U n)) (spectralLinearResidual h ν₀ η U₀) d
    (Eventually.of_forall (fun n => spectralLinearResidual_degree _ _ _ _ d (hdeg n).1))
    (spectralLinearResidual_degree _ _ _ _ d hdeg₀)
    (fun k _ => spectralLinearResidual_coefficient_limit h η ν ν₀ hν U U₀ hU k)
  have hL' := hL.mono (show Metric.closedBall (0 : ℂ) ε ⊆ Metric.closedBall 0 1 from
    fun z hz => Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz).trans hε))
  have hAU := spectralPolynomial_mul_uniform_zero A U U₀ d ε hε hA
    (Eventually.of_forall (fun n => (hdeg n).1)) (fun k _ => hU k)
  have hBV := spectralPolynomial_mul_uniform_zero B V V₀ d ε hε hB
    (Eventually.of_forall (fun n => (hdeg n).2)) (fun k _ => hV k)
  have he (n : ℕ) : spectralPolynomialResidual h (ν n) η (A n) (B n) (U n) (V n)=
      spectralLinearResidual h (ν n) η (U n)-A n*U n-B n*V n := by
    simp only [spectralLinearResidual,spectralPolynomialResidual,zero_mul,sub_zero]
  have ht := (hL'.sub hAU).sub hBV
  change TendstoUniformlyOn
    (fun n z => (spectralLinearResidual h (ν n) η (U n)).eval z-
      (A n*U n).eval z-(B n*V n).eval z)
    (fun z => (spectralLinearResidual h ν₀ η U₀).eval z-0-0)
    atTop (Metric.closedBall (0 : ℂ) ε) at ht
  simpa only [he,eval_sub,sub_zero] using ht

theorem spectralOutgoing_normalized_residual_limit
    (νp νm : ℕ → ℂ) (νp₀ νm₀ η : ℂ)
    (hp : Tendsto νp atTop (𝓝 νp₀)) (hm : Tendsto νm atTop (𝓝 νm₀))
    (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k)))
    (hzero : ‖Q.coeff 0‖ < 1) (c : ℂ × ℂ) (j : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ R : ℕ → ℂ[X] × ℂ[X], ∃ R₀ : ℂ[X] × ℂ[X],
      (∀ n,
        (spectralPolynomialResidualPair (νp n) (νm n) η n (P n)
          (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j)).1=X^j*(R n).1 ∧
        (spectralPolynomialResidualPair (νp n) (νm n) η n (P n)
          (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j)).2=X^j*(R n).2) ∧
      (spectralPolynomialResidualPair νp₀ νm₀ η 1 0
        (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j)).1=X^j*R₀.1 ∧
      (spectralPolynomialResidualPair νp₀ νm₀ η 1 0
        (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j)).2=X^j*R₀.2 ∧
      TendstoUniformlyOn (fun n z => ((R n).1).eval z) (fun z => R₀.1.eval z)
        atTop (Metric.closedBall (0 : ℂ) ε) ∧
      TendstoUniformlyOn (fun n z => ((R n).2).eval z) (fun z => R₀.2.eval z)
        atTop (Metric.closedBall (0 : ℂ) ε) := by
  classical
  obtain ⟨ε,hε,hε1,hA,hB⟩ := spectralPolynomial_subunit_uniform_limit P Q d hdeg hP hzero
  let U := fun n => spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j
  let U₀ := spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j
  have hU := spectralOutgoingPolynomial_coefficient_limit νp νm νp₀ νm₀ η hp hm P Q d hdeg hP hzero c j
  have hUp := spectralPolynomialResidual_uniform_limit 1 η νp νp₀ hp
    (fun n => spectralDiagonalPolynomial n (P n)) (fun n => spectralCrossPolynomial n (P n))
    (fun n => (U n).1) (fun n => (U n).2) U₀.1 U₀.2 j ε hε1 hA hB
    (fun n => spectralOutgoingPolynomial_degree _ _ _ _ _ _ _)
    (spectralOutgoingPolynomial_degree _ _ _ _ _ _ _).1 (fun k => (hU k).1) (fun k => (hU k).2)
  have hUm := spectralPolynomialResidual_uniform_limit (-1) η νm νm₀ hm
    (fun n => Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial n (P n)))
    (fun n => Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial n (P n)))
    (fun n => (U n).2) (fun n => (U n).1) U₀.2 U₀.1 j ε hε1
    (spectralPolynomial_star_uniform_zero _ ε hA) (spectralPolynomial_star_uniform_zero _ ε hB)
    (fun n => ⟨(spectralOutgoingPolynomial_degree _ _ _ _ _ _ _).2,
      (spectralOutgoingPolynomial_degree _ _ _ _ _ _ _).1⟩)
    (spectralOutgoingPolynomial_degree _ _ _ _ _ _ _).2 (fun k => (hU k).2) (fun k => (hU k).1)
  have hd (n : ℕ) : ∃ R : ℂ[X] × ℂ[X],
      (spectralPolynomialResidualPair (νp n) (νm n) η n (P n) (U n)).1=X^j*R.1 ∧
      (spectralPolynomialResidualPair (νp n) (νm n) η n (P n) (U n)).2=X^j*R.2 := by
    obtain ⟨⟨R₁,h₁⟩,⟨R₂,h₂⟩⟩ := spectralOutgoingPolynomial_residual (νp n) (νm n) η n (P n) c j
    exact ⟨(R₁,R₂),h₁,h₂⟩
  choose R hR using hd
  obtain ⟨⟨R₁,h₁⟩,⟨R₂,h₂⟩⟩ := spectralOutgoingPolynomial_residual νp₀ νm₀ η 1 0 c j
  have hp0 : (spectralPolynomialResidualPair νp₀ νm₀ η 1 0 U₀).1=
      spectralLinearResidual 1 νp₀ η U₀.1 := by
    simp [spectralPolynomialResidualPair,spectralDiagonalPolynomial,spectralCrossPolynomial,
      spectralLinearResidual,spectralPolynomialResidual]
  have hm0 : (spectralPolynomialResidualPair νp₀ νm₀ η 1 0 U₀).2=
      spectralLinearResidual (-1) νm₀ η U₀.2 := by
    simp [spectralPolynomialResidualPair,spectralDiagonalPolynomial,spectralCrossPolynomial,
      spectralLinearResidual,spectralPolynomialResidual]
  have h₁' : spectralLinearResidual 1 νp₀ η U₀.1=X^j*R₁ := hp0.symm.trans h₁
  have h₂' : spectralLinearResidual (-1) νm₀ η U₀.2=X^j*R₂ := hm0.symm.trans h₂
  refine ⟨ε,hε,hε1,R,(R₁,R₂),hR,h₁,h₂,?_,?_⟩
  · apply radialPolynomial_quotient_uniform_limit
      (fun n => (spectralPolynomialResidualPair (νp n) (νm n) η n (P n) (U n)).1)
      (fun n => (R n).1) (spectralLinearResidual 1 νp₀ η U₀.1) R₁ j ε hε
      (fun n => (hR n).1) h₁'
    exact hUp
  · apply radialPolynomial_quotient_uniform_limit
      (fun n => (spectralPolynomialResidualPair (νp n) (νm n) η n (P n) (U n)).2)
      (fun n => (R n).2) (spectralLinearResidual (-1) νm₀ η U₀.2) R₂ j ε hε
      (fun n => (hR n).2) h₂'
    exact hUm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralResidualTailLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized residuals extend to a convergent family in the exact
bounded tail space used by the coupled correction inverse. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem spectralBoundedResidualAfter_limit (T ε : ℝ) (hT : Real.exp (-2*T) ≤ ε)
    (R : ℕ → ℂ[X] × ℂ[X]) (R₀ : ℂ[X] × ℂ[X])
    (hp : TendstoUniformlyOn (fun n z => (R n).1.eval z) (fun z => R₀.1.eval z)
      atTop (Metric.closedBall (0 : ℂ) ε))
    (hm : TendstoUniformlyOn (fun n z => (R n).2.eval z) (fun z => R₀.2.eval z)
      atTop (Metric.closedBall (0 : ℂ) ε)) :
    Tendsto (fun n => spectralBoundedResidualAfter T (R n)) atTop
      (𝓝 (spectralBoundedResidualAfter T R₀)) := by
  exact (boundedRadialResidualAfter_limit T ε hT (fun n => (R n).1) R₀.1 hp).prodMk_nhds
    (boundedRadialResidualAfter_limit T ε hT (fun n => (R n).2) R₀.2 hm)

theorem spectralBoundedResidualAfter_factor (T : ℝ) (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (U R : ℂ[X] × ℂ[X]) (j : ℕ)
    (hp : (spectralPolynomialResidualPair νp νm η m P U).1=X^j*R.1)
    (hm : (spectralPolynomialResidualPair νp νm η m P U).2=X^j*R.2)
    (t : ℝ) (ht : T ≤ t) :
    Real.exp (-(2*(j : ℝ))*t) •
      circularTailEvaluation (spectralBoundedResidualAfter T R) t=
        -circularPolynomialResidualJet νp νm η m P U t := by
  have h₁ := boundedRadialResidualAfter_factor T _ R.1 j hp t ht
  have h₂ := boundedRadialResidualAfter_factor T _ R.2 j hm t ht
  apply Prod.ext
  · simpa only [spectralBoundedResidualAfter,circularTailEvaluation,
      circularPolynomialResidualJet,Prod.smul_fst,Prod.fst_neg,Prod.neg_mk,neg_zero] using h₁
  · simpa only [spectralBoundedResidualAfter,circularTailEvaluation,
      circularPolynomialResidualJet,Prod.smul_snd,Prod.snd_neg,Prod.neg_mk,neg_zero] using h₂

theorem exists_spectralOutgoing_residual_tail_limit
    (νp νm : ℕ → ℂ) (νp₀ νm₀ η : ℂ)
    (hp : Tendsto νp atTop (𝓝 νp₀)) (hm : Tendsto νm atTop (𝓝 νm₀))
    (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k)))
    (hzero : ‖Q.coeff 0‖ < 1) (c : ℂ × ℂ) (j : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ r : ℕ → CircularTailSpace, ∃ r₀ : CircularTailSpace,
      Tendsto r atTop (𝓝 r₀) ∧
      (∀ n t, T ≤ t → Real.exp (-(2*(j : ℝ))*t) • circularTailEvaluation (r n) t=
        -circularPolynomialResidualJet (νp n) (νm n) η n (P n)
          (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j) t) ∧
      ∀ t, T ≤ t → Real.exp (-(2*(j : ℝ))*t) • circularTailEvaluation r₀ t=
        -circularPolynomialResidualJet νp₀ νm₀ η 1 0
          (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j) t := by
  obtain ⟨ε,hε,_hε1,R,R₀,hR,hR₀p,hR₀m,hRp,hRm⟩ :=
    spectralOutgoing_normalized_residual_limit νp νm νp₀ νm₀ η hp hm P Q d hdeg hP hzero c j
  have he : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ)<2)) using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    simp [neg_mul]
  obtain ⟨T,hT,hTe⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (he.eventually (gt_mem_nhds hε))).exists
  refine ⟨T,hT,(fun n => spectralBoundedResidualAfter T (R n)),
    spectralBoundedResidualAfter T R₀,
    spectralBoundedResidualAfter_limit T ε hTe.le R R₀ hRp hRm,?_,?_⟩
  · intro n t ht
    exact spectralBoundedResidualAfter_factor T (νp n) (νm n) η n (P n) _ (R n) j
      (hR n).1 (hR n).2 t ht
  · intro t ht
    exact spectralBoundedResidualAfter_factor T νp₀ νm₀ η 1 0 _ R₀ j hR₀p hR₀m t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForcingLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Assembly of the actual normalized forcing: the polynomial residual has
its free limit and the weighted coefficient error tends to zero. -/

open Filter Topology Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularCoefficientAction_real_smul (s : ℝ) (A B : ℂ) (z : E₄) :
    circularCoefficientAction ((s : ℂ)*A) ((s : ℂ)*B) z=
      s • circularCoefficientAction A B z := by
  apply Prod.ext <;> apply Prod.ext
  all_goals simp [circularCoefficientAction,Complex.real_smul,mul_assoc]

theorem boundedCircularCoefficientAction_factor (κ : ℝ) (νp νm η : ℂ) (m : ℕ)
    (q p : ℂ) (U : ℂ[X] × ℂ[X]) (A B : ℝ →ᵇ ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hA : A t=(Real.exp (κ*t) : ℂ)*
      (spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p))
    (hB : B t=(Real.exp (κ*t) : ℂ)*
      (spectralCrossCoefficient m q-spectralCrossCoefficient m p)) :
    Real.exp (-κ*t) •
      circularTailEvaluation (boundedCircularCoefficientAction A B (boundedCircularPolynomialJet U)) t=
        circularBoundedField νp νm η m q (circularPolynomialJet U t)-
          circularBoundedField νp νm η m p (circularPolynomialJet U t) := by
  rw [boundedCircularCoefficientAction_evaluation,boundedCircularPolynomialJet_eq U t ht,
    hA,hB,circularCoefficientAction_real_smul,smul_smul]
  have he : Real.exp (-κ*t)*Real.exp (κ*t)=1 := by
    rw [← Real.exp_add]
    simp
  rw [he,one_smul,circularBoundedField_coefficient_difference]

theorem exists_circular_normalized_forcing_limit
    (m : ℕ → ℕ) (hmTop : Tendsto m atTop atTop)
    (q p : ℕ → ℝ → ℂ) (hq : ∀ n, Continuous (q n)) (hp : ∀ n, Continuous (p n))
    (κ T ρ C : ℝ) (hT : 0 ≤ T) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (e : ℕ → ℝ →ᵇ ℂ)
    (he : ∀ᶠ n in atTop, 1 ≤ m n ∧ ‖e n‖ ≤ C ∧ ∀ t, T ≤ t →
      ‖q n t‖ ≤ ρ ∧ ‖p n t‖ ≤ ρ ∧
        q n t-p n t=(Real.exp (-κ*t) : ℂ)*e n t)
    (νp νm : ℕ → ℂ) (η : ℂ) (U : ℕ → ℂ[X] × ℂ[X]) (U₀ : ℂ[X] × ℂ[X])
    (hU : Tendsto (fun n => boundedCircularPolynomialJet (U n)) atTop
      (𝓝 (boundedCircularPolynomialJet U₀)))
    (r : ℕ → CircularTailSpace) (r₀ : CircularTailSpace) (hr : Tendsto r atTop (𝓝 r₀)) :
    ∃ f : ℕ → CircularTailSpace, Tendsto f atTop (𝓝 r₀) ∧
      ∀ᶠ n in atTop, ∀ t, T ≤ t → Real.exp (-κ*t) • circularTailEvaluation (f n) t=
        (circularBoundedField (νp n) (νm n) η (m n) (q n t) (circularPolynomialJet (U n) t)-
         circularBoundedField (νp n) (νm n) η (m n) (p n t) (circularPolynomialJet (U n) t))+
        Real.exp (-κ*t) • circularTailEvaluation (r n) t := by
  obtain ⟨A,B,hA,hB,hAB⟩ := exists_spectral_weighted_coefficient_limit_eventually
    m hmTop q p hq hp κ T ρ C hρ hρ1 hC e he
  let v := fun n => boundedCircularCoefficientAction (A n) (B n) (boundedCircularPolynomialJet (U n))
  have hv : Tendsto v atTop (𝓝 0) := boundedCircularCoefficientAction_tendsto_zero
    A B _ _ hA hB hU
  refine ⟨fun n => v n+r n,?_,?_⟩
  · simpa only [zero_add] using hv.add hr
  · filter_upwards [hAB] with n hn t ht
    change Real.exp (-κ*t) •
      (circularTailEvaluation (v n) t+circularTailEvaluation (r n) t)=_
    rw [smul_add]
    rw [boundedCircularCoefficientAction_factor κ (νp n) (νm n) η (m n)
      (q n t) (p n t) (U n) (A n) (B n) t (hT.trans ht)
      (hn t ht).1 (hn t ht).2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalForcingLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized forcing limit for the actual canonical nonlinear profile
and its finite outgoing spectral columns. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_canonical_circular_forcing_limit
    (ν m νp νm : ℕ → ℂ) (ν₀ m₀ νp₀ νm₀ η : ℂ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hp : Tendsto νp atTop (𝓝 νp₀)) (hn : Tendsto νm atTop (𝓝 νm₀))
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (j : ℕ) (hj : radialExteriorMatrixBound ν₀ < 2*(j : ℝ)) (c : ℂ × ℂ) :
    let P := fun n => radialExteriorExpansion (ν n) n (m n) j
    let U := fun n => spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j
    let U₀ := spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j
    ∃ T ρ : ℝ, 0 ≤ T ∧ L ≤ T ∧ 0 < ρ ∧ ρ < 1 ∧
      ∃ q : ℕ → ℝ →ᵇ ℂ, ∃ f : ℕ → CircularTailSpace, ∃ f₀ : CircularTailSpace,
        (∀ n t, ‖q n t‖ ≤ ρ) ∧ Tendsto f atTop (𝓝 f₀) ∧
        (∀ᶠ n in atTop, ∀ t, T ≤ t →
          q n t=(radialExteriorCanonical (ν n) n (m n) L t).1 ∧
          Real.exp (-(2*(j : ℝ))*t) • circularTailEvaluation (f n) t=
            (circularBoundedField (νp n) (νm n) η n (q n t) (circularPolynomialJet (U n) t)-
              circularBoundedField (νp n) (νm n) η n
                (radialExteriorPolynomialFunction (P n) t) (circularPolynomialJet (U n) t))-
              circularPolynomialResidualJet (νp n) (νm n) η n (P n) (U n) t) ∧
        ∀ t, T ≤ t → Real.exp (-(2*(j : ℝ))*t) • circularTailEvaluation f₀ t=
          -circularPolynomialResidualJet νp₀ νm₀ η 1 0 U₀ t := by
  intro P U U₀
  have hm01 : ‖m₀‖ < 1 := by linarith
  let Q := radialFreeExpansion ν₀ m₀ j
  have hP (k : ℕ) : Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k)) :=
    radialExteriorExpansion_coefficient_limit ν m ν₀ m₀ hν hm hm01 j k
  have hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ j :=
    Eventually.of_forall (fun n => radialExteriorExpansion_degree _ _ _ _)
  have hQ : ‖Q.coeff 0‖ < 1 := by simpa only [Q,radialFreeExpansion_constant] using hm01
  obtain ⟨T,ρ,C,hT,hLT,hρ,hρ1,hC,q,e,he,hq,hqe⟩ :=
    radialExteriorCanonical_bounded_remainder ν m ν₀ m₀ hν hm δ L hδ hsmall hX j hj
  obtain ⟨S,hS,r,r₀,hr,hres,hres₀⟩ := exists_spectralOutgoing_residual_tail_limit
    νp νm νp₀ νm₀ η hp hn P Q j hdeg (fun k _ => hP k) hQ c j
  let R := max T S
  have hR : 0 ≤ R := hT.trans (le_max_left _ _)
  have hdata : ∀ᶠ n in atTop, 1 ≤ n ∧ ‖e n‖ ≤ C ∧ ∀ t, R ≤ t →
      ‖q n t‖ ≤ ρ ∧ ‖radialExteriorPolynomialFunction (P n) t‖ ≤ ρ ∧
      q n t-radialExteriorPolynomialFunction (P n) t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e n t := by
    filter_upwards [hqe,eventually_ge_atTop 1] with n hen hn
    exact ⟨hn,he n,fun t ht => ⟨hq n t,(hen t ((le_max_left T S).trans ht)).2⟩⟩
  have hU : Tendsto (fun n => boundedCircularPolynomialJet (U n)) atTop
      (𝓝 (boundedCircularPolynomialJet U₀)) :=
    spectralOutgoing_bounded_jet_tendsto νp νm νp₀ νm₀ η hp hn P Q j hdeg
      (fun k _ => hP k) hQ c j
  obtain ⟨f,hf,hfr⟩ := exists_circular_normalized_forcing_limit
    (fun n => n) tendsto_id (fun n t => q n t)
    (fun n t => radialExteriorPolynomialFunction (P n) t)
    (fun n => (q n).continuous) (fun n => by unfold radialExteriorPolynomialFunction; fun_prop)
    (2*(j : ℝ)) R ρ C hR hρ hρ1 hC e hdata νp νm η U U₀ hU r r₀ hr
  refine ⟨R,ρ,hR,hLT.trans (le_max_left _ _),hρ,hρ1,q,f,r₀,hq,hf,?_,?_⟩
  · filter_upwards [hqe,hfr] with n hqn hfn t ht
    refine ⟨(hqn t ((le_max_left T S).trans ht)).1,?_⟩
    simpa only [hres n t ((le_max_right T S).trans ht),sub_eq_add_neg] using hfn t ht
  · intro t ht
    exact hres₀ t ((le_max_right T S).trans ht)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCorrectionLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual weighted correction resolvent follows from
operator-norm convergence of its coefficient field and invertibility at the
free limit. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "End₄" => CircularTailSpace →L[ℂ] CircularTailSpace

theorem spectralCorrectionInverse_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (B : ℕ → E →L[ℂ] E) (B₀ : E →L[ℂ] E)
    (hB : Tendsto B atTop (𝓝 B₀)) (hu : IsUnit (1-T*B₀)) :
    Tendsto (fun n => Ring.inverse (1-T*B n)) atTop (𝓝 (Ring.inverse (1-T*B₀))) := by
  have hi : ContinuousAt (Ring.inverse : (E →L[ℂ] E) → E →L[ℂ] E) (1-T*B₀) := by
    simpa only [hu.unit_spec] using NormedRing.inverse_continuousAt hu.unit
  exact hi.tendsto.comp (tendsto_const_nhds.sub (tendsto_const_nhds.mul hB))

theorem circularCorrection_free_tendsto (κ : ℝ) (hκ : 0 < κ)
    (νp νm : ℕ → ℂ) (μp μm η : ℂ)
    (hp : Tendsto νp atTop (𝓝 μp)) (hn : Tendsto νm atTop (𝓝 μm))
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n) (q : ℕ → ℝ →ᵇ ℂ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hq : ∀ᶠ n in atTop, ∀ t,
      ‖spectralDiagonalCoefficient (m n) (q n t)‖+‖spectralCrossCoefficient (m n) (q n t)‖ ≤ δ n)
    (hgap : circularFieldBound μp μm η 1 ‖(0 : ℝ →ᵇ ℂ)‖ < κ)
    (r : ℕ → CircularTailSpace) (r₀ : CircularTailSpace) (hr : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun n =>
      Ring.inverse (1-circularTailCLM κ hκ*circularFieldOperator (νp n) (νm n) η (m n) (hm n) (q n))
        (circularTailCLM κ hκ (r n))) atTop
      (𝓝 (Ring.inverse (1-circularTailCLM κ hκ*circularFieldOperator μp μm η 1 (by omega) 0)
        (circularTailCLM κ hκ r₀))) := by
  let : NormedAddCommGroup CircularTailSpace := inferInstance
  let : NormedSpace ℂ CircularTailSpace := inferInstance
  let : CompleteSpace CircularTailSpace := inferInstance
  have hB := circularFieldOperator_free_tendsto νp νm μp μm η hp hn m hm q δ hδ hδ0 hq
  have hi := spectralCorrectionInverse_tendsto (circularTailCLM κ hκ) _ _ hB
    (circularCorrection_isUnit κ hκ μp μm η 1 (by omega) 0 hgap)
  have he : Continuous (fun p : End₄ × CircularTailSpace => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact he.continuousAt.tendsto.comp
    (hi.prodMk_nhds ((circularTailCLM κ hκ).continuous.continuousAt.tendsto.comp hr))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCorrectionEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The converging inverse defines actual ODE corrections. Only invertibility
is needed, so the equation persists under the operator-norm limit argument. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem spectralCorrectionInverse_equation (T B : E →L[ℂ] E)
    (hu : IsUnit (1-T*B)) (r : E) :
    let v := Ring.inverse (1-T*B) (T r)
    v=T (B v+r) := by
  intro v
  have he := congrArg (fun A : E →L[ℂ] E => A (T r)) (Ring.mul_inverse_cancel _ hu)
  change v-T (B v)=T r at he
  rw [map_add]
  simpa only [add_comm] using sub_eq_iff_eq_add.mp he

theorem spectralCorrectionInverse_eventually_unit (T : E →L[ℂ] E)
    (B : ℕ → E →L[ℂ] E) (B₀ : E →L[ℂ] E)
    (hB : Tendsto B atTop (𝓝 B₀)) (hu : IsUnit (1-T*B₀)) :
    ∀ᶠ n in atTop, IsUnit (1-T*B n) := by
  have hD : Tendsto (fun n => 1-T*B n) atTop (𝓝 (1-T*B₀)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hB)
  exact hD.eventually (Units.isOpen.mem_nhds hu)

end

theorem circularInverseCorrection_hasDerivAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (r : CircularTailSpace)
    (hu : IsUnit (1-circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q)) (t : ℝ) :
    let v := Ring.inverse (1-circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q)
      (circularTailCLM κ hκ r)
    HasDerivAt (circularTailEvaluation v)
      (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
        circularBoundedField νp νm η m (q t) (circularTailEvaluation v t)+
        circularTailEvaluation r t) t := by
  let : NormedAddCommGroup CircularTailSpace := inferInstance
  let : NormedSpace ℂ CircularTailSpace := inferInstance
  let : CompleteSpace CircularTailSpace := inferInstance
  intro v
  let B := circularFieldOperator νp νm η m hm q
  have hv : circularTail κ hκ (B v+r)=v :=
    (spectralCorrectionInverse_equation (circularTailCLM κ hκ) B hu r).symm
  have hd := circularTail_hasDerivAt κ hκ (B v+r) t
  dsimp only at hd
  rw [hv] at hd
  apply hd.congr_deriv
  have he := circularFieldOperator_evaluation νp νm η m hm q v t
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingJetLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the complete finite-expansion plus correction
jets on the exterior half-line. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularUnweight_uniform_limit (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ℕ → CircularTailSpace) (w : CircularTailSpace) (hv : Tendsto v atTop (𝓝 w)) :
    TendstoUniformlyOn (fun n => circularUnweight κ (v n)) (circularUnweight κ w)
      atTop (Ici (0 : ℝ)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm,dist_eq_norm]
  change ‖Real.exp (-κ*t) • circularTailEvaluation (v n) t-
    Real.exp (-κ*t) • circularTailEvaluation w t‖ < ε
  have he : Real.exp (-κ*t) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have ht0 : 0 ≤ t := ht
    nlinarith)
  have hd : circularTailEvaluation (v n) t-circularTailEvaluation w t=
      circularTailEvaluation (v n-w) t := rfl
  rw [← smul_sub,hd,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact ((mul_le_mul_of_nonneg_left (circularTailEvaluation_norm (v n-w) t)
    (Real.exp_nonneg _)).trans (mul_le_of_le_one_left (norm_nonneg _) he)).trans_lt hn

theorem circularPolynomialJet_uniform_limit (U : ℕ → ℂ[X] × ℂ[X]) (V : ℂ[X] × ℂ[X]) (d : ℕ)
    (hdeg : ∀ n, (U n).1.natDegree ≤ d ∧ (U n).2.natDegree ≤ d)
    (hV : V.1.natDegree ≤ d ∧ V.2.natDegree ≤ d)
    (hU : ∀ k, Tendsto (fun n => (U n).1.coeff k) atTop (𝓝 (V.1.coeff k)) ∧
      Tendsto (fun n => (U n).2.coeff k) atTop (𝓝 (V.2.coeff k))) :
    TendstoUniformlyOn (fun n => circularPolynomialJet (U n)) (circularPolynomialJet V)
      atTop (Ici (0 : ℝ)) := by
  have hp := radialPolynomialJet_uniform_limit (fun n => (U n).1) V.1 d
    (Eventually.of_forall (fun n => (hdeg n).1)) hV.1 (fun k _ => (hU k).1)
  have hm := radialPolynomialJet_uniform_limit (fun n => (U n).2) V.2 d
    (Eventually.of_forall (fun n => (hdeg n).2)) hV.2 (fun k _ => (hU k).2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hp) ε hε,
    (Metric.tendstoUniformlyOn_iff.mp hm) ε hε] with n hpn hmn t ht
  exact max_lt (hpn t ht) (hmn t ht)

theorem spectralOutgoing_corrected_jet_uniform_limit
    (νp νm : ℕ → ℂ) (νp₀ νm₀ η : ℂ)
    (hp : Tendsto νp atTop (𝓝 νp₀)) (hm : Tendsto νm atTop (𝓝 νm₀))
    (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d)
    (hP : ∀ k, k ≤ d → Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k)))
    (hzero : ‖Q.coeff 0‖ < 1) (c : ℂ × ℂ) (j : ℕ)
    (κ : ℝ) (hκ : 0 ≤ κ) (v : ℕ → CircularTailSpace) (w : CircularTailSpace)
    (hv : Tendsto v atTop (𝓝 w)) :
    TendstoUniformlyOn
      (fun n t => circularPolynomialJet (spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j) t+
        circularUnweight κ (v n) t)
      (fun t => circularPolynomialJet (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j) t+
        circularUnweight κ w t) atTop (Ici (0 : ℝ)) := by
  have hU := circularPolynomialJet_uniform_limit
    (fun n => spectralOutgoingPolynomial (νp n) (νm n) η n (P n) c j)
    (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j) j
    (fun n => spectralOutgoingPolynomial_degree _ _ _ _ _ _ _)
    (spectralOutgoingPolynomial_degree _ _ _ _ _ _ _)
    (spectralOutgoingPolynomial_coefficient_limit νp νm νp₀ νm₀ η hp hm P Q d hdeg hP hzero c j)
  exact hU.add (circularUnweight_uniform_limit κ hκ v w hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralInverseOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The inverse-defined corrections are actual outgoing ODE solutions; their
norm convergence gives convergence of the complete columns. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularInversePolynomial_hasDerivAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (r : CircularTailSpace)
    (hu : IsUnit (1-circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q))
    (t : ℝ)
    (hr : Real.exp (-κ*t) • circularTailEvaluation r t=
      (circularBoundedField νp νm η m (q t) (circularPolynomialJet U t)-
       circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
         (circularPolynomialJet U t))-circularPolynomialResidualJet νp νm η m P U t) :
    let v := circularInverseCorrection κ hκ νp νm η m hm q r
    HasDerivAt (fun s => circularPolynomialJet U s+circularUnweight κ v s)
      (circularLeadingField t (circularPolynomialJet U t+circularUnweight κ v t)+
        circularBoundedField νp νm η m (q t)
          (circularPolynomialJet U t+circularUnweight κ v t)) t := by
  intro v
  apply circularPolynomial_corrected νp νm η m P U (circularUnweight κ v) (q t) t
  have hd := circularInverseCorrection_hasDerivAt κ hκ νp νm η m hm q r hu t
  have hw := circularUnweight_hasDerivAt κ t νp νm η m (q t) v
    (circularTailEvaluation r t) hd
  simpa only [hr,add_sub_assoc] using hw

theorem circularInverseCorrection_free_tendsto (κ : ℝ) (hκ : 0 < κ)
    (νp νm : ℕ → ℂ) (μp μm η : ℂ)
    (hp : Tendsto νp atTop (𝓝 μp)) (hn : Tendsto νm atTop (𝓝 μm))
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n) (q : ℕ → ℝ →ᵇ ℂ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hq : ∀ᶠ n in atTop, ∀ t,
      ‖spectralDiagonalCoefficient (m n) (q n t)‖+‖spectralCrossCoefficient (m n) (q n t)‖ ≤ δ n)
    (hgap : circularFieldBound μp μm η 1 ‖(0 : ℝ →ᵇ ℂ)‖ < κ)
    (r : ℕ → CircularTailSpace) (r₀ : CircularTailSpace) (hr : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun n => circularInverseCorrection κ hκ (νp n) (νm n) η (m n) (hm n) (q n) (r n))
      atTop (𝓝 (circularInverseCorrection κ hκ μp μm η 1 (by omega) 0 r₀)) := by
  unfold circularInverseCorrection
  exact circularCorrection_free_tendsto κ hκ νp νm μp μm η hp hn m hm q δ hδ hδ0 hq hgap r r₀ hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSubunitFieldLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The elementary contraction bound also converges on a fixed subunit
profile ball, so the limiting gap holds for every sufficiently large power. -/

open Filter Topology
namespace DefocusingNLS

theorem circularFieldBound_subunit_tendsto (νp νm : ℕ → ℂ) (μp μm η : ℂ)
    (hp : Tendsto νp atTop (𝓝 μp)) (hm : Tendsto νm atTop (𝓝 μm))
    (m : ℕ → ℕ) (hmTop : Tendsto m atTop atTop)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n => circularFieldBound (νp n) (νm n) η (m n) ρ) atTop
      (𝓝 (circularFieldBound μp μm η 1 0)) := by
  have h1 := ((hp.const_mul 2).add_const 10).norm
  have h2 := ((hm.const_mul 2).add_const 10).norm
  have h3 := ((hp.mul (hp.add_const 10)).sub_const η).norm
  have h4 := ((hm.mul (hm.add_const 10)).sub_const η).norm
  have h5 := (spectralSubunitCoefficient_decay ρ hρ hρ1).comp hmTop
  simpa only [Function.comp_def,circularFieldBound,pow_succ,pow_zero,zero_mul,mul_zero,add_zero]
    using ((((h1.const_add 1).add h2).add h3).add h4).add h5

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalSolutionLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual outgoing solutions along the singular profile limit. The finite
initial indices are immaterial; the same weighted inverse supplies the
solutions and their convergence. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_canonical_circular_solution_limit
    (ν m νp νm : ℕ → ℂ) (ν₀ m₀ νp₀ νm₀ η : ℂ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hp : Tendsto νp atTop (𝓝 νp₀)) (hn : Tendsto νm atTop (𝓝 νm₀))
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (j : ℕ) (hj : radialExteriorMatrixBound ν₀ < 2*(j : ℝ))
    (hgap : circularFieldBound νp₀ νm₀ η 1 0 < 2*(j : ℝ)) (c : ℂ × ℂ) :
    let U := fun n => spectralOutgoingPolynomial (νp n) (νm n) η n
      (radialExteriorExpansion (ν n) n (m n) j) c j
    let U₀ := spectralOutgoingPolynomial νp₀ νm₀ η 1 0 c j
    ∃ T ρ : ℝ, 0 ≤ T ∧ L ≤ T ∧ 0 < ρ ∧ ρ < 1 ∧
      ∃ v : ℕ → CircularTailSpace, ∃ w : CircularTailSpace,
        Tendsto v atTop (𝓝 w) ∧
        let Y := fun n t => circularPolynomialJet (U n) t+circularUnweight (2*(j : ℝ)) (v n) t
        let Y₀ := fun t => circularPolynomialJet U₀ t+circularUnweight (2*(j : ℝ)) w t
        TendstoUniformlyOn Y Y₀ atTop (Ici (0 : ℝ)) ∧
        (∀ n, Tendsto (Y n) atTop (𝓝 ((c.1,0),(c.2,0)))) ∧
        Tendsto Y₀ atTop (𝓝 ((c.1,0),(c.2,0))) ∧
        (∀ᶠ n in atTop, circularFieldBound (νp n) (νm n) η n ρ < 2*(j : ℝ) ∧
          ∀ t, T ≤ t → ‖(radialExteriorCanonical (ν n) n (m n) L t).1‖ ≤ ρ ∧
            HasDerivAt (Y n)
              (circularLeadingField t (Y n t)+circularBoundedField (νp n) (νm n) η n
                (radialExteriorCanonical (ν n) n (m n) L t).1 (Y n t)) t) ∧
        ∀ t, T ≤ t → HasDerivAt Y₀
          (circularLeadingField t (Y₀ t)+circularBoundedField νp₀ νm₀ η 1 0 (Y₀ t)) t := by
  intro U U₀
  let κ := 2*(j : ℝ)
  have hκ : 0 < κ := (radialExteriorMatrixBound_pos ν₀).trans hj
  obtain ⟨T,ρ,hT,hLT,hρ,hρ1,q,f,f₀,hqb,hf,hdata,hfree⟩ :=
    exists_canonical_circular_forcing_limit ν m νp νm ν₀ m₀ νp₀ νm₀ η
      hν hm hp hn δ L hδ hsmall hX j hj c
  let N := fun n : ℕ => max 1 n
  have hN (n : ℕ) : 1 ≤ N n := le_max_left _ _
  have hNlim : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => le_max_right 1 n) tendsto_id
  let ε := fun n => (2*(N n : ℝ)+1)*ρ^(2*N n)
  have hε (n : ℕ) : 0 ≤ ε n := by dsimp [ε] <;> positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := (spectralSubunitCoefficient_decay ρ hρ.le hρ1).comp hNlim
  have hcoeff : ∀ᶠ n in atTop, ∀ t,
      ‖spectralDiagonalCoefficient (N n) (q n t)‖+
        ‖spectralCrossCoefficient (N n) (q n t)‖ ≤ ε n :=
    Eventually.of_forall (fun n t => spectralCoefficient_subunit_bound (N n) (hN n) _ ρ (hqb n t))
  let v := fun n => circularInverseCorrection κ hκ (νp n) (νm n) η (N n) (hN n) (q n) (f n)
  let w := circularInverseCorrection κ hκ νp₀ νm₀ η 1 (by omega) 0 f₀
  have hgap' : circularFieldBound νp₀ νm₀ η 1 ‖(0 : ℝ →ᵇ ℂ)‖ < κ := by
    simpa only [norm_zero] using hgap
  have hv : Tendsto v atTop (𝓝 w) := circularInverseCorrection_free_tendsto κ hκ
    νp νm νp₀ νm₀ η hp hn N hN q ε hε hε0 hcoeff hgap' f f₀ hf
  have hu₀ := circularCorrection_isUnit κ hκ νp₀ νm₀ η 1 (by omega) 0 hgap'
  have hB := circularFieldOperator_free_tendsto νp νm νp₀ νm₀ η hp hn N hN q ε hε hε0 hcoeff
  have hu := spectralCorrectionInverse_eventually_unit (circularTailCLM κ hκ) _ _ hB hu₀
  have hm01 : ‖m₀‖ < 1 := by linarith
  let P := fun n => radialExteriorExpansion (ν n) n (m n) j
  let Q := radialFreeExpansion ν₀ m₀ j
  have hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ j :=
    Eventually.of_forall (fun _ => radialExteriorExpansion_degree _ _ _ _)
  have hP (k : ℕ) : Tendsto (fun n => (P n).coeff k) atTop (𝓝 (Q.coeff k)) :=
    radialExteriorExpansion_coefficient_limit ν m ν₀ m₀ hν hm hm01 j k
  have hQ : ‖Q.coeff 0‖ < 1 := by simpa only [Q,radialFreeExpansion_constant] using hm01
  have hgaps : ∀ᶠ n in atTop, circularFieldBound (νp n) (νm n) η n ρ < κ :=
    (circularFieldBound_subunit_tendsto νp νm νp₀ νm₀ η hp hn (fun n => n)
      tendsto_id ρ hρ.le hρ1).eventually (gt_mem_nhds hgap)
  refine ⟨T,ρ,hT,hLT,hρ,hρ1,v,w,hv,?_,?_,?_,?_,?_⟩
  · exact spectralOutgoing_corrected_jet_uniform_limit νp νm νp₀ νm₀ η hp hn
      P Q j hdeg (fun k _ => hP k) hQ c j κ hκ.le v w hv
  · intro n
    have hh := (circularPolynomialJet_tendsto (U n)).add (circularUnweight_tendsto κ hκ (v n))
    have hc : (U n).1.coeff 0=c.1 ∧ (U n).2.coeff 0=c.2 :=
      spectralOutgoingPolynomial_constant (νp n) (νm n) η n (P n) c j
    simpa only [hc.1,hc.2,add_zero] using hh
  · have hh := (circularPolynomialJet_tendsto U₀).add (circularUnweight_tendsto κ hκ w)
    have hc := spectralOutgoingPolynomial_constant νp₀ νm₀ η 1 0 c j
    simpa only [U₀,hc.1,hc.2,add_zero] using hh
  · filter_upwards [hdata,hu,hgaps,eventually_ge_atTop 1] with n hd hun hg hnn
    refine ⟨hg,?_⟩
    intro t ht
    refine ⟨?_,?_⟩
    · rw [← (hd t ht).1]
      exact hqb n t
    have hNeq : N n=n := max_eq_right hnn
    have hun' : IsUnit (1-circularTailCLM κ hκ*circularFieldOperator (νp n) (νm n) η n hnn (q n)) := by
      simpa only [hNeq] using hun
    have hd' := circularInversePolynomial_hasDerivAt κ hκ (νp n) (νm n) η n hnn (q n)
      (P n) (U n) (f n) hun' t (hd t ht).2
    have hvn : v n=circularInverseCorrection κ hκ (νp n) (νm n) η n hnn (q n) (f n) := by
      simp only [v,hNeq]
    rw [← hvn] at hd'
    simpa only [(hd t ht).1] using hd'
  · intro t ht
    have hr : Real.exp (-κ*t) • circularTailEvaluation f₀ t=
        (circularBoundedField νp₀ νm₀ η 1 0 (circularPolynomialJet U₀ t)-
         circularBoundedField νp₀ νm₀ η 1 (radialExteriorPolynomialFunction 0 t)
          (circularPolynomialJet U₀ t))-circularPolynomialResidualJet νp₀ νm₀ η 1 0 U₀ t := by
      simpa only [radialExteriorPolynomialFunction,
        eval_zero,sub_self,zero_sub] using hfree t ht
    exact circularInversePolynomial_hasDerivAt κ hκ νp₀ νm₀ η 1 (by omega) 0 0 U₀ f₀ hu₀ t hr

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralColumnIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A column constructed at one fixed sufficient order is the canonical
all-orders column on their common exterior ray. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circular_expansion_matches_allOrders
    (ν νp νm η b : ℂ) (n : ℕ) (hn : 1 ≤ n) (c : ℂ × ℂ)
    (j : ℕ) (v : CircularTailSpace) (M T : ℝ) (hT : 0 ≤ T)
    (q : ℝ → ℂ) (Z W : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η n (q t) (Z t)) t)
    (hW : ∀ t, T ≤ t → HasDerivAt W
      (circularLeadingField t (W t)+circularBoundedField νp νm η n (q t) (W t)) t)
    (heZ : ∀ t, T ≤ t → Z t=circularPolynomialJet
      (spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b j) c j) t+
        circularUnweight (2*(j : ℝ)) v t)
    (heW : ∀ J : ℕ, ∃ k : ℕ, J ≤ k ∧ ∃ w : CircularTailSpace, ∀ t, 0 ≤ t →
      W t=circularPolynomialJet
        (spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b k) c k) t+
          circularUnweight (2*(k : ℝ)) w t)
    (hgap : circularFieldBound νp νm η n M < 2*(j : ℝ)) :
    ∀ t, T ≤ t → Z t=W t := by
  obtain ⟨k,hjk,w,hw⟩ := heW j
  have heq := circular_outgoing_orders_unique ν νp νm η b n hn c j k hjk v w M T q Z W
    hq hZ hW heZ (fun t ht => hw t (hT.trans ht)) hgap
  simpa only [max_eq_left hT] using heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAllOrders
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! One exact outgoing solution realizes every sufficiently accurate profile expansion. -/

open Polynomial Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_circular_allOrders (ν νp νm η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (c : ℂ × ℂ) (q : ℝ →ᵇ ℂ)
    (hP : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ e : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
      q t-radialExteriorPolynomialFunction (radialExteriorExpansion ν n b j) t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t) :
    ∃ Y : ℝ → E₄,
      (∀ t, 0 ≤ t → HasDerivAt Y
        (circularLeadingField t (Y t)+circularBoundedField νp νm η n (q t) (Y t)) t) ∧
      Tendsto Y atTop (nhds ((c.1,0),(c.2,0))) ∧
      ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
        Y t=circularPolynomialJet (spectralOutgoingPolynomial νp νm η n
          (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t := by
  let C := circularFieldBound νp νm η n ‖q‖
  obtain ⟨N,hN⟩ := exists_nat_gt (C+1)
  have hgap (j : ℕ) (hj : N ≤ j) : C < 2*(j : ℝ) := by
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    have hpos : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  obtain ⟨j₀,hNj₀,e₀,he₀⟩ := hP N
  let P₀ := radialExteriorExpansion ν n b j₀
  let U₀ := spectralOutgoingPolynomial νp νm η n P₀ c j₀
  obtain ⟨v₀,hv₀⟩ := exists_circular_outgoing_expansion νp νm η n hn P₀ c j₀ ‖q‖ q
    q.continuous q.norm_coe_le_norm (hgap j₀ hNj₀) e₀ he₀
  let Y₀ := fun t => circularPolynomialJet U₀ t+circularUnweight (2*(j₀ : ℝ)) v₀ t
  have hlim : Tendsto Y₀ atTop (nhds ((c.1,0),(c.2,0))) := by
    have hjpos : 0 < 2*(j₀ : ℝ) := lt_of_le_of_lt
      (circularFieldBound_nonneg νp νm η n ‖q‖) (hgap j₀ hNj₀)
    have hl := (circularPolynomialJet_tendsto U₀).add
      (circularUnweight_tendsto (2*(j₀ : ℝ)) hjpos v₀)
    have hc := spectralOutgoingPolynomial_constant νp νm η n P₀ c j₀
    simpa only [Y₀,U₀,hc.1,hc.2,add_zero] using hl
  refine ⟨Y₀,hv₀,hlim,?_⟩
  intro J
  obtain ⟨j,hj,e,he⟩ := hP (max J j₀)
  have hj₀j : j₀ ≤ j := (le_max_right _ _).trans hj
  have hNj : N ≤ j := hNj₀.trans hj₀j
  let P := radialExteriorExpansion ν n b j
  let U := spectralOutgoingPolynomial νp νm η n P c j
  obtain ⟨v,hv⟩ := exists_circular_outgoing_expansion νp νm η n hn P c j ‖q‖ q
    q.continuous q.norm_coe_le_norm (hgap j hNj) e he
  let Y := fun t => circularPolynomialJet U t+circularUnweight (2*(j : ℝ)) v t
  have hsame := circular_outgoing_orders_unique ν νp νm η b n hn c j₀ j hj₀j v₀ v
    ‖q‖ 0 q Y₀ Y (fun t _ => q.norm_coe_le_norm t) hv₀ hv
    (fun _ _ => rfl) (fun _ _ => rfl) (hgap j₀ hNj₀)
  refine ⟨j,(le_max_left _ _).trans hj,v,?_⟩
  intro t ht
  exact hsame t (by simpa only [max_self] using ht)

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
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing columns are locally holomorphic on every contracting parameter region. -/

open Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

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

theorem exists_holomorphic_circular_outgoing (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (hj : 0 < j)
    (q e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t-radialExteriorPolynomialFunction P t=
      (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ z, circularFieldBound (νp-2*z) (νm-2*z) η m ‖q‖ < 2*(j : ℝ) →
        ∀ t, AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      (∀ lam, circularFieldBound (νp-2*lam) (νm-2*lam) η m ‖q‖ < 2*(j : ℝ) →
        ∀ t, 0 ≤ t → HasDerivAt (Y lam)
          (circularLeadingField t (Y lam t)+
            circularBoundedField (νp-2*lam) (νm-2*lam) η m (q t) (Y lam t)) t) ∧
      (∀ lam, Tendsto (Y lam) atTop (nhds ((c.1,0),(c.2,0)))) ∧
      (∀ lam, ∃ v : CircularTailSpace, ∀ t,
        Y lam t=circularPolynomialJet
          (spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η m P c j) t+
          circularUnweight (2*(j : ℝ)) v t) := by
  let κ : ℝ := 2*(j : ℝ)
  have hκ : 0 < κ := by dsimp [κ] <;> positivity
  obtain ⟨A,B,hAB⟩ := exists_bounded_normalized_coefficients m κ q (boundedRadialPolynomial P) e (by
    intro t ht
    simpa only [boundedRadialPolynomial_nonneg P t ht] using hqe t ht)
  let r := spectralAnalyticTailData νp νm η m P c j A B
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  let U := fun lam => spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η m P c j
  let Y := fun lam t => circularPolynomialJet (U lam) t+circularUnweight κ (v lam) t
  refine ⟨Y,?_,?_,?_,?_⟩
  · intro z hz t
    have hp : AnalyticAt ℂ (fun lam : ℂ => νp-2*lam) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hn : AnalyticAt ℂ (fun lam : ℂ => νm-2*lam) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hv : AnalyticAt ℂ v z := circularResolvedCorrection_analyticAt κ hκ
      νp νm η m hm q r z (spectralAnalyticTailData_analyticAt νp νm η m P c j A B z) hz
    exact (spectralPolynomialJet_analyticAt _ _ η m P c j z t hp hn).add
      (circularUnweight_analyticAt κ t v z hv)
  · intro lam hlam t ht
    apply circularPolynomial_corrected (νp-2*lam) (νm-2*lam) η m P (U lam)
      (circularUnweight κ (v lam)) (q t) t
    have hd := circularResolvedCorrection_hasDerivAt κ hκ νp νm η m hm q r lam hlam t
    have hu := circularUnweight_hasDerivAt κ t (νp-2*lam) (νm-2*lam) η m (q t)
      (v lam) (circularTailEvaluation (r lam) t) hd
    have hr := spectralAnalyticTailData_normalized νp νm η m P c j A B q hAB lam t ht
    change Real.exp (-κ*t) • circularTailEvaluation (r lam) t=_ at hr
    simpa only [hr,add_sub_assoc] using hu
  · intro lam
    have hc := spectralOutgoingPolynomial_constant (νp-2*lam) (νm-2*lam) η m P c j
    have hlim := (circularPolynomialJet_tendsto (U lam)).add (circularUnweight_tendsto κ hκ (v lam))
    simpa only [U,hc.1,hc.2,add_zero] using hlim
  · intro lam
    exact ⟨v lam,fun _ => rfl⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicAllOrders
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local holomorphy of the single outgoing solution realizing all asymptotic orders. -/

open Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_holomorphic_circular_allOrders (ν νp νm η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (c : ℂ × ℂ) (q : ℝ →ᵇ ℂ)
    (hP : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ e : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
      q t-radialExteriorPolynomialFunction (radialExteriorExpansion ν n b j) t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ lam t, 0 ≤ t → HasDerivAt (Y lam)
        (circularLeadingField t (Y lam t)+
          circularBoundedField (νp-2*lam) (νm-2*lam) η n (q t) (Y lam t)) t) ∧
      (∀ lam, Tendsto (Y lam) atTop (nhds ((c.1,0),(c.2,0)))) ∧
      (∀ z t, 0 ≤ t → AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      (∀ lam J, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
        Y lam t=circularPolynomialJet
          (spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η n
            (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t) := by
  choose Y hY hlim hE using fun lam =>
    exists_circular_allOrders ν (νp-2*lam) (νm-2*lam) η b n hn c q hP
  refine ⟨Y,hY,hlim,?_,hE⟩
  intro z t ht
  let C := circularFieldBound (νp-2*z) (νm-2*z) η n ‖q‖
  have hC : 0 ≤ C := circularFieldBound_nonneg _ _ _ _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (C+1)
  obtain ⟨j,hNj,e,he⟩ := hP N
  have hNj' : (N : ℝ) ≤ j := by exact_mod_cast hNj
  have hj : 0 < j := by
    have hj' : (0 : ℝ) < j := by linarith
    exact_mod_cast hj'
  have hgap : C < 2*(j : ℝ) := by linarith
  obtain ⟨W,hWa,hWd,_hWlim,hWe⟩ := exists_holomorphic_circular_outgoing
    νp νm η n hn (radialExteriorExpansion ν n b j) c j hj q e he
  apply (hWa z hgap t).congr
  have hcont : Continuous (fun lam : ℂ => circularFieldBound (νp-2*lam) (νm-2*lam) η n ‖q‖) := by
    unfold circularFieldBound
    fun_prop
  have hevent : ∀ᶠ lam in nhds z,
      circularFieldBound (νp-2*lam) (νm-2*lam) η n ‖q‖ < 2*(j : ℝ) :=
    hcont.continuousAt.eventually (gt_mem_nhds hgap)
  filter_upwards [hevent] with lam hlam
  obtain ⟨k,hjk,w,hw⟩ := hE lam j
  obtain ⟨v,hv⟩ := hWe lam
  have hsame := circular_outgoing_orders_unique ν (νp-2*lam) (νm-2*lam) η b n hn
    c j k hjk v w ‖q‖ 0 q (W lam) (Y lam)
    (fun s _ => q.norm_coe_le_norm s) (hWd lam hlam) (hY lam)
    (fun s _ => hv s) hw hlam
  exact hsame t (by simpa only [max_self] using ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Applying the all-order slow-column construction to the canonical nonlinear profile. -/

open Polynomial Filter Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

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

theorem canonical_holomorphic_circular_allOrders (ν νp νm η b : ℂ)
    (n : ℕ) (hn : 1 ≤ n) (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ lam t, 0 ≤ t → HasDerivAt (Y lam)
        (circularLeadingField t (Y lam t)+circularBoundedField (νp-2*lam) (νm-2*lam) η n
          (radialExteriorCanonical ν n b L t).1 (Y lam t)) t) ∧
      (∀ lam, Tendsto (Y lam) atTop (nhds ((c.1,0),(c.2,0)))) ∧
      (∀ z t, 0 ≤ t → AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      (∀ lam J, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
        Y lam t=circularPolynomialJet
          (spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η n
            (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t) := by
  obtain ⟨q,hq,hP⟩ := canonical_circular_expansion_data ν b n L hX hb
  obtain ⟨Y,hY,hlim,ha,he⟩ := exists_holomorphic_circular_allOrders ν νp νm η b n hn c q hP
  refine ⟨Y,?_,hlim,ha,he⟩
  intro lam t ht
  simpa only [hq t ht] using hY lam t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingCanonicalSelection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Choose canonical holomorphic columns independently of the spectral parameter. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialShooting_exists_canonical_column (z : ℕ → ProfileMatchingBall)
    (ell : ℕ) (c : ℂ × ℂ) :
    ∃ Y : ℕ → ℂ → ℝ → E₄, ∀ᶠ n in atTop,
      IsCanonicalHolomorphicColumn (radialShootingNu n (z n))
        ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z n)) n
        (Real.log innerBoundaryRadius) c (Y n) := by
  classical
  have hex (n : ℕ) : ∃ Y : ℂ → ℝ → E₄,
      (1 ≤ n ∧ HasRadialExterior (radialShootingNu n (z n)) n
        (radialShootingM (z n)) (Real.log innerBoundaryRadius)) →
      IsCanonicalHolomorphicColumn (radialShootingNu n (z n))
        ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z n)) n
        (Real.log innerBoundaryRadius) c Y := by
    by_cases h : 1 ≤ n ∧ HasRadialExterior (radialShootingNu n (z n)) n
        (radialShootingM (z n)) (Real.log innerBoundaryRadius)
    · obtain ⟨Y,hY⟩ := canonical_holomorphic_circular_allOrders
        (radialShootingNu n (z n)) (radialShootingNu n (z n))
        (star (radialShootingNu n (z n))) ((ell*(ell+10) : ℕ) : ℂ)
        (radialShootingM (z n)) n h.1 (Real.log innerBoundaryRadius) h.2
        (radialShootingM_ne_zero (z n)) c
      exact ⟨Y,fun _ => hY⟩
    · exact ⟨fun _ _ => 0,fun hh => (h hh).elim⟩
  choose Y hY using hex
  refine ⟨Y,?_⟩
  filter_upwards [eventually_ge_atTop 1,radialShootingExterior_exists] with n hn hX
  exact hY n ⟨hn,hX (z n)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalExtension
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend prescribed canonical columns along an increasing power sequence. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialCanonicalExtension (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall) (ell : ℕ) (c : ℂ × ℂ)
    (Y : ℕ → ℂ → ℝ → E₄)
    (hY : ∀ i, IsCanonicalHolomorphicColumn (radialShootingNu (s i) (z i))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i)) (s i)
      (Real.log innerBoundaryRadius) c (Y i)) :
    let ze := radialIndexedExtension s z (fun _ => z₀)
    ∃ Ye : ℕ → ℂ → ℝ → E₄, (∀ i, Ye (s i)=Y i) ∧
      ∀ᶠ n in atTop, IsCanonicalHolomorphicColumn (radialShootingNu n (ze n))
        ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (ze n)) n
        (Real.log innerBoundaryRadius) c (Ye n) := by
  classical
  let ze := radialIndexedExtension s z (fun _ => z₀)
  obtain ⟨W,hW⟩ := radialShooting_exists_canonical_column ze ell c
  let Ye := radialIndexedExtension s Y W
  refine ⟨Ye,fun i => radialIndexedExtension_apply s hs Y W i,?_⟩
  filter_upwards [hW] with n hWn
  by_cases he : ∃ i, s i=n
  · obtain ⟨i,rfl⟩ := he
    simpa only [Ye,ze,radialIndexedExtension_apply s hs] using hY i
  · simpa only [Ye,ze,radialIndexedExtension,dite_eq_right he] using hWn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing H solution in every angular mode of the free spectral equation. -/

namespace DefocusingNLS

theorem spectralFreeSlowJet_hasDerivAt (q : ℂ) (M : ℕ) (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeSlowJet q M)
      ((spectralFreeSlowJet q M t).2,
       -(2*(M : ℂ)-2-4*q+Complex.I*(Real.exp (2*t)/2 : ℝ))*
          (spectralFreeSlowJet q M t).2-
        4*q*(q+1-M)*(spectralFreeSlowJet q M t).1) t := by
  have hx := hasDerivAt_radialFreeSlowArgument t
  have hF := (hasDerivAt_normalizedSlowFirst_value q M (radialFreeSlowArgument t) hq
    (radialFreeSlowArgument_mem_slit t)).scomp t hx
  have hFd : HasDerivAt (fun s => normalizedSlowFirst q M (radialFreeSlowArgument s))
      (deriv (normalizedSlowFirst q M) (radialFreeSlowArgument t)*
        (2*radialFreeSlowArgument t)) t := by
    refine ((hasDerivAt_normalizedSlowFirst q M (radialFreeSlowArgument t) hq
      (radialFreeSlowArgument_mem_slit t)).scomp t hx).congr_deriv (Eq.symm ?_)
    · rw [(hasDerivAt_normalizedSlowFirst q M (radialFreeSlowArgument t) hq
        (radialFreeSlowArgument_mem_slit t)).deriv]
      simp only [smul_eq_mul]
      ring
  have hv : HasDerivAt (fun s => normalizedSlowSolution q M (radialFreeSlowArgument s))
      (spectralFreeSlowJet q M t).2 t := by
    exact hF
  have hd := (hx.const_mul 2).mul hFd
  have hK := normalizedSlowSolution_equation q M (radialFreeSlowArgument t) hq
    (by rw [radialFreeSlowArgument_re]) (radialFreeSlowArgument_ne_zero t)
  have hX : Complex.I*(Real.exp (2*t)/2 : ℝ) = -2*radialFreeSlowArgument t := by
    simp only [radialFreeSlowArgument]
    push_cast
    ring
  apply (hv.prodMk hd).congr_deriv
  apply Prod.ext
  · rfl
  · rw [hX]
    dsimp only [spectralFreeSlowJet]
    linear_combination 4*hK

theorem spectralFreeAngularJet_hasDerivAt (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeSlowJet q (ell+6))
      ((spectralFreeSlowJet q (ell+6) t).2,
       -(2*((ell : ℂ)-2*q)+10)*(spectralFreeSlowJet q (ell+6) t).2-
        (((ell : ℂ)-2*q)*((ell : ℂ)-2*q+10)-((ell*(ell+10) : ℕ) : ℂ))*
          (spectralFreeSlowJet q (ell+6) t).1-
        Complex.I*(Real.exp (2*t)/2 : ℝ)*(spectralFreeSlowJet q (ell+6) t).2) t := by
  apply (spectralFreeSlowJet_hasDerivAt q (ell+6) hq t).congr_deriv
  apply Prod.ext
  · rfl
  · push_cast
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular H coefficients are the coefficients of the free outgoing construction. -/

open Polynomial
namespace DefocusingNLS

theorem spectralFreeSlowCoefficient_zero (ell : ℕ) (q c : ℂ) :
    spectralFreeSlowCoefficient ell q c 0=c := by
  simp [spectralFreeSlowCoefficient,slowAsymptoticJet]

theorem spectralFreeSlowCoefficient_succ (ell : ℕ) (q c : ℂ) (k : ℕ) :
    spectralFreeSlowCoefficient ell q c (k+1)=
      (((ell : ℂ)-2*q-2*k)*((ell : ℂ)-2*q+10-2*k)-
        ((ell*(ell+10) : ℕ) : ℂ))*spectralFreeSlowCoefficient ell q c k/
          (Complex.I*(k+1 : ℕ)) := by
  have hk : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [spectralFreeSlowCoefficient,slowAsymptoticJet_succ_right,pow_succ,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem spectralFreeSlowPolynomial_zero (ell : ℕ) (q c : ℂ) :
    spectralFreeSlowPolynomial ell q c 0=C c := by
  simp [spectralFreeSlowPolynomial,spectralFreeSlowCoefficient_zero,monomial_zero_left]

theorem spectralFreeSlowPolynomial_succ (ell : ℕ) (q c : ℂ) (j : ℕ) :
    spectralFreeSlowPolynomial ell q c (j+1)=spectralFreeSlowPolynomial ell q c j+
      monomial (j+1) (spectralFreeSlowCoefficient ell q c (j+1)) := by
  exact Finset.sum_range_succ _ _

theorem spectralFreeSlowPolynomial_degree (ell : ℕ) (q c : ℂ) (j : ℕ) :
    (spectralFreeSlowPolynomial ell q c j).natDegree ≤ j := by
  induction j with
  | zero => rw [spectralFreeSlowPolynomial_zero]; simp
  | succ j ih =>
    rw [spectralFreeSlowPolynomial_succ]
    exact (natDegree_add_le _ _).trans
      (max_le (ih.trans (Nat.le_succ j)) (natDegree_monomial_le _))

theorem spectralFreeSlowPolynomial_coefficient (ell : ℕ) (q c : ℂ) (j k : ℕ)
    (hk : k ≤ j) :
    (spectralFreeSlowPolynomial ell q c j).coeff k=spectralFreeSlowCoefficient ell q c k := by
  classical
  simp [spectralFreeSlowPolynomial,coeff_monomial,hk]

theorem spectralFreeSlowPolynomial_residual_top (ell : ℕ) (q c : ℂ) (j : ℕ) :
    (spectralPolynomialResidual 1 ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
      0 0 (spectralFreeSlowPolynomial ell q c j) 0).coeff j=
      (((ell : ℂ)-2*q-2*j)*((ell : ℂ)-2*q+10-2*j)-
        ((ell*(ell+10) : ℕ) : ℂ))*spectralFreeSlowCoefficient ell q c j := by
  have hz : (spectralFreeSlowPolynomial ell q c j).coeff (j+1)=0 :=
    coeff_eq_zero_of_natDegree_lt
      ((spectralFreeSlowPolynomial_degree ell q c j).trans_lt (Nat.lt_succ_self j))
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,hz,zero_mul,mul_zero,sub_zero,
    spectralFreeSlowPolynomial_coefficient ell q c j j le_rfl]
  push_cast
  ring

theorem spectralOutgoingPolynomial_free_first (ell : ℕ) (q νm c : ℂ) (j : ℕ) :
    spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
      1 0 (c,0) j=(spectralFreeSlowPolynomial ell q c j,0) := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial,spectralFreeSlowPolynomial_zero]
  | succ j ih =>
    rw [spectralOutgoingPolynomial,ih]
    have hp : spectralDiagonalPolynomial 1 0=0 := by simp [spectralDiagonalPolynomial]
    have hc : spectralCrossPolynomial 1 0=0 := by simp [spectralCrossPolynomial]
    simp only [spectralPolynomialResidualPair,hp,hc,map_zero]
    rw [spectralFreeSlowPolynomial_residual_top,← spectralFreeSlowCoefficient_succ,
      ← spectralFreeSlowPolynomial_succ]
    simp [spectralPolynomialResidual,radialPolynomialEuler]

theorem spectralFreeSlowPolynomial_eval (ell : ℕ) (q c x z : ℂ) (j : ℕ)
    (hxz : (4*Complex.I*z)*x=1) :
    (spectralFreeSlowPolynomial ell q c j).eval z=
      c*slowAsymptoticPolynomial q (ell+6) j x := by
  have hx : x ≠ 0 := by intro h; simp [h] at hxz
  have hi : x⁻¹=4*Complex.I*z := by
    have h := (div_eq_iff hx).mpr hxz.symm
    simpa only [one_div] using h
  simp only [spectralFreeSlowPolynomial,eval_finsetSum,eval_monomial,
    slowAsymptoticPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [spectralFreeSlowCoefficient,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,div_eq_mul_inv,← inv_pow,hi,mul_pow]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowAsymptotic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual remainder estimates for the free angular H columns. -/

open Polynomial
namespace DefocusingNLS

theorem spectralFreeSlowPolynomial_euler_shift (ell : ℕ) (q c : ℂ) (j : ℕ) :
    radialPolynomialEuler (spectralFreeSlowPolynomial ell q c (j+1))=
      C (-8*Complex.I*c*q*((ell : ℂ)+5-q))*
        (X*spectralFreeSlowPolynomial ell (q+1) 1 j) := by
  ext k
  rw [radialPolynomialEuler_coeff,coeff_C_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul]
    by_cases hk : k ≤ j
    · rw [spectralFreeSlowPolynomial_coefficient _ _ _ _ _ (Nat.succ_le_succ hk),
        spectralFreeSlowPolynomial_coefficient _ _ _ _ _ hk]
      simp only [spectralFreeSlowCoefficient,slowAsymptoticJet,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
      field_simp
      ring
    · have hk' : j < k := Nat.lt_of_not_ge hk
      rw [coeff_eq_zero_of_natDegree_lt ((spectralFreeSlowPolynomial_degree _ _ _ _).trans_lt
          (Nat.succ_lt_succ hk')),
        coeff_eq_zero_of_natDegree_lt ((spectralFreeSlowPolynomial_degree _ _ _ _).trans_lt hk'),
        mul_zero,mul_zero]

theorem spectralFreeSlowValue_remainder (ell : ℕ) (q : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖(spectralFreeSlowJet q (ell+6) t).1-
        radialExteriorPolynomialFunction (spectralFreeSlowPolynomial ell q 1 j) t‖ ≤
          C*Real.exp (-(2*((j+1 : ℕ) : ℝ))*t) := by
  obtain ⟨A,hA,hb⟩ := regularizedSlowSolution_allOrders_remainder j q (ell+6) hq
  refine ⟨A*4^(j+1),by positivity,?_⟩
  intro t ht
  have he := spectralFreeSlowPolynomial_eval ell q 1 (radialFreeSlowArgument t)
    (Real.exp (-2*t) : ℂ) j (radialFreeSlowArgument_reciprocal t)
  change ‖normalizedSlowSolution q (ell+6) (radialFreeSlowArgument t)-
    (spectralFreeSlowPolynomial ell q 1 j).eval (Real.exp (-2*t) : ℂ)‖ ≤ _
  rw [he,one_mul]
  calc
    _ ≤ A/‖radialFreeSlowArgument t‖^(j+1) :=
      hb _ (by rw [radialFreeSlowArgument_re]) (radialFreeSlowArgument_large t ht)
    _ = _ := by rw [div_eq_mul_one_div,radialFreeSlowArgument_inverse_power]; ring

theorem spectralFreeSlowVelocity_remainder (ell : ℕ) (q : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖(spectralFreeSlowJet q (ell+6) t).2-
        radialExteriorPolynomialFunction
          (radialPolynomialEuler (spectralFreeSlowPolynomial ell q 1 (j+1))) t‖ ≤
          C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  have hq1 : -1 < (q+1).re := by change -1 < q.re+1; linarith
  obtain ⟨A,hA,hb⟩ := regularizedSlowSolution_allOrders_remainder j (q+1) (ell+6) hq1
  let c : ℂ := -2*q*((ell : ℂ)+5-q)
  refine ⟨‖c‖*A*4^(j+2),by positivity,?_⟩
  intro t ht
  let x := radialFreeSlowArgument t
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero t
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hv : (spectralFreeSlowJet q (ell+6) t).2=
      c/x*normalizedSlowSolution (q+1) (ell+6) x := by
    rw [spectralFreeSlowJet,normalizedSlowFirst_eq_shift q (ell+6) _ hq
      (by rw [radialFreeSlowArgument_re]) hx]
    dsimp only [c,x]
    push_cast
    field_simp
    ring
  have hrec : 4*Complex.I*(Real.exp (-2*t) : ℂ)=1/x :=
    (eq_div_iff hx).mpr (radialFreeSlowArgument_reciprocal t)
  have hp : radialExteriorPolynomialFunction
      (radialPolynomialEuler (spectralFreeSlowPolynomial ell q 1 (j+1))) t=
      c/x*slowAsymptoticPolynomial (q+1) (ell+6) j x := by
    rw [radialExteriorPolynomialFunction,spectralFreeSlowPolynomial_euler_shift,
      eval_mul,eval_C,eval_mul,eval_X,spectralFreeSlowPolynomial_eval ell (q+1) 1 x _ j
        (radialFreeSlowArgument_reciprocal t),one_mul]
    calc
      _ = c*(4*Complex.I*(Real.exp (-2*t) : ℂ))*
          slowAsymptoticPolynomial (q+1) (ell+6) j x := by dsimp [c] <;> ring
      _ = _ := by rw [hrec]; ring
  rw [hv,hp,← mul_sub,norm_mul,norm_div]
  calc
    _ ≤ (‖c‖/‖x‖)*(A/‖x‖^(j+1)) :=
      mul_le_mul_of_nonneg_left (hb x (by rw [radialFreeSlowArgument_re])
        (radialFreeSlowArgument_large t ht)) (by positivity)
    _ = (‖c‖*A)*(1/‖x‖^(j+2)) := by
      rw [show j+2=(j+1)+1 by omega,pow_succ]
      field_simp
      ring
    _ = _ := by rw [radialFreeSlowArgument_inverse_power]; ring

theorem spectralFreeSlowJet_remainder (ell : ℕ) (q : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖spectralFreeSlowJet q (ell+6) t-
        radialPolynomialJet (spectralFreeSlowPolynomial ell q 1 (j+1)) t‖ ≤
          C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  obtain ⟨A,hA,hv⟩ := spectralFreeSlowValue_remainder ell q hq (j+1)
  obtain ⟨B,hB,hw⟩ := spectralFreeSlowVelocity_remainder ell q hq j
  refine ⟨max A B,le_max_of_le_left hA,?_⟩
  intro t ht
  change max ‖(spectralFreeSlowJet q (ell+6) t).1-
      radialExteriorPolynomialFunction _ t‖
    ‖(spectralFreeSlowJet q (ell+6) t).2-radialExteriorPolynomialFunction _ t‖ ≤ _
  exact max_le
    ((hv t ht).trans (mul_le_mul_of_nonneg_right (le_max_left A B) (Real.exp_nonneg _)))
    ((hw t ht).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (Real.exp_nonneg _)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual free outgoing correction equals the explicit angular H column. -/

open Set
namespace DefocusingNLS

theorem spectralFreeFirstColumn_hasDerivAt (ell : ℕ) (q νm : ℂ)
    (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeFirstColumn ell q)
      (circularLeadingField t (spectralFreeFirstColumn ell q t)+
        circularBoundedField ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (spectralFreeFirstColumn ell q t)) t := by
  have h := (spectralFreeAngularJet_hasDerivAt ell q hq t).prodMk
    (hasDerivAt_const t (0 : ℂ × ℂ))
  apply h.congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralFreeFirstColumn,circularLeadingField,circularBoundedField,
      spectralDiagonalCoefficient,spectralCrossCoefficient,Prod.fst_add,Prod.snd_add,
      Prod.fst_zero,Prod.snd_zero,zero_pow (by omega : 1 ≠ 0),zero_pow (by omega : 1+1 ≠ 0),
      mul_zero,zero_mul,star_zero,add_zero,zero_add,sub_zero]
  ring

theorem spectralFreeFirstColumn_remainder (ell : ℕ) (q νm : ℂ)
    (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖spectralFreeFirstColumn ell q t-circularPolynomialJet
        (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (1,0) (j+1)) t‖ ≤ C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  obtain ⟨C,hC,hb⟩ := spectralFreeSlowJet_remainder ell q hq j
  refine ⟨C,hC,?_⟩
  intro t ht
  rw [spectralOutgoingPolynomial_free_first]
  simpa [spectralFreeFirstColumn,circularPolynomialJet,radialPolynomialJet,
    radialExteriorPolynomialFunction,radialPolynomialEuler,Prod.norm_def] using hb t ht

theorem spectralFreeFirstColumn_eq_correction (ell : ℕ) (q νm : ℂ)
    (hq : -1 < q.re) (j : ℕ) (w : CircularTailSpace) (T : ℝ)
    (hgap : circularFieldBound ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
      1 0 < 2*((j+1 : ℕ) : ℝ))
    (hY : ∀ t, T ≤ t → HasDerivAt
      (fun s => circularPolynomialJet
        (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (1,0) (j+1)) s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s)
      (circularLeadingField t (circularPolynomialJet
        (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (1,0) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t)+
       circularBoundedField ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ) 1 0
        (circularPolynomialJet
          (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
            1 0 (1,0) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t)) t) :
    ∀ t, max T (max 0 (Real.log 4/2)) ≤ t →
      circularPolynomialJet
        (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (1,0) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t=
        spectralFreeFirstColumn ell q t := by
  let P := spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
    1 0 (1,0) (j+1)
  let Y := fun s => circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s
  let S := max T (max 0 (Real.log 4/2))
  obtain ⟨C,hC,hb⟩ := spectralFreeFirstColumn_remainder ell q νm hq j
  intro t ht
  apply circular_fast_decay_unique ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
    1 (by omega) 0 (2*((j+1 : ℕ) : ℝ)) (C+‖w‖) S (fun _ => 0) Y
    (spectralFreeFirstColumn ell q) (by simp) (fun s hs => hY s ((le_max_left _ _).trans hs))
    (fun s _ => spectralFreeFirstColumn_hasDerivAt ell q νm hq s) _ hgap t ht
  intro s hs
  have hs0 : 0 ≤ s := (le_max_left 0 _).trans ((le_max_right T _).trans hs)
  have hsl : Real.log 4/2 ≤ s := (le_max_right 0 _).trans ((le_max_right T _).trans hs)
  have he : Real.exp (-(2*((j+2 : ℕ) : ℝ))*s) ≤
      Real.exp (-(2*((j+1 : ℕ) : ℝ))*s) := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  change ‖(circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s)-
    spectralFreeFirstColumn ell q s‖ ≤ _
  calc
    _ ≤ ‖circularPolynomialJet P s-spectralFreeFirstColumn ell q s‖+
        ‖circularUnweight (2*((j+1 : ℕ) : ℝ)) w s‖ := by
      rw [show circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s-
        spectralFreeFirstColumn ell q s=(circularPolynomialJet P s-
          spectralFreeFirstColumn ell q s)+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s by abel]
      exact norm_add_le _ _
    _ ≤ C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*s)+
        Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)*‖w‖ :=
      add_le_add (by simpa only [norm_sub_rev] using hb s hsl) (circularUnweight_norm _ _ _)
    _ ≤ C*Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)+
        Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)*‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left he hC) le_rfl
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalFreeFirstLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical first column converges to the explicit free angular H column. -/

open Filter Topology Set Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_circular_first_H_limit
    (ν m νp νm : ℕ → ℂ) (ν₀ m₀ νm₀ q : ℂ) (ell : ℕ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hp : Tendsto νp atTop (𝓝 ((ell : ℂ)-2*q)))
    (hn : Tendsto νm atTop (𝓝 νm₀)) (hq : -1 < q.re)
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (W : ℕ → ℝ → E₄)
    (hW : ∀ᶠ n in atTop, ∀ t, 0 ≤ t → HasDerivAt (W n)
      (circularLeadingField t (W n t)+circularBoundedField (νp n) (νm n)
        ((ell*(ell+10) : ℕ) : ℂ) n (radialExteriorCanonical (ν n) n (m n) L t).1
          (W n t)) t)
    (heW : ∀ᶠ n in atTop, ∀ J : ℕ, ∃ k : ℕ, J ≤ k ∧ ∃ u : CircularTailSpace,
      ∀ t, 0 ≤ t → W n t=circularPolynomialJet
        (spectralOutgoingPolynomial (νp n) (νm n) ((ell*(ell+10) : ℕ) : ℂ) n
          (radialExteriorExpansion (ν n) n (m n) k) (1,0) k) t+
            circularUnweight (2*(k : ℝ)) u t) :
    ∃ T : ℝ, 0 ≤ T ∧ L ≤ T ∧
      TendstoUniformlyOn W (spectralFreeFirstColumn ell q) atTop (Ici T) := by
  let η : ℂ := ((ell*(ell+10) : ℕ) : ℂ)
  let νp₀ : ℂ := (ell : ℂ)-2*q
  obtain ⟨j,hj⟩ := exists_nat_gt (max (radialExteriorMatrixBound ν₀)
    (circularFieldBound νp₀ νm₀ η 1 0))
  have hj₁ : radialExteriorMatrixBound ν₀ < 2*((j+1 : ℕ) : ℝ) := by
    have hh := (le_max_left (radialExteriorMatrixBound ν₀)
      (circularFieldBound νp₀ νm₀ η 1 0)).trans_lt hj
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj₂ : circularFieldBound νp₀ νm₀ η 1 0 < 2*((j+1 : ℕ) : ℝ) := by
    have hh := (le_max_right (radialExteriorMatrixBound ν₀)
      (circularFieldBound νp₀ νm₀ η 1 0)).trans_lt hj
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨T,ρ,hT,hLT,_hρ,_hρ1,v,w,_hvw,hlim,_hlimn,_hlim₀,hactual,hfree⟩ :=
    exists_canonical_circular_solution_limit ν m νp νm ν₀ m₀ νp₀ νm₀ η
      hν hm hp hn δ L hδ hsmall hX (j+1) hj₁ hj₂ (1,0)
  let U := fun n => spectralOutgoingPolynomial (νp n) (νm n) η n
    (radialExteriorExpansion (ν n) n (m n) (j+1)) (1,0) (j+1)
  let Y := fun n t => circularPolynomialJet (U n) t+
    circularUnweight (2*((j+1 : ℕ) : ℝ)) (v n) t
  let Y₀ := fun t => circularPolynomialJet
    (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 (1,0) (j+1)) t+
      circularUnweight (2*((j+1 : ℕ) : ℝ)) w t
  have heq : ∀ᶠ n in atTop, ∀ t, T ≤ t → Y n t=W n t := by
    filter_upwards [hactual,hW,heW,eventually_ge_atTop 1] with n han hwn hen hnn
    exact circular_expansion_matches_allOrders (ν n) (νp n) (νm n) η (m n) n hnn
      (1,0) (j+1) (v n) ρ T hT
      (fun t => (radialExteriorCanonical (ν n) n (m n) L t).1) (Y n) (W n)
      (fun t ht => (han.2 t ht).1) (fun t ht => (han.2 t ht).2)
      (fun t ht => hwn t (hT.trans ht)) (fun _ _ => rfl) hen han.1
  let S := max T (max 0 (Real.log 4/2))
  have hH : ∀ t, S ≤ t → Y₀ t=spectralFreeFirstColumn ell q t :=
    spectralFreeFirstColumn_eq_correction ell q νm₀ hq j w T hj₂ hfree
  refine ⟨S,(le_max_left 0 _).trans (le_max_right T _),
    hLT.trans (le_max_left T _),?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) ε hε,heq] with n hn he t ht
  have htT : T ≤ t := (le_max_left T _).trans ht
  rw [← he t htT,← hH t ht]
  exact hn t (hT.trans htT)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBackwardStability
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Stable backward propagation of spectral columns across a fixed annulus. -/

open Set Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectral_backward_difference_bound (L R K ε : ℝ) (hK : 0 < K) (hε : 0 ≤ ε)
    (f g f' g' : ℝ → E₄) (hf : ContinuousOn f (Icc L R)) (hg : ContinuousOn g (Icc L R))
    (hfd : ∀ t ∈ Icc L R, HasDerivAt f (f' t) t)
    (hgd : ∀ t ∈ Icc L R, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Icc L R, ‖f' t-g' t‖ ≤ K*‖f t-g t‖+ε)
    (r : ℝ) (hr : r ∈ Icc L R) :
    ‖f r-g r‖ ≤ (‖f R-g R‖+ε/K)*Real.exp (K*(R-L)) := by
  let V := fun t => f (R-t)-g (R-t)
  let D := fun t => -(f' (R-t)-g' (R-t))
  have hm (t : ℝ) (ht : t ∈ Icc 0 (R-L)) : R-t ∈ Icc L R := by
    constructor <;> linarith [ht.1,ht.2]
  have hV : ContinuousOn V (Icc 0 (R-L)) := (hf.sub hg).comp
    (continuous_const.sub continuous_id).continuousOn hm
  have hd : ∀ t ∈ Ico 0 (R-L), HasDerivWithinAt V (D t) (Ici t) t := by
    intro t ht
    have h := ((hfd (R-t) (hm t ⟨ht.1,ht.2.le⟩)).sub
      (hgd (R-t) (hm t ⟨ht.1,ht.2.le⟩))).scomp t ((hasDerivAt_id t).const_sub R)
    simpa only [V,D,Function.comp_def,neg_one_smul] using! h.hasDerivWithinAt
  have hbound : ∀ t ∈ Ico 0 (R-L), ‖D t‖ ≤ K*‖V t‖+ε := by
    intro t ht
    simpa only [D,V,norm_neg] using hb (R-t) (hm t ⟨ht.1,ht.2.le⟩)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hV hd
    (le_refl ‖V 0‖) hbound (R-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩
  simp only [V,sub_zero,sub_sub_cancel,gronwallBound_of_K_ne_0 hK.ne'] at h
  calc
    ‖f r-g r‖ ≤ ‖f R-g R‖*Real.exp (K*(R-r)) +
        ε/K*(Real.exp (K*(R-r))-1) := h
    _ ≤ (‖f R-g R‖+ε/K)*Real.exp (K*(R-r)) := by
      have := div_nonneg hε hK.le
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hK.le))
      (add_nonneg (norm_nonneg _) (div_nonneg hε hK.le))

theorem spectral_backward_uniform_limit (L R K : ℝ) (hK : 0 < K)
    (f f' : ℕ → ℝ → E₄) (g g' : ℝ → E₄) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hend : Tendsto (fun n => f n R) atTop (𝓝 (g R)))
    (hc : ∀ᶠ n in atTop, ContinuousOn (f n) (Icc L R)) (hgc : ContinuousOn g (Icc L R))
    (hfd : ∀ᶠ n in atTop, ∀ t ∈ Icc L R, HasDerivAt (f n) (f' n t) t)
    (hgd : ∀ t, t ∈ Icc L R → HasDerivAt g (g' t) t)
    (hb : ∀ᶠ n in atTop, 0 ≤ ε n ∧
      ∀ t ∈ Icc L R, ‖f' n t-g' t‖ ≤ K*‖f n t-g t‖+ε n) :
    TendstoUniformlyOn f g atTop (Icc L R) := by
  have he : Tendsto (fun n => ‖f n R-g R‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hend
  have hrate : Tendsto (fun n => (‖f n R-g R‖+ε n/K)*Real.exp (K*(R-L)))
      atTop (𝓝 0) := by
    simpa only [zero_div,add_zero,zero_mul] using
      (he.add (hε.div_const K)).mul_const (Real.exp (K*(R-L)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hb,hrate.eventually (gt_mem_nhds hδ),hc,hfd] with n hn hr hcn hdn t ht
  rw [dist_comm,dist_eq_norm]
  exact (spectral_backward_difference_bound L R K (ε n) hK hn.1 (f n) g (f' n) g'
    hcn hgc hdn hgd hn.2 t ht).trans_lt hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularLeadingBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The leading circular field is bounded on each finite radial interval. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularLeadingField_norm (t : ℝ) (z : E₄) :
    ‖circularLeadingField t z‖ ≤ (Real.exp (2*t)/2)*‖z‖ := by
  have hc : 0 ≤ Real.exp (2*t)/2 := by positivity
  have hp : ‖z.1.2‖ ≤ ‖z‖ := (norm_snd_le z.1).trans (norm_fst_le z)
  have hm : ‖z.2.2‖ ≤ ‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)
  have he : ‖(Real.exp (2*t)/2 : ℝ)‖ = Real.exp (2*t)/2 := Real.norm_of_nonneg hc
  change max (max ‖(0 : ℂ)‖ ‖-Complex.I*(Real.exp (2*t)/2 : ℝ)*z.1.2‖)
    (max ‖(0 : ℂ)‖ ‖Complex.I*(Real.exp (2*t)/2 : ℝ)*z.2.2‖) ≤ _
  simp only [norm_zero,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,he]
  exact max_le (max_le (mul_nonneg hc (norm_nonneg z)) (mul_le_mul_of_nonneg_left hp hc))
    (max_le (mul_nonneg hc (norm_nonneg z)) (mul_le_mul_of_nonneg_left hm hc))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularFieldDifference
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform perturbation estimate for the full circular spectral field. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularFullField_free_difference_bound
    (νp νm μp μm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℂ) (ε : ℝ)
    (hq : ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖ ≤ ε)
    (t T : ℝ) (ht : t ≤ T) (X Y : E₄) :
    let δ := circularExponentDifference νp νm μp μm+ε
    ‖(circularLeadingField t X+circularBoundedField νp νm η m q X)-
      (circularLeadingField t Y+circularBoundedField μp μm η 1 0 Y)‖ ≤
      (Real.exp (2*T)/2+circularFieldBound μp μm η 1 0+δ)*‖X-Y‖+δ*‖Y‖ := by
  let δ := circularExponentDifference νp νm μp μm+ε
  have hε : 0 ≤ ε := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hq
  have hδ : 0 ≤ δ := add_nonneg (circularExponentDifference_nonneg _ _ _ _) hε
  have hlead : ‖circularLeadingField t (X-Y)‖ ≤ (Real.exp (2*T)/2)*‖X-Y‖ :=
    (circularLeadingField_norm t (X-Y)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) (by norm_num)) (norm_nonneg _))
  have hfree := circularBoundedField_norm μp μm η 1 (by omega) 0 0 (by simp) (X-Y)
  have herr := circularBoundedField_free_bound νp νm μp μm η m hm q ε hq X
  have he : (circularLeadingField t X+circularBoundedField νp νm η m q X)-
      (circularLeadingField t Y+circularBoundedField μp μm η 1 0 Y) =
      (circularLeadingField t (X-Y)+circularBoundedField μp μm η 1 0 (X-Y))+
        (circularBoundedField νp νm η m q X-circularBoundedField μp μm η 1 0 X) := by
    rw [circularLeadingField_sub,circularBoundedField_sub]
    abel
  rw [he]
  calc
    _ ≤ (‖circularLeadingField t (X-Y)‖+‖circularBoundedField μp μm η 1 0 (X-Y)‖)+
        ‖circularBoundedField νp νm η m q X-circularBoundedField μp μm η 1 0 X‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ ((Real.exp (2*T)/2)*‖X-Y‖+circularFieldBound μp μm η 1 0*‖X-Y‖)+δ*‖X‖ :=
      add_le_add (add_le_add hlead hfree) herr
    _ ≤ ((Real.exp (2*T)/2)*‖X-Y‖+circularFieldBound μp μm η 1 0*‖X-Y‖)+
        δ*(‖X-Y‖+‖Y‖) := by gcongr; exact norm_le_norm_sub_add X Y
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularFiniteLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A remote limit of actual circular solutions propagates back to any
fixed point of the exterior annulus. -/

open Set Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularSolutions_backward_uniform_limit
    (νp νm : ℕ → ℂ) (μp μm η : ℂ)
    (hp : Tendsto νp atTop (𝓝 μp)) (hn : Tendsto νm atTop (𝓝 μm))
    (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, 1 ≤ m n) (q : ℕ → ℝ → ℂ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (L R : ℝ) (Z : ℕ → ℝ → E₄) (Y : ℝ → E₄)
    (hc : ∀ᶠ n in atTop, ContinuousOn (Z n) (Icc L R)) (hy : ContinuousOn Y (Icc L R))
    (hd : ∀ᶠ n in atTop, ∀ t ∈ Icc L R, HasDerivAt (Z n)
      (circularLeadingField t (Z n t)+circularBoundedField (νp n) (νm n) η (m n) (q n t) (Z n t)) t)
    (hdy : ∀ t ∈ Icc L R, HasDerivAt Y
      (circularLeadingField t (Y t)+circularBoundedField μp μm η 1 0 (Y t)) t)
    (hq : ∀ᶠ n in atTop, ∀ t ∈ Icc L R,
      ‖spectralDiagonalCoefficient (m n) (q n t)‖+‖spectralCrossCoefficient (m n) (q n t)‖ ≤ ε n)
    (hend : Tendsto (fun n => Z n R) atTop (𝓝 (Y R))) :
    TendstoUniformlyOn Z Y atTop (Icc L R) := by
  obtain ⟨M₀,hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hYM (t : ℝ) (ht : t ∈ Icc L R) : ‖Y t‖ ≤ M :=
    (hM₀ t ht).trans (le_max_left _ _)
  let δ := fun n => circularExponentDifference (νp n) (νm n) μp μm+ε n
  have hδ (n : ℕ) : 0 ≤ δ n :=
    add_nonneg (circularExponentDifference_nonneg _ _ _ _) (hε n)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_add] using (circularExponentDifference_tendsto νp νm μp μm hp hn).add hεlim
  let K := Real.exp (2*R)/2+circularFieldBound μp μm η 1 0+1
  have hK : 0 < K := by
    have hf := circularFieldBound_nonneg μp μm η 1 0
    dsimp [K]
    positivity
  apply spectral_backward_uniform_limit L R K hK Z _ Y _ (fun n => δ n*M)
    (by simpa only [zero_mul] using hδlim.mul_const M) hend hc hy hd hdy
  filter_upwards [hq,hδlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),hm] with n hqn hnδ hmn
  refine ⟨mul_nonneg (hδ n) hM,?_⟩
  intro t ht
  have hb := circularFullField_free_difference_bound (νp n) (νm n) μp μm η (m n) hmn
    (q n t) (ε n) (hqn t ht) t R ht.2 (Z n t) (Y t)
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by dsimp [K,δ] <;> linarith) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hYM t ht) (hδ n)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularTailLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Propagate a remote uniform limit down to a fixed exterior endpoint. -/

open Set Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularSolutions_tail_uniform_limit
    (νp νm : ℕ → ℂ) (μp μm η : ℂ)
    (hp : Tendsto νp atTop (𝓝 μp)) (hn : Tendsto νm atTop (𝓝 μm))
    (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, 1 ≤ m n) (q : ℕ → ℝ → ℂ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (L T : ℝ) (Z : ℕ → ℝ → E₄) (Y : ℝ → E₄)
    (hd : ∀ᶠ n in atTop, ∀ t ∈ Ici L, HasDerivAt (Z n)
      (circularLeadingField t (Z n t)+circularBoundedField (νp n) (νm n) η (m n) (q n t) (Z n t)) t)
    (hdy : ∀ t ∈ Ici L, HasDerivAt Y
      (circularLeadingField t (Y t)+circularBoundedField μp μm η 1 0 (Y t)) t)
    (hq : ∀ᶠ n in atTop, ∀ t ∈ Ici L,
      ‖spectralDiagonalCoefficient (m n) (q n t)‖+‖spectralCrossCoefficient (m n) (q n t)‖ ≤ ε n)
    (htail : TendstoUniformlyOn Z Y atTop (Ici T)) :
    TendstoUniformlyOn Z Y atTop (Ici L) := by
  let R := max L T
  have hfinite : TendstoUniformlyOn Z Y atTop (Icc L R) := by
    apply circularSolutions_backward_uniform_limit νp νm μp μm η hp hn m hm q ε hε hεlim L R Z Y
    · exact hd.mono (fun n h => fun t ht => (h t ht.1).continuousAt.continuousWithinAt)
    · exact fun t ht => (hdy t ht.1).continuousAt.continuousWithinAt
    · exact hd.mono (fun n h => fun t ht => h t ht.1)
    · exact fun t ht => hdy t ht.1
    · exact hq.mono (fun n h => fun t ht => h t ht.1)
    · exact htail.tendsto_at (le_max_right L T)
  rw [Metric.tendstoUniformlyOn_iff] at hfinite htail ⊢
  intro δ hδ
  filter_upwards [hfinite δ hδ,htail δ hδ] with n hfn htn t ht
  by_cases hr : t ≤ R
  · exact hfn t ⟨ht,hr⟩
  · exact htn t ((le_max_right L T).trans (le_of_not_ge hr))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalFixedFirst
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Convergence of the canonical first column at a fixed exterior endpoint. -/

open Filter Topology Set Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_circular_first_H_fixed_limit
    (ν m νp νm : ℕ → ℂ) (ν₀ m₀ νm₀ q : ℂ) (ell : ℕ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hp : Tendsto νp atTop (𝓝 ((ell : ℂ)-2*q)))
    (hn : Tendsto νm atTop (𝓝 νm₀)) (hq : -1 < q.re)
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (W : ℕ → ℝ → E₄)
    (hW : ∀ᶠ n in atTop, ∀ t, 0 ≤ t → HasDerivAt (W n)
      (circularLeadingField t (W n t)+circularBoundedField (νp n) (νm n)
        ((ell*(ell+10) : ℕ) : ℂ) n (radialExteriorCanonical (ν n) n (m n) L t).1
          (W n t)) t)
    (heW : ∀ᶠ n in atTop, ∀ J : ℕ, ∃ k : ℕ, J ≤ k ∧ ∃ u : CircularTailSpace,
      ∀ t, 0 ≤ t → W n t=circularPolynomialJet
        (spectralOutgoingPolynomial (νp n) (νm n) ((ell*(ell+10) : ℕ) : ℂ) n
          (radialExteriorExpansion (ν n) n (m n) k) (1,0) k) t+
            circularUnweight (2*(k : ℝ)) u t)
    (A : ℝ) (hA : 0 ≤ A)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ∀ t ∈ Ici A,
      ‖spectralDiagonalCoefficient n (radialExteriorCanonical (ν n) n (m n) L t).1‖+
      ‖spectralCrossCoefficient n (radialExteriorCanonical (ν n) n (m n) L t).1‖ ≤ ε n) :
    TendstoUniformlyOn W (spectralFreeFirstColumn ell q) atTop (Ici A) := by
  obtain ⟨T,_hT,_hLT,hlim⟩ := canonical_circular_first_H_limit
    ν m νp νm ν₀ m₀ νm₀ q ell hν hm hp hn hq δ L hδ hsmall hX W hW heW
  apply circularSolutions_tail_uniform_limit νp νm
    ((ell : ℂ)-2*q) νm₀ ((ell*(ell+10) : ℕ) : ℂ)
    hp hn id (eventually_ge_atTop 1)
    (fun n t => (radialExteriorCanonical (ν n) n (m n) L t).1)
    ε hε hεlim A T W (spectralFreeFirstColumn ell q) _ _ hc hlim
  · exact hW.mono (fun n h t ht => h t (hA.trans ht))
  · exact fun t _ => spectralFreeFirstColumn_hasDerivAt ell q νm₀ hq t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeConjugatePolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second free channel has the conjugate angular H expansion. -/

open Polynomial
namespace DefocusingNLS

theorem spectralPolynomialResidual_free_top (h ν η : ℂ) (P : ℂ[X]) (j : ℕ)
    (hP : P.natDegree ≤ j) :
    (spectralPolynomialResidual h ν η 0 0 P 0).coeff j=
      ((ν-2*j)*(ν+10-2*j)-η)*P.coeff j := by
  have hz : P.coeff (j+1)=0 :=
    coeff_eq_zero_of_natDegree_lt (hP.trans_lt (Nat.lt_succ_self j))
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,hz,zero_mul,mul_zero,sub_zero]
  ring

theorem spectralFreeSlowCoefficient_star_succ (ell : ℕ) (q : ℂ) (k : ℕ) :
    star (spectralFreeSlowCoefficient ell (star q) 1 (k+1))=
      (((ell : ℂ)-2*q-2*k)*((ell : ℂ)-2*q+10-2*k)-((ell*(ell+10) : ℕ) : ℂ))*
        star (spectralFreeSlowCoefficient ell (star q) 1 k)/(-Complex.I*(k+1 : ℕ)) := by
  have hh := congrArg star (spectralFreeSlowCoefficient_succ ell (star q) 1 k)
  simp only [star_mul,star_sub,star_add,star_div₀,star_natCast,star_ofNat,
    Complex.star_def,Complex.conj_I,Complex.conj_conj] at hh
  simp only [Complex.star_def]
  rw [hh]
  ring

theorem spectralOutgoingPolynomial_free_second (ell : ℕ) (q νp : ℂ) (j : ℕ) :
    spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
      1 0 (0,1) j=
        (0,(spectralFreeSlowPolynomial ell (star q) 1 j).map (starRingEnd ℂ)) := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial,spectralFreeSlowPolynomial_zero]
  | succ j ih =>
    rw [spectralOutgoingPolynomial,ih]
    have hp : spectralDiagonalPolynomial 1 0=0 := by simp [spectralDiagonalPolynomial]
    have hc : spectralCrossPolynomial 1 0=0 := by simp [spectralCrossPolynomial]
    have hd : ((spectralFreeSlowPolynomial ell (star q) 1 j).map (starRingEnd ℂ)).natDegree ≤ j :=
      (natDegree_map_le).trans (spectralFreeSlowPolynomial_degree _ _ _ _)
    simp only [spectralPolynomialResidualPair,hp,hc,map_zero]
    rw [spectralPolynomialResidual_free_top _ _ _ _ _ hd]
    rw [coeff_map,spectralFreeSlowPolynomial_coefficient _ _ _ _ _ le_rfl]
    change (_, _+monomial _ (_*star _/(-Complex.I*_)))=(_, _)
    rw [← spectralFreeSlowCoefficient_star_succ,spectralFreeSlowPolynomial_succ,
      Polynomial.map_add,Polynomial.map_monomial]
    simp [spectralPolynomialResidual,radialPolynomialEuler]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondColumn
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The opposite circular H solution and its actual outgoing remainder. -/

open Polynomial
namespace DefocusingNLS

theorem radialPolynomialEuler_map_star (P : ℂ[X]) :
    radialPolynomialEuler (P.map (starRingEnd ℂ))=
      (radialPolynomialEuler P).map (starRingEnd ℂ) := by
  ext k
  simp only [radialPolynomialEuler_coeff,coeff_map,map_mul,map_neg,map_natCast,map_ofNat]

theorem radialPolynomialJet_map_star (P : ℂ[X]) (t : ℝ) :
    radialPolynomialJet (P.map (starRingEnd ℂ)) t=star (radialPolynomialJet P t) := by
  have he (Q : ℂ[X]) : radialExteriorPolynomialFunction (Q.map (starRingEnd ℂ)) t=
      star (radialExteriorPolynomialFunction Q t) := by
    simpa only [radialExteriorPolynomialFunction,Complex.star_def,Complex.conj_ofReal] using
      Q.eval_map_apply (starRingEnd ℂ) (Real.exp (-2*t) : ℂ)
  simp only [radialPolynomialJet,radialPolynomialEuler_map_star,he,Prod.star_def]

theorem spectralFreeSecondColumn_hasDerivAt (ell : ℕ) (q νp : ℂ)
    (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeSecondColumn ell q)
      (circularLeadingField t (spectralFreeSecondColumn ell q t)+
        circularBoundedField νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (spectralFreeSecondColumn ell q t)) t := by
  have hq' : -1 < (star q).re := by simpa only [Complex.star_def,Complex.conj_re] using hq
  have h := spectralFreeAngularJet_hasDerivAt ell (star q) hq' t
  have hs := HasDerivAt.star h
  have hd := (hasDerivAt_const t (0 : ℂ × ℂ)).prodMk hs
  apply hd.congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp [spectralFreeSecondColumn,circularLeadingField,circularBoundedField,
      spectralDiagonalCoefficient,spectralCrossCoefficient,Prod.star_def,
      star_add,star_sub,star_mul,star_neg,Complex.conj_I,
      ← Complex.exp_conj,Complex.conj_ofReal,map_ofNat,mul_comm]
  ring

theorem spectralFreeSecondColumn_remainder (ell : ℕ) (q νp : ℂ)
    (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖spectralFreeSecondColumn ell q t-circularPolynomialJet
        (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (0,1) (j+1)) t‖ ≤ C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  have hq' : -1 < (star q).re := by simpa only [Complex.star_def,Complex.conj_re] using hq
  obtain ⟨C,hC,hb⟩ := spectralFreeSlowJet_remainder ell (star q) hq' j
  refine ⟨C,hC,?_⟩
  intro t ht
  rw [spectralOutgoingPolynomial_free_second]
  have hz : radialPolynomialJet (0 : ℂ[X]) t=0 := by
    simp [radialPolynomialJet,radialExteriorPolynomialFunction,radialPolynomialEuler]
  change ‖((0 : ℂ × ℂ),star (spectralFreeSlowJet (star q) (ell+6) t))-
    (radialPolynomialJet 0 t,radialPolynomialJet ((spectralFreeSlowPolynomial ell (star q) 1 (j+1)).map
      (starRingEnd ℂ)) t)‖ ≤ _
  rw [hz,radialPolynomialJet_map_star]
  rw [Prod.norm_def]
  change max ‖(0 : ℂ × ℂ)-0‖ ‖star (spectralFreeSlowJet (star q) (ell+6) t)-
    star (radialPolynomialJet (spectralFreeSlowPolynomial ell (star q) 1 (j+1)) t)‖ ≤ _
  rw [sub_self,norm_zero,← star_sub,norm_star,max_eq_right (norm_nonneg _)]
  exact hb t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Identification of the opposite free outgoing correction with its H column. -/

open Set
namespace DefocusingNLS

theorem spectralFreeSecondColumn_eq_correction (ell : ℕ) (q νp : ℂ)
    (hq : -1 < q.re) (j : ℕ) (w : CircularTailSpace) (T : ℝ)
    (hgap : circularFieldBound νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
      1 0 < 2*((j+1 : ℕ) : ℝ))
    (hY : ∀ t, T ≤ t → HasDerivAt
      (fun s => circularPolynomialJet
        (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (0,1) (j+1)) s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s)
      (circularLeadingField t (circularPolynomialJet
        (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (0,1) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t)+
       circularBoundedField νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ) 1 0
        (circularPolynomialJet
          (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
            1 0 (0,1) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t)) t) :
    ∀ t, max T (max 0 (Real.log 4/2)) ≤ t →
      circularPolynomialJet
        (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (0,1) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t=
        spectralFreeSecondColumn ell q t := by
  let P := spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
    1 0 (0,1) (j+1)
  let Y := fun s => circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s
  let S := max T (max 0 (Real.log 4/2))
  obtain ⟨C,hC,hb⟩ := spectralFreeSecondColumn_remainder ell q νp hq j
  intro t ht
  apply circular_fast_decay_unique νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
    1 (by omega) 0 (2*((j+1 : ℕ) : ℝ)) (C+‖w‖) S (fun _ => 0) Y
    (spectralFreeSecondColumn ell q) (by simp) (fun s hs => hY s ((le_max_left _ _).trans hs))
    (fun s _ => spectralFreeSecondColumn_hasDerivAt ell q νp hq s) _ hgap t ht
  intro s hs
  have hs0 : 0 ≤ s := (le_max_left 0 _).trans ((le_max_right T _).trans hs)
  have hsl : Real.log 4/2 ≤ s := (le_max_right 0 _).trans ((le_max_right T _).trans hs)
  have he : Real.exp (-(2*((j+2 : ℕ) : ℝ))*s) ≤
      Real.exp (-(2*((j+1 : ℕ) : ℝ))*s) := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  change ‖(circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s)-
    spectralFreeSecondColumn ell q s‖ ≤ _
  calc
    _ ≤ ‖circularPolynomialJet P s-spectralFreeSecondColumn ell q s‖+
        ‖circularUnweight (2*((j+1 : ℕ) : ℝ)) w s‖ := by
      rw [show circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s-
        spectralFreeSecondColumn ell q s=(circularPolynomialJet P s-
          spectralFreeSecondColumn ell q s)+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s by abel]
      exact norm_add_le _ _
    _ ≤ C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*s)+
        Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)*‖w‖ :=
      add_le_add (by simpa only [norm_sub_rev] using hb s hsl) (circularUnweight_norm _ _ _)
    _ ≤ C*Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)+
        Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)*‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left he hC) le_rfl
    _ = _ := by ring


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalFreeSecondLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical second column converges to the explicit free angular H column. -/

open Filter Topology Set Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_circular_second_H_limit
    (ν m νp νm : ℕ → ℂ) (ν₀ m₀ νp₀ q : ℂ) (ell : ℕ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hp : Tendsto νp atTop (𝓝 νp₀))
    (hn : Tendsto νm atTop (𝓝 ((ell : ℂ)-2*q))) (hq : -1 < q.re)
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (W : ℕ → ℝ → E₄)
    (hW : ∀ᶠ n in atTop, ∀ t, 0 ≤ t → HasDerivAt (W n)
      (circularLeadingField t (W n t)+circularBoundedField (νp n) (νm n)
        ((ell*(ell+10) : ℕ) : ℂ) n (radialExteriorCanonical (ν n) n (m n) L t).1
          (W n t)) t)
    (heW : ∀ᶠ n in atTop, ∀ J : ℕ, ∃ k : ℕ, J ≤ k ∧ ∃ u : CircularTailSpace,
      ∀ t, 0 ≤ t → W n t=circularPolynomialJet
        (spectralOutgoingPolynomial (νp n) (νm n) ((ell*(ell+10) : ℕ) : ℂ) n
          (radialExteriorExpansion (ν n) n (m n) k) (0,1) k) t+
            circularUnweight (2*(k : ℝ)) u t) :
    ∃ T : ℝ, 0 ≤ T ∧ L ≤ T ∧
      TendstoUniformlyOn W (spectralFreeSecondColumn ell q) atTop (Ici T) := by
  let η : ℂ := ((ell*(ell+10) : ℕ) : ℂ)
  let νm₀ : ℂ := (ell : ℂ)-2*q
  obtain ⟨j,hj⟩ := exists_nat_gt (max (radialExteriorMatrixBound ν₀)
    (circularFieldBound νp₀ νm₀ η 1 0))
  have hj₁ : radialExteriorMatrixBound ν₀ < 2*((j+1 : ℕ) : ℝ) := by
    have hh := (le_max_left (radialExteriorMatrixBound ν₀)
      (circularFieldBound νp₀ νm₀ η 1 0)).trans_lt hj
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj₂ : circularFieldBound νp₀ νm₀ η 1 0 < 2*((j+1 : ℕ) : ℝ) := by
    have hh := (le_max_right (radialExteriorMatrixBound ν₀)
      (circularFieldBound νp₀ νm₀ η 1 0)).trans_lt hj
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨T,ρ,hT,hLT,_hρ,_hρ1,v,w,_hvw,hlim,_hlimn,_hlim₀,hactual,hfree⟩ :=
    exists_canonical_circular_solution_limit ν m νp νm ν₀ m₀ νp₀ νm₀ η
      hν hm hp hn δ L hδ hsmall hX (j+1) hj₁ hj₂ (0,1)
  let U := fun n => spectralOutgoingPolynomial (νp n) (νm n) η n
    (radialExteriorExpansion (ν n) n (m n) (j+1)) (0,1) (j+1)
  let Y := fun n t => circularPolynomialJet (U n) t+
    circularUnweight (2*((j+1 : ℕ) : ℝ)) (v n) t
  let Y₀ := fun t => circularPolynomialJet
    (spectralOutgoingPolynomial νp₀ νm₀ η 1 0 (0,1) (j+1)) t+
      circularUnweight (2*((j+1 : ℕ) : ℝ)) w t
  have heq : ∀ᶠ n in atTop, ∀ t, T ≤ t → Y n t=W n t := by
    filter_upwards [hactual,hW,heW,eventually_ge_atTop 1] with n han hwn hen hnn
    exact circular_expansion_matches_allOrders (ν n) (νp n) (νm n) η (m n) n hnn
      (0,1) (j+1) (v n) ρ T hT
      (fun t => (radialExteriorCanonical (ν n) n (m n) L t).1) (Y n) (W n)
      (fun t ht => (han.2 t ht).1) (fun t ht => (han.2 t ht).2)
      (fun t ht => hwn t (hT.trans ht)) (fun _ _ => rfl) hen han.1
  let S := max T (max 0 (Real.log 4/2))
  have hH : ∀ t, S ≤ t → Y₀ t=spectralFreeSecondColumn ell q t :=
    spectralFreeSecondColumn_eq_correction ell q νp₀ hq j w T hj₂ hfree
  refine ⟨S,(le_max_left 0 _).trans (le_max_right T _),
    hLT.trans (le_max_left T _),?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) ε hε,heq] with n hn he t ht
  have htT : T ≤ t := (le_max_left T _).trans ht
  rw [← he t htT,← hH t ht]
  exact hn t (hT.trans htT)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalFixedSecond
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Convergence of the canonical second column at a fixed exterior endpoint. -/

open Filter Topology Set Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_circular_second_H_fixed_limit
    (ν m νp νm : ℕ → ℂ) (ν₀ m₀ νp₀ q : ℂ) (ell : ℕ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hp : Tendsto νp atTop (𝓝 νp₀))
    (hn : Tendsto νm atTop (𝓝 ((ell : ℂ)-2*q))) (hq : -1 < q.re)
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (W : ℕ → ℝ → E₄)
    (hW : ∀ᶠ n in atTop, ∀ t, 0 ≤ t → HasDerivAt (W n)
      (circularLeadingField t (W n t)+circularBoundedField (νp n) (νm n)
        ((ell*(ell+10) : ℕ) : ℂ) n (radialExteriorCanonical (ν n) n (m n) L t).1
          (W n t)) t)
    (heW : ∀ᶠ n in atTop, ∀ J : ℕ, ∃ k : ℕ, J ≤ k ∧ ∃ u : CircularTailSpace,
      ∀ t, 0 ≤ t → W n t=circularPolynomialJet
        (spectralOutgoingPolynomial (νp n) (νm n) ((ell*(ell+10) : ℕ) : ℂ) n
          (radialExteriorExpansion (ν n) n (m n) k) (0,1) k) t+
            circularUnweight (2*(k : ℝ)) u t)
    (A : ℝ) (hA : 0 ≤ A)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ∀ t ∈ Ici A,
      ‖spectralDiagonalCoefficient n (radialExteriorCanonical (ν n) n (m n) L t).1‖+
      ‖spectralCrossCoefficient n (radialExteriorCanonical (ν n) n (m n) L t).1‖ ≤ ε n) :
    TendstoUniformlyOn W (spectralFreeSecondColumn ell q) atTop (Ici A) := by
  obtain ⟨T,_hT,_hLT,hlim⟩ := canonical_circular_second_H_limit
    ν m νp νm ν₀ m₀ νp₀ q ell hν hm hp hn hq δ L hδ hsmall hX W hW heW
  apply circularSolutions_tail_uniform_limit νp νm
    νp₀ ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
    hp hn id (eventually_ge_atTop 1)
    (fun n t => (radialExteriorCanonical (ν n) n (m n) L t).1)
    ε hε hεlim A T W (spectralFreeSecondColumn ell q) _ _ hc hlim
  · exact hW.mono (fun n h t ht => h t (hA.trans ht))
  · exact fun t _ => spectralFreeSecondColumn_hasDerivAt ell q νp₀ hq t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHomotopyHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphy in the actual spectral variable -/

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn spectralHomotopyDeterminant

theorem spectralQ_re (ell : ℕ) (h b : ℝ) (z : ℂ) :
    (spectralQ ell h b z).re = z.re + (ell : ℝ) / 2 := by simp [spectralQ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicFixedLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual holomorphic columns converge on a fixed exterior interval. -/

open Filter Topology Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_holomorphic_H_fixed_limit
    (ν m lam : ℕ → ℂ) (b : ℝ) (m₀ lam₀ : ℂ) (ell : ℕ)
    (hν : Tendsto ν atTop (𝓝 (2*Complex.I*(b : ℂ))))
    (hm : Tendsto m atTop (𝓝 m₀)) (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hlam₀ : -(1/32 : ℝ) ≤ lam₀.re)
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (Y Z : ℕ → ℂ → ℝ → E₄)
    (hY : ∀ᶠ n in atTop, IsCanonicalHolomorphicColumn (ν n) ((ell*(ell+10) : ℕ) : ℂ)
      (m n) n L (1,0) (Y n))
    (hZ : ∀ᶠ n in atTop, IsCanonicalHolomorphicColumn (ν n) ((ell*(ell+10) : ℕ) : ℂ)
      (m n) n L (0,1) (Z n))
    (A : ℝ) (hA : 0 ≤ A)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ∀ t ∈ Ici A,
      ‖spectralDiagonalCoefficient n (radialExteriorCanonical (ν n) n (m n) L t).1‖+
      ‖spectralCrossCoefficient n (radialExteriorCanonical (ν n) n (m n) L t).1‖ ≤ ε n) :
    TendstoUniformlyOn (fun n => Y n (lam n))
      (spectralFreeFirstColumn ell (spectralQ ell 1 b lam₀)) atTop (Ici A) ∧
    TendstoUniformlyOn (fun n => Z n (lam n))
      (spectralFreeSecondColumn ell (spectralQ ell (-1) b lam₀)) atTop (Ici A) := by
  let ν₀ : ℂ := 2*Complex.I*(b : ℂ)
  have hp : Tendsto (fun n => ν n-2*lam n) atTop
      (𝓝 ((ell : ℂ)-2*spectralQ ell 1 b lam₀)) := by
    convert hν.sub (hlam.const_mul 2) using 1
    all_goals try with_reducible_and_instances rfl
    congr 1
    unfold spectralQ
    push_cast
    ring
  have hn : Tendsto (fun n => star (ν n)-2*lam n) atTop
      (𝓝 ((ell : ℂ)-2*spectralQ ell (-1) b lam₀)) := by
    convert hν.star.sub (hlam.const_mul 2) using 1
    all_goals try with_reducible_and_instances rfl
    congr 1
    simp only [spectralQ,star_mul,star_ofNat,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  have hq (h : ℝ) : -1 < (spectralQ ell h b lam₀).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hlimY := canonical_circular_first_H_fixed_limit ν m
    (fun n => ν n-2*lam n) (fun n => star (ν n)-2*lam n)
    ν₀ m₀ ((ell : ℂ)-2*spectralQ ell (-1) b lam₀) (spectralQ ell 1 b lam₀) ell
    hν hm hp hn (hq 1) δ L hδ hsmall hX (fun n => Y n (lam n))
    (hY.mono (fun n hy t ht => hy.1 (lam n) t ht))
    (hY.mono (fun n hy J => hy.2.2.2 (lam n) J)) A hA ε hε hεlim hc
  have hlimZ := canonical_circular_second_H_fixed_limit ν m
    (fun n => ν n-2*lam n) (fun n => star (ν n)-2*lam n)
    ν₀ m₀ ((ell : ℂ)-2*spectralQ ell 1 b lam₀) (spectralQ ell (-1) b lam₀) ell
    hν hm hp hn (hq (-1)) δ L hδ hsmall hX (fun n => Z n (lam n))
    (hZ.mono (fun n hz t ht => hz.1 (lam n) t ht))
    (hZ.mono (fun n hz J => hz.2.2.2 (lam n) J)) A hA ε hε hεlim hc
  exact ⟨hlimY,hlimZ⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingCanonicalFixed
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-interval convergence for the actual shooting-profile outgoing columns. -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialShootingNu_parameter_tendsto
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => radialShootingNu n (z n)) atTop
      (𝓝 (2*Complex.I*(radialShootingB (profileMatchingParameter z₀) : ℂ))) := by
  have ht := radialShootingNu_subsequence_tendsto id strictMono_id z z₀ hz
  have he : -2*radialShootingQ z₀=
      2*Complex.I*(radialShootingB (profileMatchingParameter z₀) : ℂ) := by
    unfold radialShootingQ
    ring
  simpa only [Function.id_def,he] using ht

theorem radialShooting_canonical_fixed_limit
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (ell : ℕ)
    (Y Z : ℕ → ℂ → ℝ → E₄)
    (hY : ∀ᶠ n in atTop, IsCanonicalHolomorphicColumn (radialShootingNu n (z n))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z n)) n
      (Real.log innerBoundaryRadius) (1,0) (Y n))
    (hZ : ∀ᶠ n in atTop, IsCanonicalHolomorphicColumn (radialShootingNu n (z n))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z n)) n
      (Real.log innerBoundaryRadius) (0,1) (Z n))
    (lam : ℕ → ℂ) (lam₀ : ℂ) (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hlam₀ : -(1/32 : ℝ) ≤ lam₀.re)
    (A : ℝ) (hA : 0 ≤ A) (hLA : Real.log innerBoundaryRadius ≤ A) :
    TendstoUniformlyOn (fun n => Y n (lam n))
      (spectralFreeFirstColumn ell
        (spectralQ ell 1 (radialShootingB (profileMatchingParameter z₀)) lam₀)) atTop (Ici A) ∧
    TendstoUniformlyOn (fun n => Z n (lam n))
      (spectralFreeSecondColumn ell
        (spectralQ ell (-1) (radialShootingB (profileMatchingParameter z₀)) lam₀)) atTop (Ici A) := by
  let ν := fun n => radialShootingNu n (z n)
  let m := fun n => radialShootingM (z n)
  let b := radialShootingB (profileMatchingParameter z₀)
  have hν : Tendsto ν atTop (𝓝 (2*Complex.I*(b : ℂ))) :=
    radialShootingNu_parameter_tendsto z z₀ hz
  have hm : Tendsto m atTop (𝓝 (radialShootingM z₀)) :=
    continuous_radialShootingM.continuousAt.tendsto.comp hz
  have hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n)
      (Real.log innerBoundaryRadius) := by
    filter_upwards [radialShootingExterior_exists] with n hn
    exact hn (z n)
  obtain ⟨δ,ρ,hδ,_hδm,hsmall,_hρ,_hu,_hl⟩ := radialShooting_free_annulus z₀
  obtain ⟨ε,hε,hεlim,hc⟩ := radialShooting_spectralCoefficients_uniform_small
  apply canonical_holomorphic_H_fixed_limit ν m lam b (radialShootingM z₀) lam₀ ell
    hν hm hlam hlam₀ δ (Real.log innerBoundaryRadius) hδ hsmall hX Y Z hY hZ
    A hA ε hε hεlim
  filter_upwards [hc] with n hn t ht
  exact hn (z n) t (hLA.trans ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second physical free column has the opposite imaginary H argument. -/

namespace DefocusingNLS

theorem spectralPhysicalJet_star (ν : ℂ) (Y : ℝ → ℂ × ℂ) (r : ℝ) :
    spectralPhysicalJet (star ν) (fun t => star (Y t)) r=star (spectralPhysicalJet ν Y r) := by
  apply Prod.ext <;>
    simp [spectralPhysicalJet,Prod.star_def,star_add,star_mul,star_div₀,
      ← Complex.exp_conj]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalBasis
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified H columns solve exactly the physical free system. -/

namespace DefocusingNLS

theorem spectralFreeNegativePhysical_eq (ell : ℕ) (b : ℝ) (ζ : ℂ) (r : ℝ) :
    spectralFreeNegativePhysical ell b ζ r=
      (0,spectralPhysicalJet ((ell : ℂ)-2*spectralQ ell (-1) b ζ)
        (fun t => (spectralFreeSecondColumn ell (spectralQ ell (-1) b ζ) t).2) r) := by
  unfold spectralFreeNegativePhysical
  rw [← spectralPhysicalJet_star]
  congr 2
  simp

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

theorem spectralValueDet_tendsto (u v : ℕ → ℂ × ℂ) (u₀ v₀ : ℂ × ℂ)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => spectralValueDet (u n) (v n)) atTop (𝓝 (spectralValueDet u₀ v₀)) :=
  (hu.fst_nhds.mul hv.snd_nhds).sub (hu.snd_nhds.mul hv.fst_nhds)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalRobinLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Convergence of normalized column values and derivatives passes through
the physical scaling and the exact outgoing Robin matrix. -/

open Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalJet_tendsto (ν : ℕ → ℂ) (ν₀ : ℂ)
    (Y : ℕ → ℝ → ℂ × ℂ) (Y₀ : ℝ → ℂ × ℂ) (r : ℝ)
    (hν : Tendsto ν atTop (𝓝 ν₀))
    (hY : Tendsto (fun n => Y n (Real.log r)) atTop (𝓝 (Y₀ (Real.log r)))) :
    Tendsto (fun n => spectralPhysicalJet (ν n) (Y n) r) atTop
      (𝓝 (spectralPhysicalJet ν₀ Y₀ r)) := by
  have he := Complex.continuous_exp.continuousAt.tendsto.comp
    (hν.mul_const (Real.log r : ℂ))
  exact (he.mul hY.fst_nhds).prodMk_nhds
    ((he.div_const (r : ℂ)).mul ((hν.mul hY.fst_nhds).add hY.snd_nhds))

theorem spectralPhysicalPair_tendsto (νp νm : ℕ → ℂ) (νp₀ νm₀ : ℂ)
    (Y : ℕ → ℝ → E₄) (Y₀ : ℝ → E₄) (r : ℝ)
    (hp : Tendsto νp atTop (𝓝 νp₀)) (hm : Tendsto νm atTop (𝓝 νm₀))
    (hY : Tendsto (fun n => Y n (Real.log r)) atTop (𝓝 (Y₀ (Real.log r)))) :
    Tendsto (fun n => spectralPhysicalPair (νp n) (νm n) (Y n) r) atTop
      (𝓝 (spectralPhysicalPair νp₀ νm₀ Y₀ r)) := by
  exact (spectralPhysicalJet_tendsto νp νp₀ _ _ r hp hY.fst_nhds).prodMk_nhds
    (spectralPhysicalJet_tendsto νm νm₀ _ _ r hm hY.snd_nhds)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting canonical physical columns are the H basis used at the core. -/

open Filter Topology Set
namespace DefocusingNLS

theorem spectralFreeExponent (ell : ℕ) (h b : ℝ) (ζ : ℂ) :
    (ell : ℂ)-2*spectralQ ell h b ζ=2*(h : ℂ)*Complex.I*(b : ℂ)-2*ζ := by
  unfold spectralQ
  ring

theorem spectralFreePhysicalPair_first (ell : ℕ) (b : ℝ) (ζ : ℂ) (r : ℝ) :
    spectralPhysicalPair (2*Complex.I*(b : ℂ)-2*ζ)
      (star (2*Complex.I*(b : ℂ))-2*ζ)
      (spectralFreeFirstColumn ell (spectralQ ell 1 b ζ)) r=
      spectralFreePositivePhysical ell b ζ r := by
  have he : (ell : ℂ)-2*spectralQ ell 1 b ζ=2*Complex.I*(b : ℂ)-2*ζ := by
    simpa only [Complex.ofReal_one,mul_one] using spectralFreeExponent ell 1 b ζ
  rw [spectralFreePositivePhysical,he]
  apply Prod.ext
  · rfl
  · simp [spectralPhysicalPair,spectralFreeFirstColumn,spectralPhysicalJet]

theorem spectralFreePhysicalPair_second (ell : ℕ) (b : ℝ) (ζ : ℂ) (r : ℝ) :
    spectralPhysicalPair (2*Complex.I*(b : ℂ)-2*ζ)
      (star (2*Complex.I*(b : ℂ))-2*ζ)
      (spectralFreeSecondColumn ell (spectralQ ell (-1) b ζ)) r=
      spectralFreeNegativePhysical ell b ζ r := by
  have he : (ell : ℂ)-2*spectralQ ell (-1) b ζ=star (2*Complex.I*(b : ℂ))-2*ζ := by
    rw [spectralFreeExponent]
    simp only [Complex.ofReal_neg,Complex.ofReal_one,Complex.star_def,map_mul,map_ofNat,
      Complex.conj_I,Complex.conj_ofReal]
    ring
  rw [spectralFreeNegativePhysical_eq,he]
  apply Prod.ext
  · simp [spectralPhysicalPair,spectralFreeSecondColumn,spectralPhysicalJet]
  · rfl


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMovingParameterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Moving-parameter convergence detects the joint spectral-parameter limit. -/

open Filter Topology
namespace DefocusingNLS

theorem spectral_joint_of_moving_parameters {E : Type*} [TopologicalSpace E]
    (F : ℕ → ℂ → E) (z : ℂ) (v : E)
    (h : ∀ lam : ℕ → ℂ, Tendsto lam atTop (𝓝 z) →
      Tendsto (fun n => F n (lam n)) atTop (𝓝 v)) :
    Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 v) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hN : Tendsto (fun n => (ns n).1) atTop atTop := tendsto_fst.comp hns
  have hz : Tendsto (fun n => (ns n).2) atTop (𝓝 z) := tendsto_snd.comp hns
  obtain ⟨φ,hφ,hNφ⟩ := strictMono_subseq_of_tendsto_atTop hN
  let N := fun n => (ns (φ n)).1
  let lam := fun n => (ns (φ n)).2
  let le := radialParameterExtension N lam z
  have hle : Tendsto le atTop (𝓝 z) :=
    radialParameterExtension_tendsto N hNφ lam z (hz.comp hφ.tendsto_atTop)
  refine ⟨φ,?_⟩
  have hh := (h le hle).comp hNφ.tendsto_atTop
  simpa only [Function.comp_def,le,radialParameterExtension_apply N hNφ,lam,N] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingCanonicalValueDet
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joint convergence of the canonical outgoing value determinant. -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialShooting_canonical_valueDet_joint_limit
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (ell : ℕ)
    (Y Z : ℕ → ℂ → ℝ → E₄)
    (hY : ∀ᶠ n in atTop, IsCanonicalHolomorphicColumn (radialShootingNu n (z n))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z n)) n
      (Real.log innerBoundaryRadius) (1,0) (Y n))
    (hZ : ∀ᶠ n in atTop, IsCanonicalHolomorphicColumn (radialShootingNu n (z n))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z n)) n
      (Real.log innerBoundaryRadius) (0,1) (Z n))
    (R : ℝ) (hR : 1 ≤ R) (hLR : Real.log innerBoundaryRadius ≤ Real.log R)
    (lam₀ : ℂ) (hlam₀ : -(1/32 : ℝ) ≤ lam₀.re)
    : Tendsto (fun p : ℕ × ℂ => spectralValueDet (spectralPhysicalValueMap (spectralPhysicalPair (radialShootingNu p.1 (z p.1)-2*p.2) (star (radialShootingNu p.1 (z p.1))-2*p.2) (Y p.1 p.2) R)) (spectralPhysicalValueMap (spectralPhysicalPair (radialShootingNu p.1 (z p.1)-2*p.2) (star (radialShootingNu p.1 (z p.1))-2*p.2) (Z p.1 p.2) R)))
      (atTop ×ˢ 𝓝 lam₀) (𝓝 (spectralValueDet
        (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z₀)) lam₀ R))
        (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z₀)) lam₀ R)))) := by
  refine spectral_joint_of_moving_parameters (fun n lam => spectralValueDet (spectralPhysicalValueMap (spectralPhysicalPair (radialShootingNu n (z n)-2*lam) (star (radialShootingNu n (z n))-2*lam) (Y n lam) R)) (spectralPhysicalValueMap (spectralPhysicalPair (radialShootingNu n (z n)-2*lam) (star (radialShootingNu n (z n))-2*lam) (Z n lam) R))) lam₀ _ ?_
  intro lam hlam
  obtain ⟨hYlim,hZlim⟩ := radialShooting_canonical_fixed_limit z z₀ hz ell Y Z hY hZ
    lam lam₀ hlam hlam₀ (Real.log R) (Real.log_nonneg hR) hLR
  have hν := radialShootingNu_parameter_tendsto z z₀ hz
  have hp := hν.sub (hlam.const_mul 2)
  have hm := hν.star.sub (hlam.const_mul 2)
  have hPY := spectralPhysicalPair_tendsto _ _ _ _ (fun n => Y n (lam n)) _ R hp hm
    (hYlim.tendsto_at (le_refl (Real.log R)))
  have hPZ := spectralPhysicalPair_tendsto _ _ _ _ (fun n => Z n (lam n)) _ R hp hm
    (hZlim.tendsto_at (le_refl (Real.log R)))
  have hD := spectralValueDet_tendsto _ _ _ _
    (spectralPhysicalValueMap.continuous.continuousAt.tendsto.comp hPY)
    (spectralPhysicalValueMap.continuous.continuousAt.tendsto.comp hPZ)
  simpa only [Function.comp_def,spectralFreePhysicalPair_first,spectralFreePhysicalPair_second] using hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCanonicalValueDet
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joint convergence of the canonical outgoing value determinant. -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatchedCanonicalValueDet_joint_tendsto_oai
    (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (ell : ℕ)
    (Y Z : ℕ → ℂ → ℝ → E₄)
    (hY : ∀ i, IsCanonicalHolomorphicColumn
      (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i))
      (s i+radialInnerShootingThreshold) (Real.log innerBoundaryRadius) (1,0) (Y i))
    (hZ : ∀ i, IsCanonicalHolomorphicColumn
      (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i))
      (s i+radialInnerShootingThreshold) (Real.log innerBoundaryRadius) (0,1) (Z i))
    (R : ℝ) (hR : innerBoundaryRadius < R)
    (lam₀ : ℂ) (hlam₀ : -(1/32 : ℝ) ≤ lam₀.re)
    : Tendsto (fun p : ℕ × ℂ => spectralValueDet (spectralPhysicalValueMap (spectralPhysicalPair (radialShootingNu (s p.1+radialInnerShootingThreshold) (z p.1)-2*p.2) (star (radialShootingNu (s p.1+radialInnerShootingThreshold) (z p.1))-2*p.2) (Y p.1 p.2) R)) (spectralPhysicalValueMap (spectralPhysicalPair (radialShootingNu (s p.1+radialInnerShootingThreshold) (z p.1)-2*p.2) (star (radialShootingNu (s p.1+radialInnerShootingThreshold) (z p.1))-2*p.2) (Z p.1 p.2) R)))
      (atTop ×ˢ 𝓝 lam₀) (𝓝 (spectralValueDet
        (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z₀)) lam₀ R))
        (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z₀)) lam₀ R)))) := by
  let N := fun i => s i+radialInnerShootingThreshold
  have hN : StrictMono N := fun i j hij => Nat.add_lt_add_right (hs hij) _
  let ze := radialIndexedExtension N z (fun _ => z₀)
  have hze : Tendsto ze atTop (𝓝 z₀) := radialIndexedExtension_constant_tendsto N hN z z₀ hz
  obtain ⟨Ye,hYe,hYc⟩ := radialCanonicalExtension N hN z z₀ ell (1,0) Y hY
  obtain ⟨Ze,hZe,hZc⟩ := radialCanonicalExtension N hN z z₀ ell (0,1) Z hZ
  have hR1 : 1 ≤ R := innerBoundaryRadius_bounds.1.trans hR.le
  have hlog : Real.log innerBoundaryRadius ≤ Real.log R :=
    Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hR.le
  have hh := radialShooting_canonical_valueDet_joint_limit ze z₀ hze ell Ye Ze hYc hZc
    R hR1 hlog lam₀ hlam₀
  have hmap : Tendsto (fun p : ℕ × ℂ => (N p.1,p.2))
      (atTop ×ˢ 𝓝 lam₀) (atTop ×ˢ 𝓝 lam₀) :=
    hN.tendsto_atTop.prodMap tendsto_id
  have hh' := hh.comp hmap
  simpa only [Function.comp_def,ze,radialIndexedExtension_apply N hN,hYe,hZe,N] using hh'

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedCanonicalValueDet_joint_tendsto_oai := @OAI.DefocusingNLS.radialMatchedCanonicalValueDet_joint_tendsto_oai
