-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatched_eventually_mode_line
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:42:08.607859+00:00
-- url     : https://prove2.me/submissions/0317167d-c8b9-4968-92d6-44cca24da347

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
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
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
import Definitions.hex_d6.hex_66.Def_OAIQ533NLSB011
import Theorems.hex_33.hex_80.Thm_OAI_DefocusingNLS_radialMatchedCanonicalPencil_eventually_simple
import Theorems.hex_86.hex_ec.Thm_OAI_DefocusingNLS_radialMatchedCanonicalValueDet_joint_tendsto
import Theorems.hex_76.hex_9a.Thm_OAI_DefocusingNLS_radialMatchedPhysical_pencil_lift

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileQuotientAlgebra
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Denominator and quotient estimates used by the free profile certificate. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

theorem matched_denominator_ne_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (r s : ℂ) (ρ : ℝ) (hr : ‖r+s‖ ≤ ρ)
    (hgap : ρ*‖A 0 0‖ < ‖A 0 1-s*A 0 0‖) : A 0 0*r+A 0 1 ≠ 0 := by
  have h := matched_denominator_lower A r s ρ hr
  intro hz
  rw [hz, norm_zero] at h
  linarith

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileNonvanishing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The computed denominator gap proves that the actual free slow profile is nonzero. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

attribute [local irreducible] backwardProduct normalizedMatchingB normalizedMatchingC
  profileProduct

/-- No zero of H occurs anywhere in the certificate's full parameter square. -/
theorem free_profile_nonzero (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    regularizedSlowSolution (-Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)) 6
      (-(Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ))) ≠ 0 := by
  let q : ℂ := -Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)
  let s : ℂ := Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)
  let R := normalizedMatchingB q 6 s 34/normalizedMatchingC q 6 s 34
  let A : Matrix (Fin 2) (Fin 2) ℂ := normalizedProfile b z
  obtain ⟨hC, hR⟩ := profile_tail_disk b z hz
  have hg := normalized_denominator_gap b z hb hz
  simp only [← Complex.ofReal_add] at hg
  have hn : A 0 0*R+A 0 1 ≠ 0 := by
    apply matched_denominator_ne_zero A R (s/5) (((centerZ : ℝ)+z)/5) hR
    dsimp only [A, s]
    linarith
  have hq : -1 < q.re := by dsimp [q] <;> norm_num
  have hsre : s.re = 0 := by simp [s]
  have hsim : s.im ≠ 0 := by simpa [s] using (actualZ_pos z hz).ne'
  have hc := congrFun (normalizedMatching_ratio_column q 5 34 s (by decide)
    hq hsre hsim hC) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul, slowBoundaryColumn] at hc
  intro hH
  have he : A 0 0*R+A 0 1 = 0 := by
    dsimp only [A, normalizedProfile]
    unfold profileProduct
    simp only [Matrix.smul_apply, smul_eq_mul]
    have he0 : regularizedSlowSolution q 6 (-s) = 0 := hH
    rw [he0, mul_zero] at hc
    change backwardProduct 5 s q 34 0 0*R+backwardProduct 5 s q 34 0 1 = 0 at hc
    calc
      _ = ((Nat.factorial 34 : ℂ)⁻¹/centralM)*
        (backwardProduct 5 s q 34 0 0*R+backwardProduct 5 s q 34 0 1) := by
          change (((Nat.factorial 34 : ℂ)⁻¹*backwardProduct 5 s q 34 0 0)/centralM)*R+
            ((Nat.factorial 34 : ℂ)⁻¹*backwardProduct 5 s q 34 0 1)/centralM = _
          ring
      _ = 0 := by rw [hc]; ring
  exact hn he

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileQuotientContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual free-profile quotient on the certified disk. -/

namespace DefocusingNLS.ProfileCertificate

theorem continuous_diskProfile : Continuous diskProfile := by
  let p : Metric.closedBall (0 : ℂ) (radius : ℝ) → ℝ × ℝ :=
    fun w => ((centerB : ℝ)+w.val.re, (centerZ : ℝ)+w.val.im)
  have hp : Continuous p := by unfold p; fun_prop
  have hm : ∀ w, p w ∈ freeParameterRectangle := by
    intro w
    obtain ⟨hb, hz⟩ := disk_coordinates w
    dsimp [p, freeParameterRectangle]
    have hc : 0 ≤ (centerB : ℝ) := by norm_num [centerB]
    have hb' := (abs_add_le (centerB : ℝ) w.val.re).trans
      (add_le_add (le_of_eq (abs_of_nonneg hc)) hb)
    obtain ⟨hzl, hzu⟩ := abs_le.mp hz
    norm_num [centerB, centerZ, radius] at hb hb' hzl hzu ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have h0 := (continuousOn_free_regularizedSlowSolution 0 (by norm_num) 6).comp_continuous hp hm
  have h1 := (continuousOn_free_regularizedSlowSolution 1 (by norm_num) 7).comp_continuous hp hm
  dsimp only [Function.comp_def] at h0 h1
  have hq : Continuous (fun w => freeShiftedQ 0 (p w)) := by
    unfold freeShiftedQ p
    fun_prop
  have he (w) : freeShiftedQ 1 (p w) = freeShiftedQ 0 (p w)+1 := by
    unfold freeShiftedQ
    push_cast
    ring
  simp_rw [he] at h1
  have hn (w) : regularizedSlowSolution (freeShiftedQ 0 (p w)) 6
      (freeSpatialArgument (p w)) ≠ 0 := by
    obtain ⟨hb, hz⟩ := disk_coordinates w
    simpa only [freeShiftedQ, freeSpatialArgument, p, Complex.ofReal_zero, zero_sub, neg_mul] using
      free_profile_nonzero w.val.re w.val.im hb hz
  convert! (hq.mul h1).div h0 hn using 1
  all_goals try with_reducible_and_instances rfl
  unfold diskProfile freeProfileJ freeShiftedQ freeSpatialArgument p
  funext w
  simp only [Pi.mul_apply, Pi.div_apply, Complex.ofReal_zero, zero_sub, neg_mul]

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
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem harmonicRadialState_zero_of_zero (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (η lam : ℂ) (hQ : ContinuousOn Q (Ioi 0)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q η lam f g)
    (t : ℝ) (ht : 0 < t) (hz : harmonicRadialState f g t=0)
    (r : ℝ) (hr : 0 < r) : harmonicRadialState f g r=0 := by
  let Z := harmonicRadialState f g
  let A := spectralPhysicalCircularField (-2*(a : ℂ)+2*Complex.I*(b : ℂ)-2*lam)
    (-2*(a : ℂ)-2*Complex.I*(b : ℂ)-2*lam) η m
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt Z (A (Q x) x (Z x)) x :=
    harmonicRadialState_hasDerivAt a b m Q f g η lam hf hg he x hx
  have hc : Continuous Z :=
    (hf.continuous.prodMk (hf.continuous_deriv (by norm_num))).prodMk
      (hg.continuous.prodMk (hg.continuous_deriv (by norm_num)))
  by_cases hrt : r ≤ t
  · obtain ⟨C,hC⟩ := spectralPhysicalCircularField_bounded_on _ _ η m Q r t hr
      (hQ.mono (fun x hx => hr.trans_le hx.1))
    exact spectral_zero_on_annulus Z (fun x => A (Q x) x (Z x)) r t C hc.continuousOn
      (fun x hx => hd x (hr.trans_le hx.1)) (fun x hx => hC x hx (Z x)) hz r ⟨le_rfl,hrt⟩
  · have htr : t ≤ r := le_of_not_ge hrt
    obtain ⟨C,hC⟩ := spectralPhysicalCircularField_bounded_on _ _ η m Q t r ht
      (hQ.mono (fun x hx => ht.trans_le hx.1))
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc.continuousOn
      (fun x hx => (hd x (ht.trans_le hx.1)).hasDerivWithinAt) hz
      (fun x hx => hC x ⟨hx.1,hx.2.le⟩ (Z x)) r ⟨htr,le_rfl⟩

theorem harmonicRadialEigenpair_nonzero_on_ball (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (η lam : ℂ) (hQ : ContinuousOn Q (Ioi 0)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q η lam f g)
    (hne : ∃ r : ℝ, 0 < r ∧ (f r ≠ 0 ∨ g r ≠ 0)) (R : ℝ) (hR : 0 < R) :
    ∃ r ∈ Ioc 0 R, f r ≠ 0 ∨ g r ≠ 0 := by
  by_contra h
  push Not at h
  have hzero (r : ℝ) (hr : r ∈ Ioc 0 R) : f r=0 ∧ g r=0 := by
    have hh := h r hr
    tauto
  let t := R/2
  have ht : t ∈ Ioo 0 R := by dsimp [t]; constructor <;> linarith
  have hfe : f =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hzero r ⟨hr.1,hr.2.le⟩).1
  have hge : g =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hzero r ⟨hr.1,hr.2.le⟩).2
  have hz : harmonicRadialState f g t=0 := by
    simp only [harmonicRadialState,hfe.eq_of_nhds,hge.eq_of_nhds,
      hfe.deriv_eq,hge.deriv_eq,deriv_const]
    rfl
  obtain ⟨r,hr,hn⟩ := hne
  have hh := harmonicRadialState_zero_of_zero a b m Q f g η lam hQ hf hg he t ht.1 hz r hr
  rcases hn with hn | hn
  · exact hn (congrArg (fun Z : E₄ => Z.1.1) hh)
  · exact hn (congrArg (fun Z : E₄ => Z.2.1) hh)

theorem harmonicRadialEigenpair_zero_of_ball (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (η lam : ℂ) (hQ : ContinuousOn Q (Ioi 0)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q η lam f g)
    (R : ℝ) (hR : 0 < R) (hz : ∀ r ∈ Ioc 0 R, f r=0 ∧ g r=0) :
    ∀ r : ℝ, 0 < r → f r=0 ∧ g r=0 := by
  intro r hr
  have hn : ¬(f r ≠ 0 ∨ g r ≠ 0) := by
    intro hn
    obtain ⟨t,ht,htn⟩ := harmonicRadialEigenpair_nonzero_on_ball a b m Q f g η lam
      hQ hf hg he ⟨r,hr,hn⟩ R hR
    rcases htn with htn | htn
    · exact htn (hz t ht).1
    · exact htn (hz t ht).2
  tauto

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HarmonicRadialLinearCombination
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linear combinations and uniqueness for the coupled radial equation -/

open Set
open scoped ContDiff

namespace DefocusingNLS

private theorem deriv_sub_mul_c2 (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℂ) :
    deriv (fun r => f r - c * g r) = (fun r => deriv f r - c * deriv g r) ∧
    deriv (deriv (fun r => f r - c * g r)) =
      (fun r => deriv (deriv f) r - c * deriv (deriv g) r) := by
  have hd : deriv (fun r => f r - c * g r) =
      (fun r => deriv f r - c * deriv g r) := by
    funext r
    rw [deriv_fun_sub (hf.differentiable (by norm_num) r)
      ((hg.differentiable (by norm_num) r).const_mul c), deriv_const_mul_field]
  refine ⟨hd, ?_⟩
  rw [hd]
  funext r
  rw [deriv_fun_sub (hf.differentiable_deriv_two r)
    ((hg.differentiable_deriv_two r).const_mul c), deriv_const_mul_field]

theorem IsHarmonicRadialEigenpair.sub_mul {a b : ℝ} {m : ℕ} {Q : ℝ → ℂ}
    {η lam : ℂ} {f g u v : ℝ → ℂ}
    (hfg : IsHarmonicRadialEigenpair a b m Q η lam f g)
    (huv : IsHarmonicRadialEigenpair a b m Q η lam u v)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (c : ℂ) :
    IsHarmonicRadialEigenpair a b m Q η lam
      (fun r => f r - c * u r) (fun r => g r - c * v r) := by
  obtain ⟨hfu, hfuu⟩ := deriv_sub_mul_c2 f u hf hu c
  obtain ⟨hgv, hgvv⟩ := deriv_sub_mul_c2 g v hg hv c
  intro r hr
  obtain ⟨hf', hg'⟩ := hfg r hr
  obtain ⟨hu', hv'⟩ := huv r hr
  dsimp only
  rw [hfuu, hgvv, hfu, hgv]
  dsimp only
  constructor
  · linear_combination hf' - c * hu'
  · linear_combination hg' - c * hv'

theorem harmonicRadialEigenpair_eq_of_ball (a b : ℝ) (m : ℕ) (Q f g u v : ℝ → ℂ)
    (η lam : ℂ) (hQ : ContinuousOn Q (Ioi 0))
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hfg : IsHarmonicRadialEigenpair a b m Q η lam f g)
    (huv : IsHarmonicRadialEigenpair a b m Q η lam u v)
    (R : ℝ) (hR : 0 < R) (c : ℂ)
    (he : ∀ r ∈ Ioc 0 R, f r = c * u r ∧ g r = c * v r) :
    ∀ r : ℝ, 0 < r → f r = c * u r ∧ g r = c * v r := by
  have hz := harmonicRadialEigenpair_zero_of_ball a b m Q
    (fun r => f r - c * u r) (fun r => g r - c * v r) η lam hQ
    (hf.sub (contDiff_const.mul hu)) (hg.sub (contDiff_const.mul hv))
    (hfg.sub_mul huv hf hg hu hv c) R hR (fun r hr =>
      ⟨sub_eq_zero.mpr (he r hr).1, sub_eq_zero.mpr (he r hr).2⟩)
  intro r hr
  exact ⟨sub_eq_zero.mp (hz r hr).1, sub_eq_zero.mp (hz r hr).2⟩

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value and radial-derivative traces of the two-component physical jet. -/

open Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalValueMap_pair (νp νm : ℂ) (Y : ℝ → E₄) (r : ℝ) :
    spectralPhysicalValueMap (spectralPhysicalPair νp νm Y r)=
      (Complex.exp (νp*(Real.log r : ℂ))*(Y (Real.log r)).1.1,
       Complex.exp (νm*(Real.log r : ℂ))*(Y (Real.log r)).2.1) := rfl

theorem spectralPhysicalValueDet_factor (νp νm : ℂ) (Yp Ym : ℝ → E₄) (r : ℝ) :
    spectralValueDet (spectralPhysicalValueMap (spectralPhysicalPair νp νm Yp r))
      (spectralPhysicalValueMap (spectralPhysicalPair νp νm Ym r))=
      Complex.exp (νp*(Real.log r : ℂ))*Complex.exp (νm*(Real.log r : ℂ))*
        spectralValueDet ((Yp (Real.log r)).1.1,(Yp (Real.log r)).2.1)
          ((Ym (Real.log r)).1.1,(Ym (Real.log r)).2.1) := by
  rw [spectralPhysicalValueMap_pair,spectralPhysicalValueMap_pair]
  dsimp only [spectralValueDet]
  ring

theorem spectralPhysicalValueDet_eventually_ne_zero (νp νm : ℂ) (Yp Ym : ℝ → E₄)
    (hp : Tendsto Yp atTop (𝓝 ((1,0),(0,0))))
    (hm : Tendsto Ym atTop (𝓝 ((0,0),(1,0)))) :
    ∀ᶠ r in atTop,
      spectralValueDet (spectralPhysicalValueMap (spectralPhysicalPair νp νm Yp r))
        (spectralPhysicalValueMap (spectralPhysicalPair νp νm Ym r)) ≠ 0 := by
  have hd : Tendsto (fun t => spectralValueDet ((Yp t).1.1,(Yp t).2.1)
      ((Ym t).1.1,(Ym t).2.1)) atTop (𝓝 1) := by
    simpa only [spectralValueDet,one_mul,zero_mul,sub_zero] using
      (hp.fst_nhds.fst_nhds.mul hm.snd_nhds.fst_nhds).sub
        (hp.snd_nhds.fst_nhds.mul hm.fst_nhds.fst_nhds)
  have hn := hd.eventually (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0))
  filter_upwards [Real.tendsto_log_atTop.eventually hn] with r hr
  rw [spectralPhysicalValueDet_factor]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hr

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

theorem homogeneous_matched_pair_canonical_robin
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
    (R : ℝ) (hR : innerBoundaryRadius < R)
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralPhysicalPair
        (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) R))
      (spectralPhysicalValueMap (spectralPhysicalPair
        (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) R)) ≠ 0) :
    (deriv f R, deriv g R) = spectralJetRobin
      (spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) R)
      (spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) R)
      (f R, g R) := by
  exact (spectralJetRobin_plane _ _ _ hdet).2
    (homogeneous_matched_pair_canonical_span n z hX hz eta N hN lam hhalf f g hf hg
      he hbounded hL2f hL2g Yp Ym hYp hYm R hR)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeObservationLine
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exterior physical values and regular core continuation determine the
entire compact observation, including its boundary traces. -/

open Set
namespace DefocusingNLS

theorem spectralHarmonicRepresentative_sub_smul (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u v : SpectralHarmonicEnergy ell R) (a : ℂ) (r : ℝ) :
    spectralHarmonicRepresentative ell R hR (u - a • v) r =
      spectralHarmonicRepresentative ell R hR u r -
        a * spectralHarmonicRepresentative ell R hR v r := by
  unfold spectralHarmonicRepresentative spectralRadialRepresentative
  split_ifs <;> simp only [map_sub, map_smul, smul_eq_mul, mul_zero, sub_self]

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

theorem radialMatched_exists_canonical_column (s : ℕ → ℕ) (z : ℕ → ProfileMatchingBall)
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (ell : ℕ) (c : ℂ × ℂ) :
    ∃ Y : ℕ → ℂ → ℝ → E₄, ∀ i,
      IsCanonicalHolomorphicColumn (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
        ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i)) (s i+radialInnerShootingThreshold)
        (Real.log innerBoundaryRadius) c (Y i) := by
  have hex (i : ℕ) : ∃ Y : ℂ → ℝ → E₄,
      IsCanonicalHolomorphicColumn (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
        ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i)) (s i+radialInnerShootingThreshold)
        (Real.log innerBoundaryRadius) c Y :=
    canonical_holomorphic_circular_allOrders _ _ _ _ _ _
      (radialShootingInner_power_pos (s i) (profileMatchingParameter (z i)))
      _ (hX i) (radialShootingM_ne_zero (z i)) c
  exact Classical.axiomOfChoice hex

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeColumnNormalization
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit free H columns have the prescribed unit limits at infinity. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralFreeSlowJet_tendsto (ell : ℕ) (q : ℂ) (hq : -1 < q.re) :
    Tendsto (spectralFreeSlowJet q (ell+6)) atTop (𝓝 (1,0)) := by
  let P := spectralFreeSlowPolynomial ell q 1 1
  obtain ⟨C,_,hb⟩ := spectralFreeSlowJet_remainder ell q hq 0
  have he : Tendsto (fun t : ℝ => Real.exp (-4*t)) atTop (𝓝 0) := by
    simpa only [neg_mul,Function.comp_def,id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hz : Tendsto (fun t => spectralFreeSlowJet q (ell+6) t-radialPolynomialJet P t)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using he.const_mul C)
    filter_upwards [eventually_ge_atTop (Real.log 4/2)] with t ht
    convert hb t ht using 1
    all_goals try with_reducible_and_instances rfl
    norm_num [P]
  have hc : P.coeff 0=1 := by
    rw [spectralFreeSlowPolynomial_coefficient ell q 1 1 0 (by omega),
      spectralFreeSlowCoefficient_zero]
  have hp : Tendsto (radialPolynomialJet P) atTop (𝓝 (1,0)) := by
    have h := (radialExteriorPolynomialFunction_tendsto P).prodMk_nhds
      (radialExteriorPolynomialFunction_tendsto (radialPolynomialEuler P))
    change Tendsto (fun t => (radialExteriorPolynomialFunction P t,
      radialExteriorPolynomialFunction (radialPolynomialEuler P) t)) atTop (𝓝 (1,0))
    simpa only [hc,radialPolynomialEuler_coeff,Nat.cast_zero,mul_zero,zero_mul] using h
  convert hz.add hp using 1 <;> first | (with_reducible_and_instances rfl) | (simp)

theorem spectralFreeFirstColumn_tendsto (ell : ℕ) (q : ℂ) (hq : -1 < q.re) :
    Tendsto (spectralFreeFirstColumn ell q) atTop (𝓝 ((1,0),(0,0))) :=
  (spectralFreeSlowJet_tendsto ell q hq).prodMk_nhds tendsto_const_nhds

theorem spectralFreeSecondColumn_tendsto (ell : ℕ) (q : ℂ) (hq : -1 < q.re) :
    Tendsto (spectralFreeSecondColumn ell q) atTop (𝓝 ((0,0),(1,0))) := by
  have hq' : -1 < (star q).re := by simpa only [Complex.star_def,Complex.conj_re] using hq
  have hs := (spectralFreeSlowJet_tendsto ell (star q) hq').star
  have h0 : Tendsto (fun _ : ℝ => (0 : ℂ × ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  have hs' : Tendsto (fun t => star (spectralFreeSlowJet (star q) (ell+6) t))
      atTop (𝓝 ((1,0) : ℂ × ℂ)) := by
    simpa only [Prod.star_def,star_one,star_zero] using hs
  change Tendsto (fun t => ((0 : ℂ × ℂ),
    star (spectralFreeSlowJet (star q) (ell+6) t))) atTop (𝓝 ((0,0),(1,0)))
  exact h0.prodMk_nhds hs'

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalObservationLine
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recovering proportional classical functions from compact observations -/

open Set

namespace DefocusingNLS

theorem spectralClassical_pair_eq_of_observation (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u v : SpectralHarmonicPair ell R) (f g F G : ℝ → ℂ)
    (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (hF : ContinuousOn F (Icc 0 R)) (hG : ContinuousOn G (Icc 0 R))
    (huf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r = f r)
    (hug : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r = g r)
    (hvF : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR v.fst r = F r)
    (hvG : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR v.snd r = G r)
    (c : ℂ) (he : spectralHarmonicObservation ell R hR u =
      c • spectralHarmonicObservation ell R hR v) :
    ∀ r ∈ Icc 0 R, f r = c * F r ∧ g r = c * G r := by
  have hz : spectralHarmonicObservation ell R hR (u - c • v) = 0 := by
    rw [map_sub, map_smul, he, sub_self]
  have hzf : spectralHarmonicValue ell R (u.fst - c • v.fst) = 0 := by
    rw [spectralHarmonicObservation_coordinates] at hz
    exact congrArg (fun w => w.1.1) hz
  have hzg : spectralHarmonicValue ell R (u.snd - c • v.snd) = 0 := by
    rw [spectralHarmonicObservation_coordinates] at hz
    exact congrArg (fun w => w.1.2) hz
  have h1 := spectralHarmonicClassical_zero_of_value ell R hR (u.fst - c • v.fst)
    (fun r => f r - c * F r) (hf.sub (continuousOn_const.mul hF))
    (fun r hr => by rw [spectralHarmonicRepresentative_sub_smul, huf r hr, hvF r hr]) hzf
  have h2 := spectralHarmonicClassical_zero_of_value ell R hR (u.snd - c • v.snd)
    (fun r => g r - c * G r) (hg.sub (continuousOn_const.mul hG))
    (fun r hr => by rw [spectralHarmonicRepresentative_sub_smul, hug r hr, hvG r hr]) hzg
  intro r hr
  exact ⟨sub_eq_zero.mp (h1 r hr), sub_eq_zero.mp (h2 r hr)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhysicalPencilLift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact-pencil lifts retaining the actual physical radial functions -/

open Set MeasureTheory
open scoped ContDiff

namespace DefocusingNLS

open ProfileCertificate

namespace SpectralPhysicalGaugeLift

theorem observation_ne_zero {ell : ℕ} {R : ℝ} {hR : 0 < R} {Q F G : ℝ → ℂ}
    (L : SpectralPhysicalGaugeLift ell R hR Q F G)
    (hne : ∃ r ∈ Ioc 0 R, F r ≠ 0 ∨ G r ≠ 0) :
    spectralHarmonicObservation ell R hR L.vector ≠ 0 := by
  apply spectralObservation_ne_zero_of_classical ell R hR L.vector L.first L.second
    L.first_c2.continuous.continuousOn L.second_c2.continuous.continuousOn
    L.first_repr L.second_repr
  obtain ⟨r, hr, hn⟩ := hne
  refine ⟨r, ⟨hr.1.le, hr.2⟩, ?_⟩
  by_contra hz
  push Not at hz
  have hp := L.physical r
  rw [hz.1, hz.2] at hp
  simp only [mul_zero, add_zero, sub_zero] at hp
  rcases hn with hn | hn
  · exact hn (congrArg Prod.fst hp).symm
  · exact hn (congrArg Prod.snd hp).symm

theorem physical_eq_of_observation {ell : ℕ} {R : ℝ} {hR : 0 < R}
    {Q F G U V : ℝ → ℂ}
    (L : SpectralPhysicalGaugeLift ell R hR Q F G)
    (M : SpectralPhysicalGaugeLift ell R hR Q U V) (c : ℂ)
    (he : spectralHarmonicObservation ell R hR L.vector =
      c • spectralHarmonicObservation ell R hR M.vector) :
    ∀ r ∈ Icc 0 R, F r = c * U r ∧ G r = c * V r := by
  have hv := spectralClassical_pair_eq_of_observation ell R hR L.vector M.vector
    L.first L.second M.first M.second
    L.first_c2.continuous.continuousOn L.second_c2.continuous.continuousOn
    M.first_c2.continuous.continuousOn M.second_c2.continuous.continuousOn
    L.first_repr L.second_repr M.first_repr M.second_repr c he
  intro r hr
  obtain ⟨hf, hg⟩ := hv r hr
  have hl := L.physical r
  have hm := M.physical r
  have hl₁ := congrArg Prod.fst hl
  have hl₂ := congrArg Prod.snd hl
  have hm₁ := congrArg Prod.fst hm
  have hm₂ := congrArg Prod.snd hm
  dsimp only at hl₁ hl₂ hm₁ hm₂
  constructor
  · rw [← hl₁, ← hm₁]
    rw [hf, hg]
    ring
  · rw [← hl₂, ← hm₂]
    rw [hf, hg]
    ring

end SpectralPhysicalGaugeLift

attribute [local irreducible] SpectralPenaltyFamily.compactPencil
  radialMatchedWeakOperator spectralHarmonicObservation spectralFluxBoundary spectralGaugeRobin

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhysicalKernelLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A simple compact-pencil kernel gives proportional actual radial modes -/

open Set

namespace DefocusingNLS

open ProfileCertificate

attribute [local irreducible] SpectralPenaltyFamily.compactPencil
  radialMatchedWeakOperator spectralHarmonicObservation spectralFluxBoundary spectralGaugeRobin

theorem radialSpectralMode_eq_of_kernel_line (n ell i N : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (R l : ℝ) (hR : 0 < R)
    (s : SpectralPenaltyFamily R l)
    (hw : (s.weight i).density = radialMatchedMassFunction n z)
    (hp : s.pressure i = fun r => ‖radialMatchedProfile n z r‖ ^ (2 * (n + radialInnerShootingThreshold)))
    (ha : s.scale i = radialShootingA n) (lam : ℂ)
    (u v : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n + radialInnerShootingThreshold) N (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) lam)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hu : (deriv u.first R, deriv u.second R) = M (u.first R, u.second R))
    (hv : (deriv v.first R, deriv v.second R) = M (v.first R, v.second R))
    (hline :
      let P := s.compactPencil ell hR i
        (radialMatchedWeakOperator n ell z hX hz R hR lam
          (spectralFluxBoundary R (radialMatchedMassFunction n z R)
            (radialMatchedTransportFunction n z R)
            (spectralGaugeRobin (radialMatchedProfile n z R)
              (deriv (radialMatchedProfile n z) R) M)))
      ∀ x y : SpectralRadialObservationSpace R, P x = x → x ≠ 0 → P y = y →
        ∃ c : ℂ, y = c • x) :
    ∃ c : ℂ, ∀ r : ℝ, 0 < r → v.first r = c * u.first r ∧ v.second r = c * u.second r := by
  have hη : (((ell : ℝ) * (ell + 10) : ℝ) : ℂ) = (ell : ℂ) * (ell + 10) := by
    push_cast
    rfl
  have hEu : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) (((ell : ℝ) * (ell + 10) : ℝ) : ℂ) lam u.first u.second := by
    rw [hη]
    exact u.equation
  have hEv : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) (((ell : ℝ) * (ell + 10) : ℝ) : ℂ) lam v.first v.second := by
    rw [hη]
    exact v.equation
  obtain ⟨U, hU⟩ := radialMatchedPhysical_pencil_lift n ell i z hX hz R l hR s hw hp ha lam
    u.first u.second u.first_c2 u.second_c2 hEu M hu
  obtain ⟨V, hV⟩ := radialMatchedPhysical_pencil_lift n ell i z hX hz R l hR s hw hp ha lam
    v.first v.second v.first_c2 v.second_c2 hEv M hv
  have hne := harmonicRadialEigenpair_nonzero_on_ball _ _ _ _ u.first u.second _ _
    (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
    u.first_c2 u.second_c2 u.equation u.nonzero R hR
  obtain ⟨c, hc⟩ := hline _ _ hU (U.observation_ne_zero hne) hV
  refine ⟨c, harmonicRadialEigenpair_eq_of_ball (radialShootingA n)
    (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
    (radialMatchedProfile n z) v.first v.second u.first u.second ((ell : ℂ) * (ell + 10)) lam
    (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
    v.first_c2 v.second_c2 u.first_c2 u.second_c2 v.equation u.equation R hR c ?_⟩
  intro r hr
  exact V.physical_eq_of_observation U c hc r ⟨hr.1.le, hr.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCanonicalRobinAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphy of the physical outgoing Robin matrix used for first chains. -/

namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatchedCanonicalRobin_analyticAt (n ell : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (hR : 1 ≤ R) (Y Z : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1,0) Y)
    (hZ : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0,1) Z)
    (lam : ℂ)
    (hd : spectralValueDet
      (spectralPhysicalValueMap (spectralPhysicalPair
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Y lam) R))
      (spectralPhysicalValueMap (spectralPhysicalPair
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Z lam) R)) ≠ 0) :
    AnalyticAt ℂ (radialMatchedCanonicalRobin n z R Y Z) lam := by
  have ha (W : ℂ → ℝ → E₄)
      (hW : ∀ v t, 0 ≤ t → AnalyticAt ℂ (fun w => W w t) v) :
      AnalyticAt ℂ (fun w => spectralPhysicalPair
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*w)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*w) (W w) R) lam := by
    apply spectralPhysicalPair_analyticAt
    · fun_prop
    · fun_prop
    · exact hW lam (Real.log R) (Real.log_nonneg hR)
  have hM := spectralJetRobin_analyticAt _ _ lam
    (ha Y hY.2.2.1) (ha Z hZ.2.2.1) hd
  exact hM

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralCanonicalBoundaryData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Canonical boundary data for a regular radial mode, including its parameter derivative. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialSpectralMode_canonical_boundary_data (n ell N : ℕ) (hN : 7 ≤ N)
    (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : innerBoundaryRadius < R)
    (lam : ℂ) (hhalf : -(1/32 : ℝ) ≤ lam.re)
    (u : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam)
    (Y Z : ℂ → ℝ → E₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1,0) Y)
    (hZ : IsCanonicalHolomorphicColumn (radialShootingNu (n+radialInnerShootingThreshold) z)
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM z) (n+radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0,1) Z)
    (hd : spectralValueDet
      (spectralPhysicalValueMap (spectralPhysicalPair
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Y lam) R))
      (spectralPhysicalValueMap (spectralPhysicalPair
        (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
        (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Z lam) R)) ≠ 0) :
    HasDerivAt (radialMatchedCanonicalRobin n z R Y Z)
      (deriv (radialMatchedCanonicalRobin n z R Y Z) lam) lam ∧
    (deriv u.first R,deriv u.second R)=radialMatchedCanonicalRobin n z R Y Z lam
      (u.first R,u.second R) := by
  have hR₁ : 1 ≤ R := by linarith [innerBoundaryRadius_bounds.1]
  have hM := (radialMatchedCanonicalRobin_analyticAt n ell z R hR₁ Y Z hY hZ lam hd).differentiableAt.hasDerivAt
  have hb₀ := homogeneous_matched_pair_canonical_robin n z hX hz ((ell : ℂ)*(ell+10)) N hN lam hhalf
    u.first u.second u.first_c2 u.second_c2 u.equation u.bounded u.first_top u.second_top Y Z
    (by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hY)
    (by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hZ) R hR hd
  exact ⟨hM,hb₀⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCanonicalModeLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Eventual proportionality of actual radial modes near a symmetry value -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

attribute [local irreducible] SpectralPenaltyFamily.compactPencil
  radialMatchedWeakOperator spectralHarmonicObservation

theorem radialMatchedCanonical_modes_proportional (hRou : RectangleRouche)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hz₁ : z₀.val.1=0) (hz₀ : diskProfile (profileMatchingParameter z₀)=0)
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (ell N : ℕ) (hN : 7 ≤ N)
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
    (hLR : radialShootingR (profileMatchingParameter z₀) < R)
    (F : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z₀)))
    (hmass : F.limitWeight.density=radialMatchedFreeMassFunction z₀)
    (hw : ∀ i, (F.weight i).density = radialMatchedMassFunction (s i) (z i))
    (hp : ∀ i, F.pressure i = fun r =>
      ‖radialMatchedProfile (s i) (z i) r‖ ^ (2 * (s i + radialInnerShootingThreshold)))
    (ha : ∀ i, F.scale i = radialShootingA (s i))
    (lam₀ : ℂ) (hsym : (ell=0 ∧ (lam₀=0 ∨ lam₀=1)) ∨ (ell=1 ∧ lam₀=1/2))
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell
        (radialShootingB (profileMatchingParameter z₀)) lam₀ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell
        (radialShootingB (profileMatchingParameter z₀)) lam₀ R)) ≠ 0)
    (x : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 lam₀)) :
    ∀ᶠ i in atTop, ∀ u v : RadialSpectralMode (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold) N
      (radialMatchedProfile (s i) (z i)) ((ell : ℂ)*(ell+10)) (x i),
      ∃ c : ℂ, ∀ r : ℝ, 0 < r →
        v.first r = c * u.first r ∧ v.second r = c * u.second r := by
  have hsimple := radialMatchedCanonicalPencil_eventually_simple hRou s hs z z₀ hz hz₁ hz₀
    hX hm ell Y Z hY hZ R hR hLR F hmass lam₀ hsym hdet x hx
  have hhalf : -(1/32 : ℝ) < lam₀.re := by
    rcases hsym with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hval := (radialMatchedCanonicalValueDet_joint_tendsto s hs z z₀ hz ell Y Z hY hZ
    R hR lam₀ hhalf.le).comp (tendsto_id.prodMk hx)
  have hd := hval.eventually (eventually_ne_nhds hdet)
  have hh := (Complex.continuous_re.continuousAt.tendsto.comp hx).eventually
    (lt_mem_nhds hhalf)
  filter_upwards [hsimple, hd, hh] with i hi hdi hhi
  intro u v
  have hbu := (radialSpectralMode_canonical_boundary_data (s i) ell N hN (z i) (hX i) (hm i)
    R hR (x i) hhi.le u (Y i) (Z i) (hY i) (hZ i) hdi).2
  have hbv := (radialSpectralMode_canonical_boundary_data (s i) ell N hN (z i) (hX i) (hm i)
    R hR (x i) hhi.le v (Y i) (Z i) (hY i) (hZ i) hdi).2
  apply radialSpectralMode_eq_of_kernel_line (s i) ell i N (z i) (hX i) (hm i) R _
    ((radialMatchedCore_radius_pos z₀).trans hLR) F (hw i) (hp i) (ha i) (x i) u v
    (radialMatchedCanonicalRobin (s i) (z i) R (Y i) (Z i) (x i)) hbu hbv
  simpa only [radialMatchedCanonicalFlux, radialMatchedFluxBoundary,
    radialMatchedCanonicalRobin] using hi.1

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeValueRadius
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Choose a matching radius where the actual free H value matrix is invertible. -/

open Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialFreeValueDet_large_radius (ell : ℕ) (z : ProfileMatchingBall)
    (lam : ℂ) (hhalf : -(1/32 : ℝ) ≤ lam.re) :
    ∃ R : ℝ, innerBoundaryRadius < R ∧ radialShootingR (profileMatchingParameter z) < R ∧
      spectralValueDet
        (spectralPhysicalValueMap (spectralFreePositivePhysical ell
          (radialShootingB (profileMatchingParameter z)) lam R))
        (spectralPhysicalValueMap (spectralFreeNegativePhysical ell
          (radialShootingB (profileMatchingParameter z)) lam R)) ≠ 0 := by
  let β := radialShootingB (profileMatchingParameter z)
  have hq (h : ℝ) : -1 < (spectralQ ell h β lam).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hd := spectralPhysicalValueDet_eventually_ne_zero
    (2*Complex.I*(β : ℂ)-2*lam) (star (2*Complex.I*(β : ℂ))-2*lam)
    (spectralFreeFirstColumn ell (spectralQ ell 1 β lam))
    (spectralFreeSecondColumn ell (spectralQ ell (-1) β lam))
    (spectralFreeFirstColumn_tendsto ell _ (hq 1))
    (spectralFreeSecondColumn_tendsto ell _ (hq (-1)))
  obtain ⟨R,hR,hdR⟩ := ((eventually_gt_atTop
    (max innerBoundaryRadius (radialShootingR (profileMatchingParameter z)))).and hd).exists
  exact ⟨R,(le_max_left _ _).trans_lt hR,(le_max_right _ _).trans_lt hR,
    by simpa only [spectralFreePhysicalPair_first,spectralFreePhysicalPair_second] using hdR⟩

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchingParameterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every accumulation point of the nonlinear matching parameters is a certified free root. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchingMap_zero_limit (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (nhds z₀)) (hzero : ∀ i, radialMatchingMap (s i) (z i)=0) :
    z₀.val.1=0 ∧ diskProfile (profileMatchingParameter z₀)=0 := by
  have hsub : TendstoUniformly (fun i => radialMatchingMap (s i))
      (fun z => (z.val.1,diskProfile (profileMatchingParameter z))) atTop :=
    fun u hu => hs.eventually (radialMatchingMap_limit u hu)
  have hc : Continuous (fun z : ProfileMatchingBall =>
      (z.val.1,diskProfile (profileMatchingParameter z))) :=
    continuous_subtype_val.fst.prodMk (continuous_diskProfile.comp continuous_profileMatchingParameter)
  have ht := hsub.tendsto_comp hc.continuousAt hz
  have h0 : Tendsto (fun i => radialMatchingMap (s i) (z i)) atTop (nhds 0) := by
    simp only [hzero]
    exact tendsto_const_nhds
  have he := tendsto_nhds_unique ht h0
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialModeLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual radial mode lines along converging matched profiles -/

open Filter Topology Set

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_mode_line_along (hRou : RectangleRouche) (ell N : ℕ) (hN : 7 ≤ N)
    (lam : ℂ) (hsym : (ell = 0 ∧ (lam = 0 ∨ lam = 1)) ∨ (ell = 1 ∧ lam = 1 / 2))
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i + radialInnerShootingThreshold) (z i))
      (s i + radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i) = 0) :
    ∃ i, RadialModeLine (s i) (z i) ell N lam := by
  obtain ⟨hz₁, hz₀⟩ := radialMatchingMap_zero_limit s hs.tendsto_atTop z z₀ hz hm
  have hhalf : -(1 / 32 : ℝ) ≤ lam.re := by
    rcases hsym with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  obtain ⟨R, hR, hLR, hdet⟩ := radialFreeValueDet_large_radius ell z₀ lam hhalf
  obtain ⟨K, F, hw, hmass, hp, ha, _⟩ := radialMatched_penaltyFamily s hs z z₀ hz hX hm R hR.le
  let t := fun i => s (i + K)
  let y := fun i => z (i + K)
  have ht : StrictMono t := fun i j hij => hs (Nat.add_lt_add_right hij K)
  have hshift : Tendsto (fun i : ℕ => i + K) atTop atTop := tendsto_add_atTop_nat K
  have hy : Tendsto y atTop (𝓝 z₀) := hz.comp hshift
  have hXt (i : ℕ) : HasRadialExterior (radialShootingNu (t i + radialInnerShootingThreshold) (y i))
      (t i + radialInnerShootingThreshold) (radialShootingM (y i)) (Real.log innerBoundaryRadius) :=
    hX (i + K)
  have hmt (i : ℕ) : radialMatchingMap (t i) (y i) = 0 := hm (i + K)
  obtain ⟨Y, hY⟩ := radialMatched_exists_canonical_column t y hXt ell (1, 0)
  obtain ⟨Z, hZ⟩ := radialMatched_exists_canonical_column t y hXt ell (0, 1)
  have hline := radialMatchedCanonical_modes_proportional hRou t ht y z₀ hy hz₁ hz₀ hXt hmt
    ell N hN Y Z hY hZ R hR hLR F hmass hw hp ha lam hsym hdet (fun _ => lam) tendsto_const_nhds
  obtain ⟨i, hi⟩ := hline.exists
  exact ⟨i + K, hi⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformModeLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform one-dimensionality of the actual symmetry radial modes -/

open Filter Topology Set

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_eventually_mode_line_oai (hRou : RectangleRouche)
    (ell N : ℕ) (hN : 7 ≤ N) (lam : ℂ)
    (hsym : (ell = 0 ∧ (lam = 0 ∨ lam = 1)) ∨ (ell = 1 ∧ lam = 1 / 2)) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z = 0 → RadialModeLine n z ell N lam := by
  classical
  by_contra h
  have hbad : ∃ᶠ n in atTop, ∃ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) ∧
      radialMatchingMap n z = 0 ∧ ¬ RadialModeLine n z ell N lam := by
    apply (not_eventually.mp h).mono
    intro n hn
    simpa only [not_forall, _root_.not_imp, exists_prop] using hn
  obtain ⟨φ, hφ, hbadφ⟩ := exists_seq_forall_of_frequently hbad
  choose z hX hm hn using hbadφ
  obtain ⟨σ, _, hσ⟩ := strictMono_subseq_of_tendsto_atTop hφ
  obtain ⟨z₀, τ, hτ, hz⟩ := CompactSpace.tendsto_subseq (fun i => z (σ i))
  obtain ⟨i, hi⟩ := radialMatched_mode_line_along hRou ell N hN lam hsym
    (φ ∘ σ ∘ τ) (hσ.comp hτ) (fun i => z (σ (τ i))) z₀ hz
    (fun i => hX (σ (τ i))) (fun i => hm (σ (τ i)))
  exact hn (σ (τ i)) hi

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatched_eventually_mode_line_oai := @OAI.DefocusingNLS.radialMatched_eventually_mode_line_oai
