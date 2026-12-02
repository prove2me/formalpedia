-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralMatched_caseII_oscillatory_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:53.263527+00:00
-- url     : https://prove2.me/submissions/51f629a2-fc69-43e1-ba29-2382d9067233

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
import Mathlib.Analysis.Complex.Norm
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
import Mathlib.Topology.Algebra.Order.Field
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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_cd.hex_41.Thm_OAI_DefocusingNLS_spectralMatched_caseII_good_point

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

theorem spectralCoefficient_norm_sum (m : ℕ) (hm : 1 ≤ m) (q : ℂ) :
    ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖=
      (2*(m : ℝ)+1)*‖q‖^(2*m) := by
  rw [spectralDiagonalCoefficient_norm,spectralCrossCoefficient_norm m hm]
  ring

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Liouville transform used at unbounded spectral parameters. -/

open Set Filter Topology
namespace DefocusingNLS

theorem homogeneousSpectralLocalizationFactor_norm (h r : ℝ) (hr : 0 < r) :
    ‖homogeneousSpectralLocalizationFactor h r‖ = r ^ (11 / 2 : ℝ) := by
  rw [homogeneousSpectralLocalizationFactor, Complex.norm_exp, Real.rpow_def_of_pos hr]
  congr 1
  norm_num [Complex.add_re, Complex.mul_re, Complex.div_re, pow_two]
  ring

theorem homogeneousSpectralLocalizationFactor_hasDerivAt (h r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousSpectralLocalizationFactor h)
      (homogeneousSpectralLocalizationFactor h r * homogeneousSpectralLocalizationSlope h r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').ofReal_comp.const_mul (11 / 2 : ℂ)
  have hpoly := (((hasDerivAt_id r).ofReal_comp.pow 2).const_mul ((h : ℂ) * Complex.I)).div_const 8
  have hd := (hlog.add hpoly).cexp
  refine hd.congr_deriv (Eq.symm ?_)
  · dsimp only [homogeneousSpectralLocalizationFactor, homogeneousSpectralLocalizationSlope, id_eq,
      Pi.add_apply, Pi.pow_apply]
    push_cast
    field_simp [hr.ne']
    ring

theorem homogeneousSpectralLocalizationSlope_hasDerivAt (h r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousSpectralLocalizationSlope h)
      (homogeneousSpectralLocalizationSlopeDeriv h r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv := ((hasDerivAt_id r).ofReal_comp.inv hrC).const_mul (11 / 2 : ℂ)
  have hlin := ((hasDerivAt_id r).ofReal_comp.const_mul ((h : ℂ) * Complex.I)).div_const 4
  refine ((hinv.add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    dsimp only [homogeneousSpectralLocalizationSlope, id_eq, Pi.add_apply, Pi.inv_apply]
    ring
  · dsimp only [homogeneousSpectralLocalizationSlopeDeriv, id_eq]
    push_cast
    field_simp [hrC]

theorem homogeneousSpectralLocalizationState_hasDerivAt
    (h r : ℝ) (hr : 0 < r) (U : ℝ → ℂ × ℂ) (K S : ℂ)
    (hU : HasDerivAt U ((U r).2,
      -2 * homogeneousSpectralLocalizationSlope h r * (U r).2 + K * (U r).1 + S) r) :
    HasDerivAt (homogeneousSpectralLocalizationState h U)
      ((homogeneousSpectralLocalizationState h U r).2,
        (K + homogeneousSpectralLocalizationSlopeDeriv h r +
          homogeneousSpectralLocalizationSlope h r ^ 2) *
            (homogeneousSpectralLocalizationState h U r).1 +
          homogeneousSpectralLocalizationFactor h r * S) r := by
  have hp := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have hm := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_def] at hp hm
  have hA := homogeneousSpectralLocalizationFactor_hasDerivAt h r hr
  have hB := homogeneousSpectralLocalizationSlope_hasDerivAt h r hr
  refine ((hA.mul hp).prodMk (hA.mul (hm.add (hB.mul hp)))).congr_deriv (Eq.symm ?_)
  · apply Prod.ext <;> dsimp only [homogeneousSpectralLocalizationState,
      Function.comp_def, Pi.add_apply, Pi.mul_apply] <;> ring

theorem homogeneousSpectralLocalization_coefficient
    (h r a b eta : ℝ) (lam : ℂ) (hr : 0 < r) (hh : h^2 = 1) :
    (-(b : ℂ) - (h : ℂ) * Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2) +
        homogeneousSpectralLocalizationSlopeDeriv h r + homogeneousSpectralLocalizationSlope h r ^ 2 =
      -(((r^2 / 16 + b - h * lam.im - (eta + 99 / 4) / r^2 : ℝ) : ℂ) +
        (h : ℂ) * Complex.I * ((a + lam.re - 3 : ℝ) : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hhC : (h : ℂ)^2 = 1 := by exact_mod_cast hh
  have hlam : lam = (lam.re : ℂ) + Complex.I * (lam.im : ℂ) := by
    simpa only [mul_comm] using (Complex.re_add_im lam).symm
  conv_lhs => rw [hlam]
  dsimp only [homogeneousSpectralLocalizationSlope, homogeneousSpectralLocalizationSlopeDeriv]
  push_cast
  field_simp [hrC]
  ring_nf
  simp only [Complex.I_sq, hhC]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationPotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Liouville gauge preserves the uniform inverse-square coupling bound. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem homogeneousSpectralLocalization_phase_norm (h r : ℝ) (hr : 0 < r) :
    ‖homogeneousSpectralLocalizationFactor h r /
      homogeneousSpectralLocalizationFactor (-h) r‖ = 1 := by
  rw [norm_div, homogeneousSpectralLocalizationFactor_norm h r hr,
    homogeneousSpectralLocalizationFactor_norm (-h) r hr,
    div_self (Real.rpow_pos_of_pos hr _).ne']

theorem homogeneousSpectralLocalization_coupling_bound
    (h r : ℝ) (hr : 0 < r) (D C u v : ℂ) :
    ‖D * u + C * (homogeneousSpectralLocalizationFactor h r /
      homogeneousSpectralLocalizationFactor (-h) r) * v‖ ≤
      (‖D‖ + ‖C‖) * max ‖u‖ ‖v‖ := by
  calc
    _ ≤ ‖D * u‖ + ‖C * (homogeneousSpectralLocalizationFactor h r /
        homogeneousSpectralLocalizationFactor (-h) r) * v‖ := norm_add_le _ _
    _ = ‖D‖ * ‖u‖ + ‖C‖ * ‖v‖ := by
      rw [norm_mul, norm_mul, norm_mul, homogeneousSpectralLocalization_phase_norm h r hr,
        mul_one]
    _ ≤ ‖D‖ * max ‖u‖ ‖v‖ + ‖C‖ * max ‖u‖ ‖v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    _ = _ := by ring

theorem homogeneousSpectralLocalization_uniform_potential (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r : ℝ, innerBoundaryRadius < r →
      r^2 * (‖spectralDiagonalCoefficient (n + radialInnerShootingThreshold)
        (radialMatchedProfile n z r)‖ +
        ‖spectralCrossCoefficient (n + radialInnerShootingThreshold)
          (radialMatchedProfile n z r)‖) < ε := by
  filter_upwards [radialMatched_exterior_pressure_small (ε / 2) (by positivity)] with n hn z r hr
  let m := n + radialInnerShootingThreshold
  let a := radialShootingA n
  let P := ‖radialMatchedProfile n z r‖^(2*m)
  have ha : 0 < a := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have ha1 : a < 1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
  have hma : 2 * a * (m : ℝ) = 1 := radialShootingA_power n (profileMatchingParameter z)
  have hm : 1 ≤ m := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hcoef : (2 * (m : ℝ) + 1) * a ≤ 2 := by nlinarith
  have hnonneg : 0 ≤ r^2 * (P / a) := by positivity
  have he : r^2 * ((2 * (m : ℝ) + 1) * P) =
      ((2 * (m : ℝ) + 1) * a) * (r^2 * (P / a)) := by
    field_simp [ha.ne']
  rw [spectralCoefficient_norm_sum _ hm]
  change r^2 * ((2 * (m : ℝ) + 1) * P) < ε
  rw [he]
  have hb : r^2 * (P / a) < ε / 2 := hn z r hr
  exact (mul_le_mul_of_nonneg_right hcoef hnonneg).trans_lt (by linarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact two-channel Schrodinger equations after the radial Liouville transform. -/

namespace DefocusingNLS

private theorem localization_source (A B D C f g : ℂ) (hB : B ≠ 0) :
    A * (D * f + C * g) = D * (A * f) + C * (A / B) * (B * g) := by
  field_simp [hB]

theorem homogeneousSpectralLocalization_eigenpair
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (r : ℝ) (hr : 0 < r) :
    let P := homogeneousSpectralLocalizationState 1 (fun t => (f t, deriv f t))
    let M := homogeneousSpectralLocalizationState (-1) (fun t => (g t, deriv g t))
    let D := spectralDiagonalCoefficient m (Q r)
    let C := spectralCrossCoefficient m (Q r)
    HasDerivAt P ((P r).2,
      -((homogeneousSpectralLocalizationFrequency 1 b eta lam.im r : ℂ) +
        Complex.I * ((a + lam.re - 3 : ℝ) : ℂ)) * (P r).1 +
      D * (P r).1 + C * (homogeneousSpectralLocalizationFactor 1 r /
        homogeneousSpectralLocalizationFactor (-1) r) * (M r).1) r ∧
    HasDerivAt M ((M r).2,
      -((homogeneousSpectralLocalizationFrequency (-1) b eta lam.im r : ℂ) -
        Complex.I * ((a + lam.re - 3 : ℝ) : ℂ)) * (M r).1 +
      star D * (M r).1 + star C * (homogeneousSpectralLocalizationFactor (-1) r /
        homogeneousSpectralLocalizationFactor 1 r) * (P r).1) r := by
  intro P M D C
  have hd := harmonicRadialState_hasDerivAt a b m Q f g (eta : ℂ) lam hf hg he r hr
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt r hd
  have hm := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt r hd
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hp hm
  have hplus : HasDerivAt (fun t => (f t, deriv f t))
      (deriv f r, -2 * homogeneousSpectralLocalizationSlope 1 r * deriv f r +
        (-(b : ℂ) - Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2) * f r +
        (D * f r + C * g r)) r := by
    change HasDerivAt (fun t => (f t, deriv f t)) _ r at hp
    apply hp.congr_deriv
    apply Prod.ext
    · rfl
    · dsimp only [spectralPhysicalCircularField, harmonicRadialState,
        homogeneousSpectralLocalizationSlope, D, C]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
  have hminus : HasDerivAt (fun t => (g t, deriv g t))
      (deriv g r, -2 * homogeneousSpectralLocalizationSlope (-1) r * deriv g r +
        (-(b : ℂ) + Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2) * g r +
        (star D * g r + star C * f r)) r := by
    change HasDerivAt (fun t => (g t, deriv g t)) _ r at hm
    apply hm.congr_deriv
    apply Prod.ext
    · rfl
    · dsimp only [spectralPhysicalCircularField, harmonicRadialState,
        homogeneousSpectralLocalizationSlope, D, C]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
  have hP := homogeneousSpectralLocalizationState_hasDerivAt 1 r hr _
    (-(b : ℂ) - Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2)
    (D * f r + C * g r) hplus
  have hM := homogeneousSpectralLocalizationState_hasDerivAt (-1) r hr _
    (-(b : ℂ) + Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2)
    (star D * g r + star C * f r) hminus
  have hAp : homogeneousSpectralLocalizationFactor 1 r ≠ 0 := Complex.exp_ne_zero _
  have hAm : homogeneousSpectralLocalizationFactor (-1) r ≠ 0 := Complex.exp_ne_zero _
  constructor
  · apply hP.congr_deriv
    apply Prod.ext
    · rfl
    · have hc := homogeneousSpectralLocalization_coefficient 1 r a b eta lam hr (by norm_num)
      norm_num at hc
      rw [hc]
      dsimp only [P, M, homogeneousSpectralLocalizationState, homogeneousSpectralLocalizationFrequency]
      rw [localization_source _ _ D C (f r) (g r) hAm]
      push_cast
      ring
  · apply hM.congr_deriv
    apply Prod.ext
    · rfl
    · have hc := homogeneousSpectralLocalization_coefficient (-1) r a b eta lam hr (by norm_num)
      norm_num at hc
      rw [hc]
      dsimp only [P, M, homogeneousSpectralLocalizationState, homogeneousSpectralLocalizationFrequency]
      rw [localization_source _ _ (star D) (star C) (g r) (f r) hAp]
      push_cast
      ring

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! In the frequency-dominated negative channel the potential stays positive
on the entire exterior interval, with a fixed relative slope bound. -/

namespace DefocusingNLS

theorem spectralNoTurn_frequency_lower (b eta omega C R r : ℝ)
    (hb : 0 ≤ b) (hw : 0 < omega) (hR : 0 < R) (hr : R ≤ r)
    (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2) :
    r^2/16+omega/2 ≤ homogeneousSpectralLocalizationFrequency (-1) b eta omega r := by
  have hrp : 0 < r := hR.trans_le hr
  have hRr : R^2 ≤ r^2 := pow_le_pow_left₀ hR.le hr 2
  have hquot : (eta+99/4)/r^2 ≤ omega/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hrp)).mpr
    have hh := mul_le_mul_of_nonneg_right (hCR.trans hRr) hw.le
    nlinarith
  dsimp only [homogeneousSpectralLocalizationFrequency]
  linarith

theorem spectralNoTurn_slope_bound (b eta omega C R r : ℝ)
    (hb : 0 ≤ b) (heta : 0 ≤ eta) (hw : 0 < omega) (hC : 0 ≤ C)
    (hR : 0 < R) (hr : R ≤ r) (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2) :
    spectralLiouvilleSlope eta r ≤ (2/R+4*C/R^3)*
      homogeneousSpectralLocalizationFrequency (-1) b eta omega r := by
  let F := homogeneousSpectralLocalizationFrequency (-1) b eta omega r
  have hrp : 0 < r := hR.trans_le hr
  have hFlo : r^2/16+omega/2 ≤ F := spectralNoTurn_frequency_lower b eta omega C R r hb hw hR hr hL hCR
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hFlo
  have hfirst : r/8 ≤ 2/R*F := by
    have hprod := mul_le_mul_of_nonneg_left hr hrp.le
    calc
      r/8 ≤ 2*F/R := (le_div_iff₀ hR).mpr (by nlinarith)
      _ = _ := by ring
  have hsecond : 2*(eta+99/4)/r^3 ≤ 4*C/R^3*F := by
    calc
      _ ≤ 2*(eta+99/4)/R^3 := div_le_div_of_nonneg_left (by positivity)
        (pow_pos hR 3) (pow_le_pow_left₀ hR.le hr 3)
      _ ≤ 4*C*F/R^3 := div_le_div_of_nonneg_right (by nlinarith) (pow_nonneg hR.le 3)
      _ = _ := by ring
  dsimp only [spectralLiouvilleSlope]
  calc
    _ ≤ 2/R*F+4*C/R^3*F := add_le_add hfirst hsecond
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCaseIIShellFrequency
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform signs and sizes of both frequencies on the fixed Case II shell. -/

namespace DefocusingNLS

theorem spectralCaseII_shell_frequency (b eta omega C R B r : ℝ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (heta : 0 ≤ eta) (_hC : 0 ≤ C)
    (hR : 0 < R) (hRr : R ≤ r) (hrB : r ≤ B)
    (hlarge : 2*(B^2/16+1) ≤ omega) (hL : eta+99/4 ≤ C*omega)
    (hCR : 2*C ≤ R^2) :
    homogeneousSpectralLocalizationFrequency 1 b eta omega r ≤ -omega/2 ∧
    omega/2 ≤ homogeneousSpectralLocalizationFrequency (-1) b eta omega r ∧
    |homogeneousSpectralLocalizationFrequency 1 b eta omega r| ≤ (C/R^2+2)*omega ∧
    |homogeneousSpectralLocalizationFrequency (-1) b eta omega r| ≤ (C/R^2+2)*omega := by
  have hr : 0 < r := hR.trans_le hRr
  have hB : 0 < B := hr.trans_le hrB
  have hw : 0 < omega := by nlinarith [sq_nonneg B]
  let A := r^2/16+b
  let D := (eta+99/4)/r^2
  have hA0 : 0 ≤ A := by dsimp only [A] <;> positivity
  have hA : A ≤ omega/2 := by
    have hs := pow_le_pow_left₀ hr.le hrB 2
    dsimp only [A]
    nlinarith
  have hD0 : 0 ≤ D := by dsimp only [D] <;> positivity
  have hD : D ≤ C/R^2*omega := by
    calc
      D ≤ (eta+99/4)/R^2 := div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hR) (pow_le_pow_left₀ hR.le hRr 2)
      _ ≤ (C*omega)/R^2 := div_le_div_of_nonneg_right hL (sq_nonneg R)
      _ = _ := by ring
  have hp : homogeneousSpectralLocalizationFrequency 1 b eta omega r = A-omega-D := by
    dsimp only [homogeneousSpectralLocalizationFrequency,A,D]
    ring
  have hm : homogeneousSpectralLocalizationFrequency (-1) b eta omega r = A+omega-D := by
    dsimp only [homogeneousSpectralLocalizationFrequency,A,D]
    ring
  have hminus := spectralNoTurn_frequency_lower b eta omega C R r hb hw hR hRr hL hCR
  refine ⟨by rw [hp]; linarith,by nlinarith [sq_nonneg r],?_,?_⟩
  · rw [hp]
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  · rw [hm]
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralIntegralGronwall
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForcedGronwall
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An integral forcing bound for propagation across a fixed shell. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_forced_gronwall (a b K : ℝ) (hab : a ≤ b) (hK : 0 ≤ K)
    (y dy e : ℝ → ℝ) (hy : ContinuousOn y (Icc a b))
    (hdy : ContinuousOn dy (Icc a b)) (he : ContinuousOn e (Icc a b))
    (he0 : ∀ r ∈ Icc a b, 0 ≤ e r)
    (hD : ∀ r ∈ Ioo a b, HasDerivAt y (dy r) r)
    (hbound : ∀ r ∈ Icc a b, dy r ≤ K*y r+e r) :
    ∀ r ∈ Icc a b, y r ≤ (y a+∫ t in a..b, e t)*Real.exp (K*(r-a)) := by
  have hiY := hy.intervalIntegrable_of_Icc (μ := volume) hab
  have hiD := hdy.intervalIntegrable_of_Icc (μ := volume) hab
  have hiE := he.intervalIntegrable_of_Icc (μ := volume) hab
  have hb : ∀ r ∈ Icc a b, y r ≤ (y a+∫ t in a..b, e t)+∫ t in a..r, K*y t := by
    intro r hr
    have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.2
    have hiYr := (hy.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hiEr := (he.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hy.mono hsub)
      (fun t ht => hD t ⟨ht.1,ht.2.trans_le hr.2⟩)
      ((hdy.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1)
    have hcomp := intervalIntegral.integral_mono_on hr.1
      ((hdy.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1)
      ((hiYr.const_mul K).add hiEr) (fun t ht => hbound t (hsub ht))
    have hebr : (∫ t in a..r, e t) ≤ ∫ t in a..b, e t := by
      have hepos : 0 ≤ ∫ t in r..b, e t := intervalIntegral.integral_nonneg
        hr.2 (fun t ht => he0 t ⟨hr.1.trans ht.1,ht.2⟩)
      have hesplit := intervalIntegral.integral_add_adjacent_intervals hiEr
        ((he.mono (Icc_subset_Icc hr.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hr.2)
      linarith
    rw [hftc,intervalIntegral.integral_add (hiYr.const_mul K) hiEr] at hcomp
    linarith
  have hh := spectral_integral_gronwall a b (y a+∫ t in a..b, e t) hab y (fun _ => K)
    hy continuousOn_const (fun _ _ => hK) hb
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) K,
    mul_comm _ K] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalLiouvillePair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual radial eigenpair in the physical coordinates used by the
two scalar Green operators. -/

open Set
namespace DefocusingNLS

theorem spectralPhysicalLiouvillePair_equation
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (r : ℝ) (hr : 0 < r) :
    let q := spectralPhysicalLiouvillePair f g
    HasDerivAt (fun t => (q t).1)
      (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency 1 b eta lam.im r : ℂ)+
          Complex.I*((a+lam.re-3 : ℝ) : ℂ)) (q r).1+
        (0,spectralShellPlusForcing m (Q r) r (q r))) r ∧
    HasDerivAt (fun t => (q t).2)
      (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency (-1) b eta lam.im r : ℂ)+
          Complex.I*((-(a+lam.re-3) : ℝ) : ℂ)) (q r).2+
        (0,spectralShellMinusForcing m (Q r) r (q r))) r := by
  obtain ⟨hp,hm⟩ := homogeneousSpectralLocalization_eigenpair a b eta m Q lam f g hf hg he r hr
  constructor
  · exact hp.congr_deriv (by
      apply Prod.ext <;>
        simp [spectralPhysicalLiouvillePair, spectralScalarField, spectralShellPlusForcing]
      ring)
  · exact hm.congr_deriv (by
      apply Prod.ext <;>
        simp [spectralPhysicalLiouvillePair, spectralScalarField, spectralShellMinusForcing]
      ring)

theorem spectralPhysicalLiouvillePair_continuousOn
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g) :
    ContinuousOn (spectralPhysicalLiouvillePair f g) (Ioi 0) := by
  intro r hr
  obtain ⟨hp,hm⟩ := spectralPhysicalLiouvillePair_equation a b eta m Q lam f g hf hg he r hr
  exact (hp.prodMk hm).continuousAt.continuousWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleShellEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Liouville Cauchy data on a fixed shell are bounded by the physical
radial H¹ density, with a constant independent of the spectral parameters. -/

namespace DefocusingNLS

theorem spectralLiouvilleFactor_norm_sq (h r : ℝ) (hr : 0 < r) :
    ‖homogeneousSpectralLocalizationFactor h r‖^2 = r^11 := by
  rw [homogeneousSpectralLocalizationFactor_norm h r hr,← Real.rpow_mul_natCast hr.le]
  norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellForcingContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual two channel forcings on a positive shell. -/

open Set
namespace DefocusingNLS

theorem spectralShellForcing_continuousOn (m : ℕ) (R E : ℝ) (hR : 0<R)
    (Q : ℝ → ℂ) (u : ℝ → (ℂ × ℂ) × (ℂ × ℂ))
    (hQ : ContinuousOn Q (Icc R E)) (hu : ContinuousOn u (Icc R E)) :
    ContinuousOn (fun r => spectralShellPlusForcing m (Q r) r (u r)) (Icc R E) ∧
      ContinuousOn (fun r => spectralShellMinusForcing m (Q r) r (u r)) (Icc R E) := by
  have hfac (h : ℝ) : ContinuousOn (homogeneousSpectralLocalizationFactor h) (Icc R E) := by
    intro r hr
    exact (homogeneousSpectralLocalizationFactor_hasDerivAt h r
      (hR.trans_le hr.1)).continuousAt.continuousWithinAt
  have hne (h r : ℝ) : homogeneousSpectralLocalizationFactor h r≠0 := Complex.exp_ne_zero _
  have hp := (hfac 1).div (hfac (-1)) (fun r _ => hne (-1) r)
  have hm := (hfac (-1)).div (hfac 1) (fun r _ => hne 1 r)
  have hD : ContinuousOn (fun r => spectralDiagonalCoefficient m (Q r)) (Icc R E) := by
    dsimp only [spectralDiagonalCoefficient]
    fun_prop
  have hC : ContinuousOn (fun r => spectralCrossCoefficient m (Q r)) (Icc R E) := by
    dsimp only [spectralCrossCoefficient]
    fun_prop
  constructor
  · exact (hD.mul hu.fst.fst).add ((hC.mul hp).mul hu.snd.fst)
  · exact (hD.star.mul hu.snd.fst).add ((hC.star.mul hm).mul hu.fst.fst)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalShellEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Transfer the normalized physical H¹ shell bound to the Liouville
Cauchy energy used for selecting a good point. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralPhysicalShellDensity_continuous (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Continuous (spectralPhysicalShellDensity f g) := by
  have hdf := hf.continuous_deriv (by norm_num)
  have hdg := hg.continuous_deriv (by norm_num)
  exact (continuous_id.pow 11).mul
    ((((hf.continuous.norm.pow 2).add (hdf.norm.pow 2)).add (hg.continuous.norm.pow 2)).add (hdg.norm.pow 2))

theorem spectralPhysicalLiouvillePair_continuous_shell (R B : ℝ) (hR : 0 < R)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContinuousOn (spectralPhysicalLiouvillePair f g) (Icc R B) := by
  have hf' := (hf.continuous_deriv (by norm_num)).continuousOn (s := Icc R B)
  have hg' := (hg.continuous_deriv (by norm_num)).continuousOn (s := Icc R B)
  have hA (h : ℝ) : ContinuousOn (homogeneousSpectralLocalizationFactor h) (Icc R B) :=
    fun r hr => (homogeneousSpectralLocalizationFactor_hasDerivAt h r (hR.trans_le hr.1)).continuousAt.continuousWithinAt
  have hS (h : ℝ) : ContinuousOn (homogeneousSpectralLocalizationSlope h) (Icc R B) :=
    fun r hr => (homogeneousSpectralLocalizationSlope_hasDerivAt h r (hR.trans_le hr.1)).continuousAt.continuousWithinAt
  exact (((hA 1).mul hf.continuous.continuousOn).prodMk
    ((hA 1).mul (hf'.add ((hS 1).mul hf.continuous.continuousOn)))).prodMk
      (((hA (-1)).mul hg.continuous.continuousOn).prodMk
        ((hA (-1)).mul (hg'.add ((hS (-1)).mul hg.continuous.continuousOn))))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalForcingBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bound the actual scalar forcing by the physical shell mass. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralPhysicalLiouvillePair_value_sq (f g : ℝ → ℂ) (r : ℝ) (hr : 0 < r) :
    ‖(spectralPhysicalLiouvillePair f g r).1.1‖^2 = r^11*‖f r‖^2 ∧
    ‖(spectralPhysicalLiouvillePair f g r).2.1‖^2 = r^11*‖g r‖^2 := by
  constructor <;> simp only [spectralPhysicalLiouvillePair,homogeneousSpectralLocalizationState,
    norm_mul,mul_pow,spectralLiouvilleFactor_norm_sq _ r hr]

theorem spectralPhysicalLiouvillePair_minus_forcing_sq
    (R r : ℝ) (hR : 0 < R) (hRr : R ≤ r) (m : ℕ) (Q : ℂ) (f g : ℝ → ℂ)
    (hc : ‖spectralDiagonalCoefficient m Q‖+‖spectralCrossCoefficient m Q‖ ≤ 1/r^2) :
    ‖spectralShellMinusForcing m Q r (spectralPhysicalLiouvillePair f g r)‖^2 ≤
      (1/R^2)^2*spectralPhysicalShellDensity f g r := by
  let q := spectralPhysicalLiouvillePair f g r
  have hr : 0 < r := hR.trans_le hRr
  have hb := homogeneousSpectralLocalization_coupling_bound (-1) r hr
    (star (spectralDiagonalCoefficient m Q)) (star (spectralCrossCoefficient m Q)) q.2.1 q.1.1
  simp only [norm_star,neg_neg] at hb
  change ‖spectralShellMinusForcing m Q r q‖ ≤ _ at hb
  have hd : 1/r^2 ≤ 1/R^2 := div_le_div_of_nonneg_left (by norm_num)
    (sq_pos_of_pos hR) (pow_le_pow_left₀ hR.le hRr 2)
  have hb' : ‖spectralShellMinusForcing m Q r q‖ ≤ (1/R^2)*max ‖q.2.1‖ ‖q.1.1‖ :=
    hb.trans (mul_le_mul_of_nonneg_right (hc.trans hd) (le_max_of_le_left (norm_nonneg _)))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb' 2
  have hm : (max ‖q.2.1‖ ‖q.1.1‖)^2 ≤ ‖q.1.1‖^2+‖q.2.1‖^2 := by
    rcases le_total ‖q.2.1‖ ‖q.1.1‖ with hh | hh
    · rw [max_eq_right hh]
      nlinarith [sq_nonneg ‖q.2.1‖]
    · rw [max_eq_left hh]
      nlinarith [sq_nonneg ‖q.1.1‖]
  have hv := spectralPhysicalLiouvillePair_value_sq f g r hr
  have hbd := mul_le_mul_of_nonneg_left hm (sq_nonneg (1/R^2))
  change ‖q.1.1‖^2 = _ ∧ ‖q.2.1‖^2 = _ at hv
  rw [hv.1,hv.2] at hbd
  have hmass : r^11*‖f r‖^2+r^11*‖g r‖^2 ≤ spectralPhysicalShellDensity f g r := by
    dsimp only [spectralPhysicalShellDensity]
    nlinarith [mul_nonneg (pow_nonneg hr.le 11) (sq_nonneg ‖deriv f r‖),
      mul_nonneg (pow_nonneg hr.le 11) (sq_nonneg ‖deriv g r‖)]
  exact (hs.trans_eq (mul_pow _ _ 2)).trans (hbd.trans (mul_le_mul_of_nonneg_left hmass (sq_nonneg _)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedForcingEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched profile has uniformly bounded forcing energy on
any terminal subinterval of a fixed shell. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_shell_forcing_energy (R B : ℝ) (hR : innerBoundaryRadius < R)
    (hRB : R ≤ B) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
    HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
    radialMatchingMap n z = 0 →
    ∀ (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    ∀ M : ℝ, (∫ r in R..B, spectralPhysicalShellDensity f g r) ≤ M →
    ∀ a ∈ Icc R B,
      (∫ r in a..B, ‖spectralShellMinusForcing (n+radialInnerShootingThreshold)
        (radialMatchedProfile n z r) r (spectralPhysicalLiouvillePair f g r)‖^2) ≤ (1/R^2)^2*M := by
  filter_upwards [homogeneousSpectralLocalization_uniform_potential 1 (by norm_num)] with n hn
  intro z hX hz f g hf hg M hbound a ha
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  have hqc := spectralPhysicalLiouvillePair_continuous_shell R B hR0 f g hf hg
  have hQc : ContinuousOn (radialMatchedProfile n z) (Icc R B) :=
    (radialMatchedProfile_contDiffOn n z hX hz).continuousOn.mono (fun r hr => hR0.trans_le hr.1)
  have hfc := (spectralShellForcing_continuousOn (n+radialInnerShootingThreshold) R B hR0
    (radialMatchedProfile n z) (spectralPhysicalLiouvillePair f g) hQc hqc).2.norm.pow 2
  have hdc := (spectralPhysicalShellDensity_continuous f g hf hg).continuousOn (s := Icc R B)
  have hb (r : ℝ) (hr : r ∈ Icc R B) :
      ‖spectralShellMinusForcing (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) r
        (spectralPhysicalLiouvillePair f g r)‖^2 ≤ (1/R^2)^2*spectralPhysicalShellDensity f g r := by
    apply spectralPhysicalLiouvillePair_minus_forcing_sq R r hR0 hr.1
    apply (le_div_iff₀ (sq_pos_of_pos (hR0.trans_le hr.1))).mpr
    simpa only [mul_comm] using (hn z r (hR.trans_le hr.1)).le
  have hi := intervalIntegral.integral_mono_on (μ := volume) hRB
    (hfc.intervalIntegrable_of_Icc hRB)
    ((hdc.const_mul ((1/R^2)^2)).intervalIntegrable_of_Icc hRB) hb
  rw [intervalIntegral.integral_const_mul] at hi
  have hfull := hi.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg _))
  exact (intervalIntegral.integral_mono_interval ha.1 ha.2 le_rfl
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (hfc.intervalIntegrable_of_Icc hRB)).trans hfull

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact oscillator energy for the forced no-turn channel. -/

namespace DefocusingNLS

theorem spectralComplex_normSq_hasDerivAt (f : ℝ → ℂ) (f' : ℂ) (r : ℝ)
    (hf : HasDerivAt f f' r) :
    HasDerivAt (fun t => Complex.normSq (f t)) (2*(star (f r)*f').re) r := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hf.star.mul hf)
  have he : (fun t => (star (f t)*f t).re) = (fun t => Complex.normSq (f t)) := by
    funext t
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
    ring
  change HasDerivAt (fun t => (star (f t)*f t).re) _ r at hd
  rw [he] at hd
  apply hd.congr_deriv
  change (star f'*f r+star (f r)*f').re = _
  simp only [Complex.add_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem spectralOscillatoryEnergy_hasDerivAt (q : ℝ → ℂ × ℂ) (F : ℝ → ℝ)
    (Fp gamma : ℝ) (forcing : ℂ) (r : ℝ) (hF : HasDerivAt F Fp r)
    (hq : HasDerivAt q (spectralScalarField ((F r : ℂ)+Complex.I*(gamma : ℂ)) (q r)+
      (0,forcing)) r) :
    HasDerivAt (fun t => spectralOscillatoryEnergy (F t) (q t))
      (Fp*Complex.normSq (q r).1-2*gamma*spectralScalarFlux (q r)+
        2*(star (q r).2*forcing).re) r := by
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have hN1 := spectralComplex_normSq_hasDerivAt _ _ r h1
  have hN2 := spectralComplex_normSq_hasDerivAt _ _ r h2
  apply (hN2.add (hF.mul hN1)).congr_deriv
  simp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
    spectralScalarField,Prod.fst_add,Prod.snd_add,add_zero]
  dsimp only [spectralScalarFlux]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,
    Complex.neg_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.normSq_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryEnergyBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform differential energy bound on the oscillatory exterior shell. -/

namespace DefocusingNLS

theorem spectralScalarFlux_energy_bound (q : ℂ × ℂ) :
    2*|spectralScalarFlux q| ≤ Complex.normSq q.1+Complex.normSq q.2 := by
  have hh := Complex.abs_im_le_norm (star q.1*q.2)
  rw [norm_mul,norm_star] at hh
  rw [← Complex.sq_norm,← Complex.sq_norm]
  dsimp only [spectralScalarFlux]
  nlinarith [sq_nonneg (‖q.1‖-‖q.2‖)]

theorem spectralOscillatoryEnergy_deriv_bound (F Fp gamma K G : ℝ)
    (q : ℂ × ℂ) (forcing : ℂ) (hF : 1 ≤ F) (hK : 0 ≤ K)
    (hFp : Fp ≤ K*F) (hG : |gamma| ≤ G) :
    Fp*Complex.normSq q.1-2*gamma*spectralScalarFlux q+2*(star q.2*forcing).re ≤
      (K+2*G+1)*spectralOscillatoryEnergy F q+‖forcing‖^2 := by
  have hG0 : 0 ≤ G := (abs_nonneg gamma).trans hG
  have hq1 := Complex.normSq_nonneg q.1
  have hq2 := Complex.normSq_nonneg q.2
  have hmass : Complex.normSq q.1 ≤ spectralOscillatoryEnergy F q := by
    dsimp only [spectralOscillatoryEnergy]
    nlinarith
  have hvel : Complex.normSq q.2 ≤ spectralOscillatoryEnergy F q := by
    dsimp only [spectralOscillatoryEnergy]
    nlinarith
  have hlead : Fp*Complex.normSq q.1 ≤ K*spectralOscillatoryEnergy F q := by
    have hh := mul_le_mul_of_nonneg_right hFp hq1
    dsimp only [spectralOscillatoryEnergy]
    nlinarith
  have hflux : -2*gamma*spectralScalarFlux q ≤ G*(Complex.normSq q.1+Complex.normSq q.2) := by
    calc
      _ ≤ |-2*gamma*spectralScalarFlux q| := le_abs_self _
      _ = |gamma| *(2*|spectralScalarFlux q|) := by rw [abs_mul,abs_mul]; norm_num; ring
      _ ≤ G*(Complex.normSq q.1+Complex.normSq q.2) :=
        mul_le_mul hG (spectralScalarFlux_energy_bound q) (by positivity) hG0
  have hflux' : -2*gamma*spectralScalarFlux q ≤ 2*G*spectralOscillatoryEnergy F q :=
    hflux.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hmass hvel) hG0])
  have hforcing : 2*(star q.2*forcing).re ≤ Complex.normSq q.2+‖forcing‖^2 := by
    have hh := Complex.re_le_norm (star q.2*forcing)
    rw [norm_mul,norm_star] at hh
    rw [← Complex.sq_norm]
    nlinarith [sq_nonneg (‖q.2‖-‖forcing‖)]
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Oscillatory energy propagation for the actual no-turn frequency. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralNoTurn_energy_propagation
    (beta eta omega gamma C R a b : ℝ)
    (hbeta : 0 ≤ beta) (heta : 0 ≤ eta) (hw : 2 ≤ omega) (hgamma : |gamma| ≤ 8)
    (hC : 0 ≤ C) (hR : 0 < R) (hRa : R ≤ a) (hab : a ≤ b)
    (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2)
    (q : ℝ → ℂ × ℂ) (forcing : ℝ → ℂ)
    (hq : ContinuousOn q (Icc a b)) (hf : ContinuousOn forcing (Icc a b))
    (hD : ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField
      ((homogeneousSpectralLocalizationFrequency (-1) beta eta omega r : ℂ)+
        Complex.I*(gamma : ℂ)) (q r)+(0,forcing r)) r) :
    ∀ r ∈ Icc a b,
      spectralOscillatoryEnergy (homogeneousSpectralLocalizationFrequency (-1) beta eta omega r) (q r) ≤
      (spectralOscillatoryEnergy (homogeneousSpectralLocalizationFrequency (-1) beta eta omega a) (q a)+
        ∫ t in a..b, ‖forcing t‖^2)*Real.exp ((2/R+4*C/R^3+17)*(r-a)) := by
  let F := homogeneousSpectralLocalizationFrequency (-1) beta eta omega
  let K := 2/R+4*C/R^3
  let y := fun r => spectralOscillatoryEnergy (F r) (q r)
  let dy := fun r => spectralLiouvilleSlope eta r*Complex.normSq (q r).1-
    2*gamma*spectralScalarFlux (q r)+2*(star (q r).2*forcing r).re
  have hFp : ∀ r ∈ Icc a b, 0 < r := fun r hr => hR.trans_le (hRa.trans hr.1)
  have hcF : ContinuousOn F (Icc a b) := fun r hr =>
    (homogeneousSpectralLocalizationFrequency_hasDerivAt (-1) beta eta omega r (hFp r hr)).continuousAt.continuousWithinAt
  have hcFp : ContinuousOn (spectralLiouvilleSlope eta) (Icc a b) := fun r hr =>
    (spectralLiouvilleSlope_hasDerivAt eta r (hFp r hr)).continuousAt.continuousWithinAt
  have hc1 := Complex.continuous_normSq.comp_continuousOn hq.fst
  have hc2 := Complex.continuous_normSq.comp_continuousOn hq.snd
  have hflux : ContinuousOn (fun r => spectralScalarFlux (q r)) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn (hq.fst.star.mul hq.snd)
  have hcy : ContinuousOn y (Icc a b) := hc2.add (hcF.mul hc1)
  have hcdy : ContinuousOn dy (Icc a b) :=
    ((hcFp.mul hc1).sub (hflux.const_mul (2*gamma))).add
      ((Complex.continuous_re.comp_continuousOn (hq.snd.star.mul hf)).const_mul 2)
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  have hyD : ∀ r ∈ Ioo a b, HasDerivAt y (dy r) r := by
    intro r hr
    exact spectralOscillatoryEnergy_hasDerivAt q F _ gamma (forcing r) r
      (homogeneousSpectralLocalizationFrequency_hasDerivAt (-1) beta eta omega r
        (hFp r ⟨hr.1.le,hr.2.le⟩)) (hD r ⟨hr.1.le,hr.2.le⟩)
  have hbnd : ∀ r ∈ Icc a b, dy r ≤ (K+17)*y r+‖forcing r‖^2 := by
    intro r hr
    have hRr := hRa.trans hr.1
    have hFlo := spectralNoTurn_frequency_lower beta eta omega C R r hbeta
      (by linarith) hR hRr hL hCR
    have hslope := spectralNoTurn_slope_bound beta eta omega C R r hbeta heta
      (by linarith) hC hR hRr hL hCR
    have h := spectralOscillatoryEnergy_deriv_bound (F r) (spectralLiouvilleSlope eta r)
      gamma K 8 (q r) (forcing r) (by dsimp only [F] <;> nlinarith [sq_nonneg r]) hK hslope hgamma
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    dsimp only [y]
    ring
  exact spectral_forced_gronwall a b (K+17) hab (by linarith) y dy (fun r => ‖forcing r‖^2)
    hcy hcdy (hf.norm.pow 2) (fun _ _ => sq_nonneg _) hyD hbnd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalOscillatoryEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual eigenpair inherits the no-turn shell energy estimate; its
coefficient equation and forcing continuity are discharged internally. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralPhysicalLiouvillePair_oscillatory_energy
    (a beta eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a beta m Q (eta : ℂ) lam f g)
    (hQ : ContinuousOn Q (Ioi 0)) (C R r₀ r₁ : ℝ)
    (hbeta : 0 ≤ beta) (heta : 0 ≤ eta) (hw : 2 ≤ lam.im)
    (hgamma : |a+lam.re-3| ≤ 8) (hC : 0 ≤ C) (hR : 0 < R)
    (hRr : R ≤ r₀) (hrr : r₀ ≤ r₁)
    (hL : eta+99/4 ≤ C*lam.im) (hCR : 2*C ≤ R^2) :
    let q := spectralPhysicalLiouvillePair f g
    let F := homogeneousSpectralLocalizationFrequency (-1) beta eta lam.im
    ∀ r ∈ Icc r₀ r₁,
      spectralOscillatoryEnergy (F r) (q r).2 ≤
      (spectralOscillatoryEnergy (F r₀) (q r₀).2+
        ∫ t in r₀..r₁, ‖spectralShellMinusForcing m (Q t) t (q t)‖^2)*
          Real.exp ((2/R+4*C/R^3+17)*(r-r₀)) := by
  let q := spectralPhysicalLiouvillePair f g
  have hr₀ : 0 < r₀ := hR.trans_le hRr
  have hsub : Icc r₀ r₁ ⊆ Ioi 0 := fun r hr => hr₀.trans_le hr.1
  have hqc : ContinuousOn q (Icc r₀ r₁) :=
    (spectralPhysicalLiouvillePair_continuousOn a beta eta m Q lam f g hf hg he).mono hsub
  have hforcing := (spectralShellForcing_continuousOn m r₀ r₁ hr₀ Q q (hQ.mono hsub) hqc).2
  exact spectralNoTurn_energy_propagation beta eta lam.im (-(a+lam.re-3)) C R r₀ r₁
    hbeta heta hw (by simpa only [abs_neg] using hgamma) hC hR hRr hrr hL hCR
    (fun r => (q r).2) (fun r => spectralShellMinusForcing m (Q r) r (q r)) hqc.snd hforcing
    (fun r hr => (spectralPhysicalLiouvillePair_equation a beta eta m Q lam f g hf hg he r (hsub hr)).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalOscillatoryBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A good initial Cauchy point and bounded forcing give a uniform bound
for the oscillatory channel throughout the remaining shell. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralPhysicalLiouvillePair_oscillatory_bound
    (a beta eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a beta m Q (eta : ℂ) lam f g)
    (hQ : ContinuousOn Q (Ioi 0)) (C R r₀ B A M : ℝ)
    (hbeta : 0 ≤ beta) (heta : 0 ≤ eta) (hw : 2 ≤ lam.im)
    (hgamma : |a+lam.re-3| ≤ 8) (hC : 0 ≤ C) (hR : 0 < R)
    (hRr : R ≤ r₀) (hrB : r₀ ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hL : eta+99/4 ≤ C*lam.im) (hCR : 2*C ≤ R^2)
    (hinit : spectralOscillatoryEnergy
      (homogeneousSpectralLocalizationFrequency (-1) beta eta lam.im r₀)
      (spectralPhysicalLiouvillePair f g r₀).2 ≤ A)
    (hforce : (∫ r in r₀..B, ‖spectralShellMinusForcing m (Q r) r
      (spectralPhysicalLiouvillePair f g r)‖^2) ≤ M) :
    ∀ r ∈ Icc r₀ B,
      ‖(spectralPhysicalLiouvillePair f g r).2.2‖^2+
      lam.im*‖(spectralPhysicalLiouvillePair f g r).2.1‖^2 ≤
        2*(A+M)*Real.exp ((2/R+4*C/R^3+17)*(B-R)) := by
  have hb := spectralPhysicalLiouvillePair_oscillatory_energy a beta eta m Q lam f g hf hg he
    hQ C R r₀ B hbeta heta hw hgamma hC hR hRr hrB hL hCR
  let K := 2/R+4*C/R^3+17
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  intro r hr
  have he := hb r hr
  have hbase := add_le_add hinit hforce
  have hex : Real.exp (K*(r-r₀)) ≤ Real.exp (K*(B-R)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hK)
  have henergy : spectralOscillatoryEnergy
      (homogeneousSpectralLocalizationFrequency (-1) beta eta lam.im r)
      (spectralPhysicalLiouvillePair f g r).2 ≤ (A+M)*Real.exp (K*(B-R)) :=
    he.trans ((mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hex (add_nonneg hA hM)))
  have hF := spectralNoTurn_frequency_lower beta eta lam.im C R r hbeta
    (by linarith) hR (hRr.trans hr.1) hL hCR
  simp only [spectralOscillatoryEnergy,← Complex.sq_norm] at henergy
  change _ ≤ 2*(A+M)*Real.exp (K*(B-R))
  nlinarith [sq_nonneg r,sq_nonneg ‖(spectralPhysicalLiouvillePair f g r).2.2‖,
    mul_nonneg (show 0 ≤ homogeneousSpectralLocalizationFrequency (-1) beta eta lam.im r-lam.im/2 by
      nlinarith [sq_nonneg r]) (sq_nonneg ‖(spectralPhysicalLiouvillePair f g r).2.1‖)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIIOscillatoryBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual normalized Case II eigenpair has a uniformly bounded
negative-channel Cauchy energy from its first-half good point onward. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_oscillatory_bound_oai
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (C R B : ℝ) (hC : 0 ≤ C) (hR : innerBoundaryRadius < R) (hRB : R < B) (hCR : 2*C ≤ R^2)
    (hangular : ∀ᶠ i in atTop, (ell i : ℝ)*(ell i+10)+99/4 ≤ C*(lam i).im)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0))
    (hnorm : ∀ i, (∫ r in R..B, spectralPhysicalShellDensity (f i) (g i) r) ≤ 1) :
    ∃ (φ : ℕ → ℕ) (M : ℝ), StrictMono φ ∧ 0 ≤ M ∧ ∀ᶠ n in atTop,
      ∃ r₀ ∈ Icc R ((R+B)/2),
      (lam (φ n)).im*‖(spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) r₀).1.1‖^2 ≤ M ∧
      ∀ r ∈ Icc r₀ B,
        let q := spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) r
        ‖q.2.2‖^2+(lam (φ n)).im*‖q.2.1‖^2 ≤ M := by
  obtain ⟨φ,hφ,hpoint⟩ := spectralMatched_caseII_good_point s hs z z0 hz hX hmatch N hN lam ell
    hhalf hupper hw C R B hC hR hRB hCR hangular f g hf hg he hbounded hL2f hL2g hnorm
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  let G := 2*(1+(11/(2*R)+B/4)^2)/((R+B)/2-R)
  let D := C/R^2+2
  let A := G+8*48^2*D*G
  let M₀ := 2*(A+(1/R^2)^2)*Real.exp ((2/R+4*C/R^3+17)*(B-R))
  let M := max (8*48^2*G) M₀
  have hwidth : 0 < (R+B)/2-R := by linarith
  have hG : 0 ≤ G := by dsimp only [G] <;> positivity
  have hD : 0 ≤ D := by dsimp only [D] <;> positivity
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀] <;> positivity
  have hM : 0 ≤ M := hM₀.trans (le_max_right _ _)
  have hforce := (hs.comp hφ).tendsto_atTop.eventually (radialMatched_shell_forcing_energy R B hR hRB.le)
  refine ⟨φ,M,hφ,hM,?_⟩
  filter_upwards [hpoint,hforce,hφ.tendsto_atTop.eventually hangular,
    (hw.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop (2*(B^2/16+1)))]
    with n hpn hfn han hwn
  obtain ⟨r₀,hr₀,hqderiv,hqvalue⟩ := hpn
  dsimp only [Function.comp_def] at hwn hfn
  let q := spectralPhysicalLiouvillePair (f (φ n)) (g (φ n))
  have hw2 : 2 ≤ (lam (φ n)).im := by nlinarith [sq_nonneg B]
  have hbeta := (radialShooting_geometry (profileMatchingParameter (z (φ n)))).1
  have hbeta0 : 0 ≤ radialShootingB (profileMatchingParameter (z (φ n))) := by linarith [hbeta.1]
  have hbeta1 : radialShootingB (profileMatchingParameter (z (φ n))) ≤ 1 := by linarith [hbeta.2]
  have hgamma : |radialShootingA (s (φ n))+(lam (φ n)).re-3| ≤ 8 := by
    have ha := radialShootingA_bounds (s (φ n)) (profileMatchingParameter (z (φ n)))
    exact abs_le.mpr ⟨by linarith [hhalf (φ n)],by linarith [hupper (φ n)]⟩
  have hrB : r₀ ≤ B := by linarith [hr₀.2]
  have hfreq := spectralCaseII_shell_frequency
    (radialShootingB (profileMatchingParameter (z (φ n)))) ((ell (φ n) : ℝ)*(ell (φ n)+10))
    (lam (φ n)).im C R B r₀ hbeta0 hbeta1 (by positivity) hC hR0 hr₀.1 hrB hwn han hCR
  have hv : (lam (φ n)).im*‖(q r₀).2.1‖^2 ≤ 8*48^2*G := by
    have hw0 : 0 ≤ (lam (φ n)).im := by linarith
    have hsquare : (Real.sqrt (lam (φ n)).im/48)^2 = (lam (φ n)).im/48^2 := by
      rw [div_pow,Real.sq_sqrt hw0]
    rw [hsquare] at hqvalue
    change (lam (φ n)).im/48^2*(‖(q r₀).1.1‖^2+‖(q r₀).2.1‖^2) ≤ 8*G at hqvalue
    nlinarith [mul_nonneg hw0 (sq_nonneg ‖(q r₀).1.1‖)]
  have hi : spectralOscillatoryEnergy
      (homogeneousSpectralLocalizationFrequency (-1) (radialShootingB (profileMatchingParameter (z (φ n))))
        ((ell (φ n) : ℝ)*(ell (φ n)+10)) (lam (φ n)).im r₀) (q r₀).2 ≤ A := by
    have hdv : ‖(q r₀).2.2‖^2 ≤ G := by
      change ‖(q r₀).1.2‖^2+‖(q r₀).2.2‖^2 ≤ G at hqderiv
      nlinarith [sq_nonneg ‖(q r₀).1.2‖]
    have hFup := (le_abs_self _).trans hfreq.2.2.2
    change _ ≤ D*(lam (φ n)).im at hFup
    have hprod := mul_le_mul_of_nonneg_right hFup (sq_nonneg ‖(q r₀).2.1‖)
    have hprod' := mul_le_mul_of_nonneg_left hv hD
    dsimp only [spectralOscillatoryEnergy,A]
    simp only [← Complex.sq_norm]
    nlinarith only [hdv,hprod,hprod']
  have hQ : ContinuousOn (radialMatchedProfile (s (φ n)) (z (φ n))) (Ioi 0) :=
    (radialMatchedProfile_contDiffOn _ _ (hX (φ n)) (hmatch (φ n))).continuousOn
  have hfbound := hfn (z (φ n)) (hX (φ n)) (hmatch (φ n)) (f (φ n)) (g (φ n))
    (hf (φ n)) (hg (φ n)) 1 (hnorm (φ n)) r₀ ⟨hr₀.1,hrB⟩
  simp only [mul_one] at hfbound
  have hosc := spectralPhysicalLiouvillePair_oscillatory_bound
    (radialShootingA (s (φ n))) (radialShootingB (profileMatchingParameter (z (φ n))))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (s (φ n)+radialInnerShootingThreshold)
    (radialMatchedProfile (s (φ n)) (z (φ n))) (lam (φ n)) (f (φ n)) (g (φ n))
    (hf (φ n)) (hg (φ n)) (he (φ n)) hQ C R r₀ B A ((1/R^2)^2)
    hbeta0 (by positivity) hw2 hgamma hC hR0 hr₀.1 hrB hA (sq_nonneg _) han hCR hi hfbound
  refine ⟨r₀,hr₀,?_,?_⟩
  · apply le_trans _ (le_max_left _ _)
    have hw0 : 0 ≤ (lam (φ n)).im := by linarith
    rw [div_pow,Real.sq_sqrt hw0] at hqvalue
    change (lam (φ n)).im/48^2*(‖(q r₀).1.1‖^2+‖(q r₀).2.1‖^2) ≤ 8*G at hqvalue
    nlinarith [mul_nonneg hw0 (sq_nonneg ‖(q r₀).2.1‖)]
  · intro r hr
    exact (hosc r hr).trans (le_max_right _ _)

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralMatched_caseII_oscillatory_bound_oai := @OAI.DefocusingNLS.spectralMatched_caseII_oscillatory_bound_oai
