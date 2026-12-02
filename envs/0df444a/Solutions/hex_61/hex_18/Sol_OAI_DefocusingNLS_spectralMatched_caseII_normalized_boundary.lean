-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralMatched_caseII_normalized_boundary
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:51.291488+00:00
-- url     : https://prove2.me/submissions/866312f0-5320-40d9-90a6-2eec3e3ed875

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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_52.hex_b6.Thm_OAI_DefocusingNLS_spectralMatched_caseII_boundary_from_flux
import Theorems.hex_5c.hex_8b.Thm_OAI_DefocusingNLS_spectralMatched_caseII_oscillatory_bound
import Theorems.hex_e6.hex_ac.Thm_OAI_DefocusingNLS_spectralMatched_uniform_shell_vanishing
import Theorems.hex_3f.hex_0f.Thm_OAI_DefocusingNLS_spectralTurning_outgoing_uniform_relative_bounds
import Theorems.hex_57.hex_86.Thm_OAI_DefocusingNLS_spectralTurning_uniform_boundary_systems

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

theorem radialMatchedWeightedFlux_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialWeightedFlux (radialMatchedProfile n z))
      ((6-2*radialShootingA n)*Complex.normSq (radialMatchedProfile n z r)-
        11/r*radialWeightedFlux (radialMatchedProfile n z) r) r := by
  have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hr).contDiffAt
    (Ioi_mem_nhds hr)
  apply radialWeightedFlux_hasDerivAt (n+radialInnerShootingThreshold)
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) r hr.ne' _
    (hs.differentiableAt (by simp))
    ((hs.derivWithin (m := 1) (by first | simp | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by simp))
  exact radialMatchedProfile_stationary n z hX hz r hr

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorVelocity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exterior velocity and deformation depend only on the canonical logarithmic jet. -/

namespace DefocusingNLS
open ProfileCertificate

theorem complex_logDerivative_re (q d : ℂ) :
    (d/q).re=(star q*d).re/Complex.normSq q := by
  simp only [Complex.div_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem complex_logDerivative_im (q d : ℂ) :
    (d/q).im=(star q*d).im/Complex.normSq q := by
  simp only [Complex.div_im,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the pressure and its transport, including the regular origin. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexNormSq_hasDerivAt (Q : ℝ → ℂ) (r : ℝ)
    (hQ : DifferentiableAt ℝ Q r) :
    HasDerivAt (fun t => Complex.normSq (Q t)) (2*(star (Q r)*deriv Q r).re) r := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
    (hQ.hasDerivAt.star.mul hQ.hasDerivAt)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp [Complex.normSq_apply,Complex.mul_re]
  · simp only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLogGaugeCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex logarithmic coefficients equal the real mass and transport coefficients. -/

namespace DefocusingNLS

theorem spectralLogGauge_mass (q dq : ℂ) :
    dq/q+star dq/star q=((2*(star q*dq).re/Complex.normSq q : ℝ) : ℂ) := by
  have hs : star (dq/q)=star dq/star q := by simp only [star_div₀]
  rw [show 2*(star q*dq).re/Complex.normSq q=2*((star q*dq).re/Complex.normSq q) by ring,
    ← hs,← complex_logDerivative_re]
  generalize dq/q=v
  apply Complex.ext <;> simp
  ring

theorem spectralLogGauge_transport (q dq : ℂ) (r : ℝ) :
    (r : ℂ)/2-Complex.I*(dq/q-star dq/star q)=
      ((r/2+2*(star q*dq).im/Complex.normSq q : ℝ) : ℂ) := by
  have hs : star (dq/q)=star dq/star q := by simp only [star_div₀]
  rw [show 2*(star q*dq).im/Complex.normSq q=2*((star q*dq).im/Complex.normSq q) by ring,
    ← hs,← complex_logDerivative_im]
  generalize dq/q=v
  apply Complex.ext <;> simp
  ring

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coefficients of the actual gauge equation are precisely those of the weak pencil. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedGauge_coefficients (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    let Q := radialMatchedEvenProfile n z
    let μ := radialMatchedMassFunction n z
    let A := radialMatchedTransportFunction n z
    HasDerivAt μ (2*(star (Q r)*deriv Q r).re) r ∧
    HasDerivAt A ((6-2*radialShootingA n)*μ r-11/r*A r) r ∧
    (deriv Q r/Q r+star (deriv Q r)/star (Q r)=
      ((2*(star (Q r)*deriv Q r).re : ℝ) : ℂ)/(μ r : ℂ)) ∧
    ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r))=
      (A r : ℂ)/(μ r : ℂ)) := by
  dsimp only
  have he := radialMatchedEvenProfile_eventuallyEq n z r hr
  have hμ : HasDerivAt (radialMatchedMassFunction n z)
      (2*(star (radialMatchedProfile n z r)*deriv (radialMatchedProfile n z) r).re) r := by
    have h := radialComplexNormSq_hasDerivAt (radialMatchedProfile n z) r
      (radialMatchedProfile_differentiable n z hX hz r)
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (fun t => Complex.sq_norm (radialMatchedProfile n z t))
  have hAeq (t : ℝ) (ht : 0 < t) : radialMatchedTransportFunction n z t=
      radialWeightedFlux (radialMatchedProfile n z) t :=
    (radialMatchedWeightedFlux_average_nonneg n z hX hz t ht.le).symm
  have hA := (radialMatchedWeightedFlux_hasDerivAt n z hX hz r hr).congr_of_eventuallyEq
    (show radialMatchedTransportFunction n z =ᶠ[𝓝 r] radialWeightedFlux (radialMatchedProfile n z) from by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact hAeq t ht)
  have hm : radialMatchedMassFunction n z r=Complex.normSq (radialMatchedEvenProfile n z r) := by
    rw [he.eq_of_nhds]
    exact Complex.sq_norm _
  have hmn : radialMatchedMassFunction n z r ≠ 0 := by
    rw [hm]
    exact (Complex.normSq_pos.mpr (radialMatchedEvenProfile_ne_zero n z hX r)).ne'
  have hAvalue : radialMatchedTransportFunction n z r=
      r/2*Complex.normSq (radialMatchedEvenProfile n z r)+
        2*(star (radialMatchedEvenProfile n z r)*deriv (radialMatchedEvenProfile n z) r).im := by
    rw [hAeq r hr]
    simp only [radialWeightedFlux,he.eq_of_nhds,he.deriv_eq]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [he.eq_of_nhds,he.deriv_eq] using hμ
  · simpa only [← hAeq r hr,radialMatchedMassFunction,Complex.sq_norm] using hA
  · rw [spectralLogGauge_mass,← hm]
    push_cast
    rfl
  · rw [spectralLogGauge_transport,hAvalue,← hm]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hmn]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeClassicalFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Divergence identities for the finite-pressure radial eigenvalue system. -/

namespace DefocusingNLS

/-- Differentiating the two actual fluxes gives precisely the weak-system sources. -/
theorem spectralGaugeClassicalFlux (μ A : ℝ → ℝ) (f g : ℝ → ℂ)
    (r dμ c : ℝ) (η lam pressure : ℂ) (hr : r ≠ 0) (hμn : μ r ≠ 0)
    (hμ : HasDerivAt μ dμ r)
    (hA : HasDerivAt A (c*μ r-11/r*A r) r)
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hdf : DifferentiableAt ℝ (deriv f) r) (hdg : DifferentiableAt ℝ (deriv g) r)
    (heF : lam*f r=-(deriv (deriv g) r+
      (11/(r : ℂ)+(dμ : ℂ)/(μ r : ℂ))*deriv g r-η/(r : ℂ)^2*g r)-
        (A r : ℂ)/(μ r : ℂ)*deriv f r)
    (heG : lam*g r=deriv (deriv f) r+
      (11/(r : ℂ)+(dμ : ℂ)/(μ r : ℂ))*deriv f r-η/(r : ℂ)^2*f r-
        (A r : ℂ)/(μ r : ℂ)*deriv g r-pressure*f r) :
    HasDerivAt (spectralGaugeFirstFlux μ A f g)
      (η*(r : ℂ)^9*(μ r : ℂ)*f r+
        (r : ℂ)^11*(μ r : ℂ)*(pressure*f r+(lam-(c : ℂ))*g r)) r ∧
    HasDerivAt (spectralGaugeSecondFlux μ A f g)
      (η*(r : ℂ)^9*(μ r : ℂ)*g r+
        (r : ℂ)^11*(μ r : ℂ)*((c : ℂ)-lam)*f r) r := by
  have hpow := ((hasDerivAt_id r).ofReal_comp).pow 11
  have hfirst := hpow.mul ((hμ.ofReal_comp.mul hdf.hasDerivAt).sub
    (hA.ofReal_comp.mul hg.hasDerivAt))
  have hsecond := hpow.mul ((hμ.ofReal_comp.mul hdg.hasDerivAt).add
    (hA.ofReal_comp.mul hf.hasDerivAt))
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hμC : (μ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμn
  constructor
  · apply hfirst.congr_deriv
    dsimp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    push_cast
    linear_combination (norm := (field_simp [hrC,hμC] <;> ring_nf))
      -(r : ℂ)^11*(μ r : ℂ)*heG
  · apply hsecond.congr_deriv
    dsimp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    push_cast
    linear_combination (norm := (field_simp [hrC,hμC] <;> ring_nf))
      (r : ℂ)^11*(μ r : ℂ)*heF

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact weighted flux equations for a matched-profile gauge eigenmode. -/

open Set
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedGauge_flux (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeEigenpair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) η lam f g) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralGaugeFirstFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g)
      (radialMatchedGaugeFirstSource n z η lam f g r) r ∧
    HasDerivAt (spectralGaugeSecondFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g)
      (radialMatchedGaugeSecondSource n z η lam f g r) r := by
  obtain ⟨hμ,hA,hlog,hvel⟩ := radialMatchedGauge_coefficients n z hX hz r hr
  obtain ⟨hF,hG⟩ := he r hr
  simp only [add_assoc,hlog,hvel] at hF hG
  have hμn : radialMatchedMassFunction n z r ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.le))
  have h := spectralGaugeClassicalFlux (radialMatchedMassFunction n z)
    (radialMatchedTransportFunction n z) f g r
    (2*(star (radialMatchedEvenProfile n z r)*deriv (radialMatchedEvenProfile n z) r).re)
    (6-2*radialShootingA n) η lam
    (2*((n+radialInnerShootingThreshold : ℕ) : ℂ)*
      ((‖radialMatchedEvenProfile n z r‖^(2*(n+radialInnerShootingThreshold)) : ℝ) : ℂ))
    hr.ne' hμn hμ hA
    (hf.differentiable (by norm_num) r) (hg.differentiable (by norm_num) r)
    ((hf.deriv' (n := 1)).differentiable (by norm_num) r)
    ((hg.deriv' (n := 1)).differentiable (by norm_num) r) hF hG
  simpa only [radialMatchedGaugeFirstSource,radialMatchedGaugeSecondSource,
    radialMatchedEvenProfile_nonneg n z r hr.le] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalContinuousTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A classical flux can be tested against its own C¹ eigenfunction;
compact support is unnecessary on the finite radial interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralClassicalFlux_continuous_test (R : ℝ) (hR : 0 ≤ R) (F H φ : ℝ → ℂ)
    (hF : ContinuousOn F (Icc 0 R)) (hH : ContinuousOn H (Icc 0 R))
    (hD : ∀ r ∈ Ioo 0 R, HasDerivAt F (H r) r) (h0 : F 0=0)
    (hφ : ContDiff ℝ 1 φ) :
    (∫ r in (0 : ℝ)..R, star (deriv φ r)*F r)+
      (∫ r in (0 : ℝ)..R, star (φ r)*H r)=star (φ R)*F R := by
  have he : (∫ r in (0 : ℝ)..R, star (φ r)*H r)=
      star (φ R)*F R-star (φ 0)*F 0-
        ∫ r in (0 : ℝ)..R, star (deriv φ r)*F r := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa only [uIcc_of_le hR] using hφ.continuous.star.continuousOn (s := Icc 0 R)
    · simpa only [uIcc_of_le hR] using hF
    · intro r _
      exact ((hφ.differentiable (by norm_num) r).hasDerivAt).star
    · intro r hr
      exact hD r (by simpa only [min_eq_left hR,max_eq_right hR] using hr)
    · exact (hφ.continuous_deriv (by norm_num)).star.intervalIntegrable 0 R
    · exact hH.intervalIntegrable_of_Icc hR
  rw [h0,mul_zero,sub_zero] at he
  linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialGaugeCrossPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Testing the pressure-free gauge equation against its second component
gives the exact cross-pairing identity used in Case II. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralGaugeSecond_self_pairing (R : ℝ) (hR : 0 ≤ R)
    (mu A : ℝ → ℝ) (hmu : Continuous mu) (hA : Continuous A)
    (eta c lam : ℂ) (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hflux : ∀ r ∈ Ioo 0 R, HasDerivAt (spectralGaugeSecondFlux mu A f g)
      (eta*(r : ℂ)^9*(mu r : ℂ)*g r+(r : ℂ)^11*(mu r : ℂ)*(c-lam)*f r) r) :
    (lam-c)*(∫ r in (0 : ℝ)..R, (r : ℂ)^11*(mu r : ℂ)*star (g r)*f r) =
      ((∫ r in (0 : ℝ)..R, r^11*mu r*‖deriv g r‖^2 : ℝ) : ℂ)+
      eta*((∫ r in (0 : ℝ)..R, r^9*mu r*‖g r‖^2 : ℝ) : ℂ)+
      (∫ r in (0 : ℝ)..R, (r : ℂ)^11*(A r : ℂ)*star (deriv g r)*f r)-
      star (g R)*spectralGaugeSecondFlux mu A f g R := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdg := hg.continuous_deriv (by norm_num)
  let F := spectralGaugeSecondFlux mu A f g
  let H := fun r : ℝ => eta*(r : ℂ)^9*(mu r : ℂ)*g r+(r : ℂ)^11*(mu r : ℂ)*(c-lam)*f r
  have hFc : Continuous F := by
    change Continuous (fun r : ℝ => (r : ℂ)^11*((mu r : ℂ)*deriv g r+(A r : ℂ)*f r))
    fun_prop
  have hHc : Continuous H := by dsimp only [H]; fun_prop
  have ht := spectralClassicalFlux_continuous_test R hR F H g hFc.continuousOn hHc.continuousOn
    hflux (by simp [F,spectralGaugeSecondFlux]) (hg.of_le (by norm_num))
  let D := fun r : ℝ => ((r^11*mu r*‖deriv g r‖^2 : ℝ) : ℂ)
  let G := fun r : ℝ => ((r^9*mu r*‖g r‖^2 : ℝ) : ℂ)
  let T := fun r : ℝ => (r : ℂ)^11*(A r : ℂ)*star (deriv g r)*f r
  let C := fun r : ℝ => (r : ℂ)^11*(mu r : ℂ)*star (g r)*f r
  have hDc : Continuous D := by dsimp only [D]; fun_prop
  have hGc : Continuous G := by dsimp only [G]; fun_prop
  have hTc : Continuous T := by dsimp only [T]; fun_prop
  have hCc : Continuous C := by dsimp only [C]; fun_prop
  have hn (z : ℂ) : star z*z = ((‖z‖^2 : ℝ) : ℂ) := by
    simp only [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
  have hp (r : ℝ) : star (deriv g r)*F r+star (g r)*H r =
      D r+eta*G r+T r-(lam-c)*C r := by
    dsimp only [D,G,T,C,F,H,spectralGaugeSecondFlux]
    push_cast
    calc
      _ = (r : ℂ)^11*(mu r : ℂ)*(star (deriv g r)*deriv g r)+
          eta*((r : ℂ)^9*(mu r : ℂ)*(star (g r)*g r))+
          (r : ℂ)^11*(A r : ℂ)*star (deriv g r)*f r-
          (lam-c)*((r : ℂ)^11*(mu r : ℂ)*star (g r)*f r) := by ring
      _ = _ := by rw [hn,hn]; simp only [Complex.ofReal_pow]
  have ht' : (∫ r in (0 : ℝ)..R, D r+eta*G r+T r-(lam-c)*C r) = star (g R)*F R := by
    rw [← intervalIntegral.integral_add] at ht
    · simpa only [hp] using ht
    · exact (hdg.star.mul hFc).intervalIntegrable 0 R
    · exact (hgc.star.mul hHc).intervalIntegrable 0 R
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_add,
    intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at ht'
  · dsimp only [D,G,T,C] at ht'
    rw [intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal] at ht'
    linear_combination -ht'
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformTransportBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual transport-to-mass ratio is bounded uniformly on every fixed ball. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatched_uniform_transport_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, ∀ r ∈ Icc 0 R,
      0 < radialMatchedMassFunction (s i) (z i) r ∧
      |radialMatchedTransportFunction (s i) (z i) r| ≤
        K*radialMatchedMassFunction (s i) (z i) r := by
  obtain ⟨c,M,hc,hM,_,hbound⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  let K := 6*R*M/c
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with i hi
  intro r hr
  let mu := radialMatchedMassFunction (s i) (z i)
  have hmu := radialMatchedMassFunction_continuous (s i) (z i) (hX i) (hm i)
  have hmur : c ≤ mu r := (hi r hr).1
  have hmuM : ∀ t ∈ Icc 0 r, mu t ≤ M := by
    intro t ht
    exact (le_abs_self (mu t)).trans (by simpa only [mu,radialMatchedMassFunction,Real.norm_eq_abs] using (hi t ⟨ht.1,ht.2.trans hr.2⟩).2)
  have havg := radialAverage_mono mu (fun _ => M) hmu continuous_const r hr.1 hmuM
  rw [radialAverage_const] at havg
  have havg0 : 0 ≤ radialAverage mu r := radialAverage_nonneg mu r (by
    intro t ht
    exact sq_nonneg _)
  have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
  have hcs : 0 ≤ 6-2*radialShootingA (s i) := by linarith [ha.2]
  have hcs6 : 6-2*radialShootingA (s i) ≤ 6 := by linarith [ha.1]
  have hA0 : 0 ≤ radialMatchedTransportFunction (s i) (z i) r := by
    change 0 ≤ (6-2*radialShootingA (s i))*(r*radialAverage mu r)
    exact mul_nonneg hcs (mul_nonneg hr.1 havg0)
  refine ⟨hc.trans_le hmur,?_⟩
  rw [abs_of_nonneg hA0]
  change (6-2*radialShootingA (s i))*(r*radialAverage mu r) ≤ K*mu r
  calc
    _ ≤ 6*(R*M) := by
      apply mul_le_mul hcs6 _ (mul_nonneg hr.1 havg0) (by norm_num)
      exact mul_le_mul hr.2 (by linarith : radialAverage mu r ≤ M) havg0 hR
    _ = K*c := by dsimp only [K]; field_simp
    _ ≤ K*mu r := mul_le_mul_of_nonneg_left hmur hK

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeCrossBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure-free equation bounds the cross pairing independently of
the spectral frequency after multiplication by its imaginary part. -/

open Set Filter MeasureTheory
namespace DefocusingNLS

theorem spectralGaugeSecond_cross_bound (R C M L : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (mu A : ℝ → ℝ) (hmu : Continuous mu) (hA : Continuous A)
    (eta c : ℝ) (heta : 0 ≤ eta) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hmu0 : ∀ r ∈ Icc 0 R, 0 ≤ mu r)
    (hAbound : ∀ r ∈ Icc 0 R, |A r| ≤ C*mu r)
    (hflux : ∀ r ∈ Ioo 0 R, HasDerivAt (spectralGaugeSecondFlux mu A f g)
      ((eta : ℂ)*(r : ℂ)^9*(mu r : ℂ)*g r+(r : ℂ)^11*(mu r : ℂ)*((c : ℂ)-lam)*f r) r)
    (henergy : (∫ r in (0 : ℝ)..R,
      r^11*mu r*(‖f r‖^2+‖deriv g r‖^2)+eta*r^9*mu r*‖g r‖^2) ≤ M)
    (hboundary : ‖star (g R)*spectralGaugeSecondFlux mu A f g R‖ ≤ L) :
    |lam.im| *‖∫ r in (0 : ℝ)..R, (r : ℂ)^11*(mu r : ℂ)*star (g r)*f r‖ ≤ (1+C)*M+L := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdg := hg.continuous_deriv (by norm_num)
  let e := fun r : ℝ => r^11*mu r*(‖f r‖^2+‖deriv g r‖^2)+eta*r^9*mu r*‖g r‖^2
  let H := fun r : ℝ => ((r^11*mu r*‖deriv g r‖^2+eta*r^9*mu r*‖g r‖^2 : ℝ) : ℂ)+
    (r : ℂ)^11*(A r : ℂ)*star (deriv g r)*f r
  have hec : Continuous e := by dsimp only [e]; fun_prop
  have hHc : Continuous H := by dsimp only [H]; fun_prop
  have hpoint r (hr : r ∈ Icc 0 R) : ‖H r‖ ≤ (1+C)*e r := by
    have hmr := hmu0 r hr
    have hr11 : 0 ≤ r^11 := pow_nonneg hr.1 _
    have hr9 : 0 ≤ r^9 := pow_nonneg hr.1 _
    have hv : 0 ≤ r^11*mu r*‖deriv g r‖^2+eta*r^9*mu r*‖g r‖^2 := by positivity
    have ht : ‖(r : ℂ)^11*(A r : ℂ)*star (deriv g r)*f r‖ ≤
        C*(r^11*mu r)*(‖f r‖^2+‖deriv g r‖^2) := by
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1,norm_star]
      have hab := mul_le_mul_of_nonneg_left (hAbound r hr) hr11
      have hcross : ‖deriv g r‖*‖f r‖ ≤ ‖f r‖^2+‖deriv g r‖^2 := by
        nlinarith [sq_nonneg (‖f r‖-‖deriv g r‖),sq_nonneg ‖f r‖,sq_nonneg ‖deriv g r‖]
      calc
        _ = (r^11* |A r|)*(‖deriv g r‖*‖f r‖) := by ring
        _ ≤ (r^11*(C*mu r))*(‖f r‖^2+‖deriv g r‖^2) :=
          mul_le_mul hab hcross (by positivity) (by positivity)
        _ = _ := by ring
    have hn := norm_add_le (((r^11*mu r*‖deriv g r‖^2+eta*r^9*mu r*‖g r‖^2 : ℝ) : ℂ))
      ((r : ℂ)^11*(A r : ℂ)*star (deriv g r)*f r)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv] at hn
    change ‖H r‖ ≤ _ at hn
    dsimp only [e]
    nlinarith [hn,ht,mul_nonneg hC (mul_nonneg (mul_nonneg (mul_nonneg heta hr9) hmr) (sq_nonneg ‖g r‖)),
      mul_nonneg (mul_nonneg hr11 hmr) (sq_nonneg ‖f r‖)]
  have hI : ‖∫ r in (0 : ℝ)..R, H r‖ ≤ (1+C)*M := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hR
      (Eventually.of_forall (fun r hr => hpoint r ⟨hr.1.le,hr.2⟩))
      ((hec.const_mul (1+C)).intervalIntegrable 0 R)
    rw [intervalIntegral.integral_const_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
  have hself := spectralGaugeSecond_self_pairing R hR mu A hmu hA (eta : ℂ) (c : ℂ) lam f g hf hg hflux
  have hsplit : (∫ r in (0 : ℝ)..R, H r) =
      ((∫ r in (0 : ℝ)..R, r^11*mu r*‖deriv g r‖^2 : ℝ) : ℂ)+
      (eta : ℂ)*((∫ r in (0 : ℝ)..R, r^9*mu r*‖g r‖^2 : ℝ) : ℂ)+
      (∫ r in (0 : ℝ)..R, (r : ℂ)^11*(A r : ℂ)*star (deriv g r)*f r) := by
    dsimp only [H]
    simp_rw [show ∀ r : ℝ, eta*r^9*mu r*‖g r‖^2 = eta*(r^9*mu r*‖g r‖^2) by intro r; ring]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_ofReal,intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul]
    · push_cast
      rfl
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← hsplit] at hself
  calc
    _ ≤ ‖lam-(c : ℂ)‖*‖∫ r in (0 : ℝ)..R, (r : ℂ)^11*(mu r : ℂ)*star (g r)*f r‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (lam-(c : ℂ))
    _ = ‖(lam-(c : ℂ))*(∫ r in (0 : ℝ)..R, (r : ℂ)^11*(mu r : ℂ)*star (g r)*f r)‖ := (norm_mul _ _).symm
    _ ≤ (1+C)*M+L := by rw [hself]; exact (norm_sub_le _ _).trans (add_le_add hI hboundary)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformCrossBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform cross-pairing control for actual gauged eigenmodes with bounded
energy and boundary data. The transport constant is constructed from the profiles. -/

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


theorem radialMatchedGauge_uniform_cross_bound (R M L : ℝ) (hR : 0 < R)
    (lam : ℕ → ℂ) (ell : ℕ → ℕ) (f g : ℕ → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsRadialLogGaugeEigenpair (s i+radialInnerShootingThreshold)
      (radialMatchedEvenProfile (s i) (z i))
      (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (henergy : ∀ᶠ i in atTop, (∫ r in (0 : ℝ)..R,
      r^11*radialMatchedMassFunction (s i) (z i) r*(‖f i r‖^2+‖deriv (g i) r‖^2)+
      ((ell i : ℝ)*(ell i+10))*r^9*radialMatchedMassFunction (s i) (z i) r*‖g i r‖^2) ≤ M)
    (hboundary : ∀ᶠ i in atTop, ‖star (g i R)*spectralGaugeSecondFlux
      (radialMatchedMassFunction (s i) (z i)) (radialMatchedTransportFunction (s i) (z i)) (f i) (g i) R‖ ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, |(lam i).im| *
      ‖∫ r in (0 : ℝ)..R, (r : ℂ)^11*(radialMatchedMassFunction (s i) (z i) r : ℂ)*star (g i r)*f i r‖ ≤ K := by
  obtain ⟨C,hC,hA⟩ := radialMatched_uniform_transport_bound s hs z z₀ hz hX hm R hR.le
  refine ⟨max 0 ((1+C)*M+L),le_max_left _ _,?_⟩
  filter_upwards [hA,henergy,hboundary] with i hi hei hbi
  apply le_trans _ (le_max_right _ _)
  apply spectralGaugeSecond_cross_bound R C M L hR.le hC _ _
    (radialMatchedMassFunction_continuous (s i) (z i) (hX i) (hm i))
    (radialMatchedTransportFunction_continuous (s i) (z i) (hX i) (hm i))
    ((ell i : ℝ)*(ell i+10)) (6-2*radialShootingA (s i)) (by positivity)
    (lam i) (f i) (g i) (hf i) (hg i)
    (fun r hr => (hi r hr).1.le) (fun r hr => (hi r hr).2) _ hei hbi
  intro r hr
  exact (radialMatchedGauge_flux (s i) (z i) (hX i) (hm i) _ (lam i) (f i) (g i)
    (hf i) (hg i) (he i) r hr.1).2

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellPositiveForm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The defocusing coefficient matrix remains nonnegative after the two
Liouville phase changes. This is the interior sign used for high angular modes. -/

namespace DefocusingNLS

theorem spectralDiagonalCoefficient_real (m : ℕ) (q : ℂ) :
    spectralDiagonalCoefficient m q = (((m : ℝ)+1)*‖q‖^(2*m) : ℝ) := by
  calc
    _ = ((m+1 : ℕ) : ℂ)*(q*star q)^m := by
      rw [spectralDiagonalCoefficient,mul_pow]
      ring
    _ = ((m+1 : ℕ) : ℂ)*((‖q‖ : ℂ)^2)^m := by
      rw [Complex.star_def,Complex.mul_conj']
    _ = _ := by push_cast; rw [← pow_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForcedFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Hermitian cancellation of the two forcing terms in the physical
Liouville flux identity. -/

namespace DefocusingNLS

theorem spectralScalarForcedFlux_hasDerivAt (q : ℝ → ℂ × ℂ) (V F : ℂ) (r : ℝ)
    (hq : HasDerivAt q (spectralScalarField V (q r)+(0,F)) r) :
    HasDerivAt (fun t => spectralScalarFlux (q t))
      (-V.im*Complex.normSq (q r).1+(star (q r).1*F).im) r := by
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h1.star.mul h2)
  simp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
    spectralScalarField,Prod.fst_add,Prod.snd_add,add_zero] at hd
  apply hd.congr_deriv
  change (star (q r).2*(q r).2+star (q r).1*(-V*(q r).1+F)).im = _
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem spectralLiouville_phase_star (h r : ℝ) (hr : 0 < r) :
    star (homogeneousSpectralLocalizationFactor h r/homogeneousSpectralLocalizationFactor (-h) r) =
      homogeneousSpectralLocalizationFactor (-h) r/homogeneousSpectralLocalizationFactor h r := by
  rw [Complex.star_def,← Complex.inv_eq_conj (homogeneousSpectralLocalization_phase_norm h r hr)]
  exact inv_div _ _

theorem spectralShellForcing_flux_zero (m : ℕ) (Q : ℂ) (r : ℝ) (hr : 0 < r)
    (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    (star u.1.1*spectralShellPlusForcing m Q r u).im+
      (star u.2.1*spectralShellMinusForcing m Q r u).im = 0 := by
  let C := spectralCrossCoefficient m Q*(homogeneousSpectralLocalizationFactor 1 r/
      homogeneousSpectralLocalizationFactor (-1) r)
  have hC : star (spectralCrossCoefficient m Q)*
      (homogeneousSpectralLocalizationFactor (-1) r/homogeneousSpectralLocalizationFactor 1 r) = star C := by
    simp only [C,star_mul,spectralLiouville_phase_star 1 r hr]
    ring
  rw [spectralShellPlusForcing,spectralShellMinusForcing,hC,spectralDiagonalCoefficient_real]
  change (star u.1.1*(((((m : ℝ)+1)*‖Q‖^(2*m) : ℝ) : ℂ)*u.1.1+C*u.2.1)).im+
    (star u.2.1*(star (((((m : ℝ)+1)*‖Q‖^(2*m) : ℝ) : ℂ))*u.2.1+star C*u.1.1)).im = 0
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem spectralPhysicalLiouvillePair_flux_hasDerivAt
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (r : ℝ) (hr : 0 < r) :
    let q := spectralPhysicalLiouvillePair f g
    HasDerivAt (fun t => spectralScalarFlux (q t).1+spectralScalarFlux (q t).2)
      ((a+lam.re-3)*(Complex.normSq (q r).2.1-Complex.normSq (q r).1.1)) r := by
  intro q
  obtain ⟨hp,hm⟩ := spectralPhysicalLiouvillePair_equation a b eta m Q lam f g hf hg he r hr
  have hd := (spectralScalarForcedFlux_hasDerivAt _ _ _ r hp).add
    (spectralScalarForcedFlux_hasDerivAt _ _ _ r hm)
  apply hd.congr_deriv
  have hc := spectralShellForcing_flux_zero m (Q r) r hr (q r)
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,zero_mul,one_mul,zero_add] at *
  linarith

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

theorem spectralLiouvilleSlope_shell_bound (h R B r : ℝ)
    (hh : |h| ≤ 1) (hR : 0 < R) (hRr : R ≤ r) (hrB : r ≤ B) :
    ‖homogeneousSpectralLocalizationSlope h r‖ ≤ 11/(2*R)+B/4 := by
  have hr : 0 < r := hR.trans_le hRr
  have he := norm_add_le (11/(2*(r : ℂ))) ((h : ℂ)*Complex.I*(r : ℂ)/4)
  change ‖homogeneousSpectralLocalizationSlope h r‖ ≤ _ at he
  have hn : ‖(11/(2*(r : ℂ)) : ℂ)‖ = 11/(2*r) := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    norm_num
  have hn' : ‖((h : ℂ)*Complex.I*(r : ℂ)/4 : ℂ)‖ = |h| *r/4 := by
    rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    norm_num
  rw [hn,hn'] at he
  apply he.trans
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (mul_le_mul_of_nonneg_right hh hr.le).trans (by simpa only [one_mul] using hrB)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalFluxIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact flux identity extends across the regular origin. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

private theorem transformed_flux (A S u v : ℂ) :
    (star (A*u)*(A*(v+S*u))).im =
      ‖A‖^2*((star u*v).im+S.im*‖u‖^2) := by
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem spectralLiouville_flux_formula (h r : ℝ) (hr : 0 < r) (u v : ℂ) :
    spectralScalarFlux
      (homogeneousSpectralLocalizationFactor h r*u,
        homogeneousSpectralLocalizationFactor h r*(v+homogeneousSpectralLocalizationSlope h r*u)) =
      r^11*(star u*v).im+h*r^12/4*‖u‖^2 := by
  have hS : (homogeneousSpectralLocalizationSlope h r).im = h*r/4 := by
    have hc : (11/(2*(r : ℂ)) : ℂ) = ((11/(2*r) : ℝ) : ℂ) := by push_cast; rfl
    rw [homogeneousSpectralLocalizationSlope,hc]
    norm_num [Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_im]
  rw [spectralScalarFlux,transformed_flux,spectralLiouvilleFactor_norm_sq h r hr,hS]
  ring

theorem spectralPhysicalFlux_eq (f g : ℝ → ℂ) (r : ℝ) (hr : 0 < r) :
    spectralPhysicalFlux f g r =
      spectralScalarFlux (spectralPhysicalLiouvillePair f g r).1+
        spectralScalarFlux (spectralPhysicalLiouvillePair f g r).2 := by
  dsimp only [spectralPhysicalLiouvillePair,homogeneousSpectralLocalizationState]
  rw [spectralLiouville_flux_formula 1 r hr,spectralLiouville_flux_formula (-1) r hr]
  dsimp only [spectralPhysicalFlux]
  ring

theorem spectralPhysicalFlux_continuous (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) : Continuous (spectralPhysicalFlux f g) := by
  have hdf := hf.continuous_deriv (by norm_num)
  have hdg := hg.continuous_deriv (by norm_num)
  unfold spectralPhysicalFlux
  fun_prop

theorem spectralPhysicalFlux_hasDerivAt
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralPhysicalFlux f g)
      ((a+lam.re-3)*(r^11*(‖g r‖^2-‖f r‖^2))) r := by
  have hd := spectralPhysicalLiouvillePair_flux_hasDerivAt a b eta m Q lam f g hf hg he r hr
  have heq : spectralPhysicalFlux f g =ᶠ[𝓝 r]
      (fun t => spectralScalarFlux (spectralPhysicalLiouvillePair f g t).1+
        spectralScalarFlux (spectralPhysicalLiouvillePair f g t).2) := by
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact spectralPhysicalFlux_eq f g t ht
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  simp only [← Complex.sq_norm,spectralPhysicalLiouvillePair,homogeneousSpectralLocalizationState,
    norm_mul,mul_pow,spectralLiouvilleFactor_norm_sq 1 r hr,spectralLiouvilleFactor_norm_sq (-1) r hr]
  ring

theorem spectralPhysicalLiouvillePair_flux_integral
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (R : ℝ) (hR : 0 < R) :
    spectralScalarFlux (spectralPhysicalLiouvillePair f g R).1+
      spectralScalarFlux (spectralPhysicalLiouvillePair f g R).2 =
      (a+lam.re-3)*(∫ r in (0 : ℝ)..R, r^11*(‖g r‖^2-‖f r‖^2)) := by
  have hs : Continuous (fun r : ℝ => (a+lam.re-3)*(r^11*(‖g r‖^2-‖f r‖^2))) := by
    have hfc := hf.continuous
    have hgc := hg.continuous
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    (spectralPhysicalFlux_continuous f g hf hg).continuousOn
    (fun r hr => spectralPhysicalFlux_hasDerivAt a b eta m Q lam f g hf hg he r hr.1)
    (hs.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_const_mul] at hi
  rw [← spectralPhysicalFlux_eq f g R hR]
  simpa only [spectralPhysicalFlux,zero_pow (by norm_num : 11 ≠ 0),zero_pow (by norm_num : 12 ≠ 0),
    zero_mul,zero_div,add_zero,sub_zero] using hi.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeFluxIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical flux integral is exactly the imaginary gauge cross pairing. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralCircular_norm_difference (Q f g : ℂ) :
    ‖star Q*(f-Complex.I*g)‖^2-‖Q*(f+Complex.I*g)‖^2 =
      -4*‖Q‖^2*(star g*f).im := by
  rw [norm_mul,norm_mul,norm_star,mul_pow,mul_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem spectralPhysicalLiouvillePair_gauge_flux_integral
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (F G f g : ℝ → ℂ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam F G)
    (hQ : Continuous Q) (hf : Continuous f) (hg : Continuous g)
    (hpair : ∀ r, F r = Q r*(f r+Complex.I*g r) ∧ G r = star (Q r)*(f r-Complex.I*g r))
    (R : ℝ) (hR : 0 < R) :
    spectralScalarFlux (spectralPhysicalLiouvillePair F G R).1+
      spectralScalarFlux (spectralPhysicalLiouvillePair F G R).2 =
      (-4*(a+lam.re-3))*(∫ r in (0 : ℝ)..R,
        (r : ℂ)^11*((‖Q r‖^2 : ℝ) : ℂ)*star (g r)*f r).im := by
  rw [spectralPhysicalLiouvillePair_flux_integral a b eta m Q lam F G hF hG he R hR]
  let C := fun r : ℝ => (r : ℂ)^11*((‖Q r‖^2 : ℝ) : ℂ)*star (g r)*f r
  have hCc : Continuous C := by dsimp only [C]; fun_prop
  have hpoint r : r^11*(‖G r‖^2-‖F r‖^2) = -4*(C r).im := by
    rw [(hpair r).1,(hpair r).2,spectralCircular_norm_difference]
    have hi : (C r).im = r^11*‖Q r‖^2*(star (g r)*f r).im := by
      dsimp only [C]
      rw [mul_assoc,mul_assoc,← Complex.ofReal_pow]
      simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,add_zero]
      ring
    rw [hi]
    ring
  simp_rw [hpoint]
  have hIm : (∫ r in (0 : ℝ)..R, (C r).im) = (∫ r in (0 : ℝ)..R, C r).im :=
    Complex.imCLM.intervalIntegral_comp_comm (hCc.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_const_mul,hIm]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCrossFluxLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure-free cross bound makes the total flux negligible on
the square-root frequency scale. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralCross_sqrt_frequency_limit (omega : ℕ → ℝ) (cross : ℕ → ℂ) (K : ℝ)
    (hw : Tendsto omega atTop atTop)
    (hcross : ∀ᶠ n in atTop, omega n*‖cross n‖ ≤ K) :
    Tendsto (fun n => Real.sqrt (omega n)*‖cross n‖) atTop (𝓝 0) := by
  have hnu := Real.tendsto_sqrt_atTop.comp hw
  have hzero : Tendsto (fun n => K/Real.sqrt (omega n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp hnu).const_mul K
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) _ hzero
  filter_upwards [hcross,hw.eventually (eventually_gt_atTop 0)] with n hn hwn
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hwn)).mpr
  calc
    _ = (Real.sqrt (omega n))^2*‖cross n‖ := by ring
    _ = omega n*‖cross n‖ := by rw [Real.sq_sqrt hwn.le]
    _ ≤ K := hn

theorem spectralCross_total_flux_limit (omega gamma flux : ℕ → ℝ) (cross : ℕ → ℂ) (K G : ℝ)
    (hG : 0 ≤ G) (hw : Tendsto omega atTop atTop)
    (hcross : ∀ᶠ n in atTop, omega n*‖cross n‖ ≤ K)
    (hgamma : ∀ᶠ n in atTop, |gamma n| ≤ G)
    (hflux : ∀ n, flux n = -4*gamma n*(cross n).im) :
    Tendsto (fun n => Real.sqrt (omega n)*flux n) atTop (𝓝 0) := by
  have hc := spectralCross_sqrt_frequency_limit omega cross K hw hcross
  have hb : ∀ᶠ n in atTop, ‖Real.sqrt (omega n)*flux n‖ ≤ (4*G)*(Real.sqrt (omega n)*‖cross n‖) := by
    filter_upwards [hgamma] with n hn
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),hflux n,abs_mul,abs_mul]
    norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hi := Complex.abs_im_le_norm (cross n)
    calc
      _ ≤ Real.sqrt (omega n)*(4*G*‖cross n‖) := by gcongr
      _ = _ := by ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) hb (by simpa using hc.const_mul (4*G))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCrossFluxLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual physical total flux vanishes on the square-root frequency
scale once the normalized gauge energy and boundary pairing are bounded. -/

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



theorem radialMatched_sqrt_flux_limit (R M L : ℝ) (hR : 0 < R)
    (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (F G f g : ℕ → ℝ → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hG : ∀ i, ContDiff ℝ 2 (G i))
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (F i) (G i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r)) = (F i r,G i r))
    (henergy : ∀ᶠ i in atTop, (∫ r in (0 : ℝ)..R,
      r^11*radialMatchedMassFunction (s i) (z i) r*(‖f i r‖^2+‖deriv (g i) r‖^2)+
      ((ell i : ℝ)*(ell i+10))*r^9*radialMatchedMassFunction (s i) (z i) r*‖g i r‖^2) ≤ M)
    (hboundary : ∀ᶠ i in atTop, ‖star (g i R)*spectralGaugeSecondFlux
      (radialMatchedMassFunction (s i) (z i)) (radialMatchedTransportFunction (s i) (z i)) (f i) (g i) R‖ ≤ L) :
    Tendsto (fun i => Real.sqrt (lam i).im*
      (spectralScalarFlux (spectralPhysicalLiouvillePair (F i) (G i) R).1+
        spectralScalarFlux (spectralPhysicalLiouvillePair (F i) (G i) R).2)) atTop (𝓝 0) := by
  have heg i := radialMatchedGauge_equation (s i) (z i) (hX i) (hm i) _ (lam i)
    (F i) (G i) (f i) (g i) (hf i) (hg i) (hpair i) (he i)
  obtain ⟨K,hK,hcross⟩ := radialMatchedGauge_uniform_cross_bound s hs z z₀ hz hX hm
    R M L hR lam ell f g hf hg heg henergy hboundary
  let cross := fun i => ∫ r in (0 : ℝ)..R, (r : ℂ)^11*
    (radialMatchedMassFunction (s i) (z i) r : ℂ)*star (g i r)*f i r
  apply spectralCross_total_flux_limit (fun i => (lam i).im)
    (fun i => radialShootingA (s i)+(lam i).re-3) _ cross K 8 (by norm_num) hw
  · filter_upwards [hcross] with i hi
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans hi
  · apply Eventually.of_forall
    intro i
    have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
    exact abs_le.mpr ⟨by linarith [hhalf i],by linarith [hupper i]⟩
  · intro i
    have he' : IsHarmonicRadialEigenpair (radialShootingA (s i))
        (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
        (radialMatchedEvenProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ)
        (lam i) (F i) (G i) := by
      intro r hr
      simpa only [radialMatchedEvenProfile_nonneg (s i) (z i) r hr.le] using he i r hr
    have hi := spectralPhysicalLiouvillePair_gauge_flux_integral _ _ _ _ _ (lam i)
      (F i) (G i) (f i) (g i) (hF i) (hG i) he'
      (radialMatchedEvenProfile_contDiff (s i) (z i) (hX i) (hm i)).continuous
      (hf i).continuous (hg i).continuous
      (fun r => ⟨(congrArg Prod.fst (hpair i r)).symm,(congrArg Prod.snd (hpair i r)).symm⟩) R hR
    have hcrossEq : (∫ r in (0 : ℝ)..R, (r : ℂ)^11*
        ((‖radialMatchedEvenProfile (s i) (z i) r‖^2 : ℝ) : ℂ)*star (g i r)*f i r) = cross i := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hR.le] at hr
      dsimp only
      rw [radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1]
      rfl
    rw [hcrossEq] at hi
    exact hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialStationaryDerivativeBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regular-origin flux formula bounds the profile derivative directly
by its source, uniformly in the large odd power. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialStationary_derivative_bound (m : ℕ) (a b R S : ℝ) (_hS : 0 ≤ S)
    (Q : ℝ → ℂ) (hQ : ContDiff ℝ 2 Q)
    (he : ∀ r ∈ Ioo 0 R, deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
      Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=oddPowerNonlinearity m (Q r))
    (hsource : ∀ r ∈ Icc 0 R, ‖radialComplexSource m a b (Q r)‖ ≤ S)
    (r : ℝ) (hr : r ∈ Ioc 0 R) : ‖deriv Q r‖ ≤ S*r/12 := by
  have hflux := radialComplexFlux_integral m a b r hr.1 Q hQ.continuous.continuousOn
    (hQ.continuous_deriv (by norm_num)).continuousOn
    (fun t _ => (hQ.deriv' (n := 1)).differentiable (by norm_num) t)
    (fun t ht => he t ⟨ht.1,ht.2.trans_le hr.2⟩)
  have hexp (t : ℝ) : ‖Complex.exp (Complex.I*(t^2/4 : ℝ))‖ = 1 := by
    simp only [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero]
  have hn : ‖radialComplexFlux Q r‖ = r^11*‖deriv Q r‖ := by
    simp only [radialComplexFlux,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr.1,hexp,mul_one]
  have hi : ‖∫ t in (0 : ℝ)..r, (t : ℂ)^11*Complex.exp (Complex.I*(t^2/4 : ℝ))*
      radialComplexSource m a b (Q t)‖ ≤ ∫ t in (0 : ℝ)..r, S*t^11 := by
    apply intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hr.1.le
    · apply Filter.Eventually.of_forall
      intro t ht
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ht.1.le,hexp,mul_one]
      exact (mul_le_mul_of_nonneg_left (hsource t ⟨ht.1.le,ht.2.trans hr.2⟩)
        (pow_nonneg ht.1.le _)).trans_eq (mul_comm _ _)
    · exact (continuous_const.mul (continuous_id.pow 11)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_const_mul,integral_pow] at hi
  norm_num only [Nat.reduceAdd,zero_pow (by norm_num : 12 ≠ 0),sub_zero] at hi
  rw [← hflux,hn] at hi
  apply (mul_le_mul_iff_right₀ (pow_pos hr.1 11)).mp
  calc
    _ = r^11*‖deriv Q r‖ := by ring
    _ ≤ S*(r^12/12) := hi
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformDerivativeBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform first-derivative bounds on a fixed ball follow from the
regular-origin stationary flux and the already proved pressure bound. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm


theorem radialMatched_uniform_derivative_bound (R : ℝ) (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ r ∈ Ioc 0 R,
      ‖deriv (radialMatchedEvenProfile (s i) (z i)) r‖ ≤ D := by
  obtain ⟨c,M,hc,hM,_,hbound⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  let S := 3*Real.sqrt M
  let D := S*R/12
  have hS : 0 ≤ S := by dsimp only [S] <;> positivity
  have hD : 0 ≤ D := by dsimp only [D] <;> positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [hbound,hs.tendsto_atTop.eventually radialMatched_global_pressure_bound] with i hi hp
  let Q := radialMatchedEvenProfile (s i) (z i)
  have hQ : ContDiff ℝ 2 Q := (radialMatchedEvenProfile_contDiff (s i) (z i) (hX i) (hm i)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hQbound r (hr : r ∈ Icc 0 R) : ‖Q r‖ ≤ Real.sqrt M := by
    apply (Real.le_sqrt (norm_nonneg _) hM).mpr
    have hb := (hi r hr).2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hb
    simpa only [Q,radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1] using hb
  have hsource r (hr : r ∈ Icc 0 R) :
      ‖radialComplexSource (s i+radialInnerShootingThreshold) (radialShootingA (s i))
        (radialShootingB (profileMatchingParameter (z i))) (Q r)‖ ≤ S := by
    have hP : ‖Q r‖^(2*(s i+radialInnerShootingThreshold)) ≤ 1 := by
      simpa only [Q,radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1] using hp (z i) r hr.1
    have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
    have hb := (radialShooting_geometry (profileMatchingParameter (z i))).1
    have hcoef : ‖((radialShootingB (profileMatchingParameter (z i)) : ℂ)+
        Complex.I*(radialShootingA (s i) : ℂ))‖ ≤ 2 := by
      have hn := norm_add_le (radialShootingB (profileMatchingParameter (z i)) : ℂ)
        (Complex.I*(radialShootingA (s i) : ℂ))
      simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at hn
      rw [abs_of_pos ha.1,abs_of_nonneg (by linarith [hb.1])] at hn
      linarith [ha.2,hb.2]
    have hN : ‖oddPowerNonlinearity (s i+radialInnerShootingThreshold) (Q r)‖ ≤ ‖Q r‖ := by
      rw [oddPowerNonlinearity_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_left (norm_nonneg _) hP
    have hs := norm_sub_le (oddPowerNonlinearity (s i+radialInnerShootingThreshold) (Q r))
      ((((radialShootingB (profileMatchingParameter (z i)) : ℂ)+Complex.I*(radialShootingA (s i) : ℂ)))*(Q r))
    change ‖radialComplexSource _ _ _ (Q r)‖ ≤ _ at hs
    rw [norm_mul] at hs
    have hp' := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (Q r))
    dsimp only [S]
    linarith [hQbound r hr]
  have he r (hr : r ∈ Ioo 0 R) := radialMatchedProfile_stationary (s i) (z i) (hX i) (hm i) r hr.1
  have heq r (hr : r ∈ Ioo 0 R) :
      deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
        Complex.I*((r/2 : ℝ)*deriv Q r+(radialShootingA (s i) : ℂ)*Q r)+
        (radialShootingB (profileMatchingParameter (z i)) : ℂ)*Q r=
        oddPowerNonlinearity (s i+radialInnerShootingThreshold) (Q r) := by
    have heven := radialMatchedEvenProfile_eventuallyEq (s i) (z i) r hr.1
    simpa only [← heven.eq_of_nhds,← heven.deriv_eq,← heven.deriv.deriv_eq] using he r hr
  intro r hr
  have hd := radialStationary_derivative_bound _ _ _ R S hS Q hQ heq hsource r hr
  exact hd.trans (by dsimp only [D]; gcongr; exact hr.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeCoordinateEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact value energy and two-sided derivative estimates for the actual
physical/gauge coordinate map. -/

namespace DefocusingNLS

theorem spectralCoordinateEnergy_nonneg (x : ℂ × ℂ) : 0 ≤ spectralCoordinateEnergy x := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem spectralGaugeColumns_apply (Q : ℂ) (x : ℂ × ℂ) :
    spectralGaugeColumns Q x = (Q*(x.1+Complex.I*x.2),star Q*(x.1-Complex.I*x.2)) := by
  apply Prod.ext <;> simp [spectralGaugeColumns,spectralTwoColumns] <;> ring

theorem spectralGaugeColumns_energy (Q : ℂ) (x : ℂ × ℂ) :
    spectralCoordinateEnergy (spectralGaugeColumns Q x) = 2*‖Q‖^2*spectralCoordinateEnergy x := by
  rw [spectralGaugeColumns_apply]
  simp only [spectralCoordinateEnergy,norm_mul,norm_star,mul_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

private theorem norm_add_sq (x y : ℂ) : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem spectralCoordinateEnergy_add_le (x y : ℂ × ℂ) :
    spectralCoordinateEnergy (x+y) ≤ 2*spectralCoordinateEnergy x+2*spectralCoordinateEnergy y := by
  have h1 := norm_add_sq x.1 y.1
  have h2 := norm_add_sq x.2 y.2
  dsimp only [spectralCoordinateEnergy,Prod.fst_add,Prod.snd_add]
  linarith

theorem spectralCoordinateEnergy_sub_le (x y : ℂ × ℂ) :
    spectralCoordinateEnergy (x-y) ≤ 2*spectralCoordinateEnergy x+2*spectralCoordinateEnergy y := by
  have h := spectralCoordinateEnergy_add_le x (-y)
  simpa only [sub_eq_add_neg,spectralCoordinateEnergy,Prod.fst_neg,Prod.snd_neg,norm_neg] using h

theorem spectralGaugeColumns_derivative_upper (Q dQ : ℂ) (x dx : ℂ × ℂ) :
    spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x) ≤
      4*‖Q‖^2*spectralCoordinateEnergy dx+4*‖dQ‖^2*spectralCoordinateEnergy x := by
  have h := spectralCoordinateEnergy_add_le (spectralGaugeColumns Q dx) (spectralGaugeColumns dQ x)
  rw [spectralGaugeColumns_energy,spectralGaugeColumns_energy] at h
  nlinarith only [h]

theorem spectralGaugeColumns_derivative_lower (Q dQ : ℂ) (x dx : ℂ × ℂ) :
    ‖Q‖^2*spectralCoordinateEnergy dx ≤
      spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)+
        2*‖dQ‖^2*spectralCoordinateEnergy x := by
  have h := spectralCoordinateEnergy_sub_le
    (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x) (spectralGaugeColumns dQ x)
  rw [add_sub_cancel_right,spectralGaugeColumns_energy,spectralGaugeColumns_energy] at h
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeEnergyComparison
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-ball norm comparison needs only a positive profile mass and
the uniform profile derivative bound. The angular term is included. -/

namespace DefocusingNLS

theorem spectralGauge_energy_comparison (Q dQ : ℂ) (x dx : ℂ × ℂ) (c D tau : ℝ)
    (hc : 0 < c) (hm : c ≤ ‖Q‖^2) (hdQ : ‖dQ‖ ≤ D) (htau : 0 ≤ tau) :
    let X := (1+tau)*spectralCoordinateEnergy x+spectralCoordinateEnergy dx
    let V := (1+tau)*spectralCoordinateEnergy (spectralGaugeColumns Q x)+
      spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)
    V ≤ (4+4*D^2/c)*(‖Q‖^2*X) ∧ ‖Q‖^2*X ≤ (1+D^2/c)*V := by
  intro X V
  let K := D^2/c
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  have hd : ‖dQ‖^2 ≤ D^2 := pow_le_pow_left₀ (norm_nonneg _) hdQ 2
  have hmu : 0 ≤ ‖Q‖^2 := sq_nonneg _
  have hKm : D^2 ≤ K*‖Q‖^2 := by
    calc
      _ = K*c := by dsimp only [K]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hK
  have hx := spectralCoordinateEnergy_nonneg x
  have hdx := spectralCoordinateEnergy_nonneg dx
  have hvx := spectralCoordinateEnergy_nonneg (spectralGaugeColumns Q x)
  have hvd := spectralCoordinateEnergy_nonneg (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)
  have hv := spectralGaugeColumns_energy Q x
  have hupper := spectralGaugeColumns_derivative_upper Q dQ x dx
  have hlower := spectralGaugeColumns_derivative_lower Q dQ x dx
  have hEx : spectralCoordinateEnergy x ≤ X := by dsimp only [X] <;> nlinarith
  have hprod : ‖dQ‖^2*spectralCoordinateEnergy x ≤ K*‖Q‖^2*X :=
    mul_le_mul (hd.trans hKm) hEx hx (mul_nonneg hK hmu)
  constructor
  · have hcoeff : 4+4*D^2/c = 4+4*K := by dsimp only [K] <;> ring
    rw [hcoeff]
    have hp : 0 ≤ ‖Q‖^2*((1+tau)*spectralCoordinateEnergy x) := by positivity
    calc
      V ≤ 2*‖Q‖^2*((1+tau)*spectralCoordinateEnergy x)+
          4*‖Q‖^2*spectralCoordinateEnergy dx+4*‖dQ‖^2*spectralCoordinateEnergy x := by
        dsimp only [V]
        rw [hv]
        nlinarith only [hupper]
      _ ≤ 4*(‖Q‖^2*X)+4*‖dQ‖^2*spectralCoordinateEnergy x := by
        dsimp only [X]
        nlinarith only [hp]
      _ ≤ (4+4*K)*(‖Q‖^2*X) := by nlinarith only [hprod]
  · change ‖Q‖^2*X ≤ (1+K)*V
    have hprod' := mul_le_mul_of_nonneg_right (hd.trans hKm) hx
    have hsmall : ‖Q‖^2*spectralCoordinateEnergy dx ≤
        spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)+
          K*spectralCoordinateEnergy (spectralGaugeColumns Q x) := by
      rw [hv]
      nlinarith only [hlower,hprod']
    have hterm : 0 ≤ K*(tau*spectralCoordinateEnergy (spectralGaugeColumns Q x)) := by positivity
    have hterm' : 0 ≤ K*spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x) :=
      mul_nonneg hK hvd
    have hweight : 0 ≤ (1+tau)*spectralCoordinateEnergy (spectralGaugeColumns Q x) := by positivity
    calc
      ‖Q‖^2*X = (1+tau)/2*spectralCoordinateEnergy (spectralGaugeColumns Q x)+
          ‖Q‖^2*spectralCoordinateEnergy dx := by rw [hv]; dsimp only [X] <;> ring
      _ ≤ (1+tau)/2*spectralCoordinateEnergy (spectralGaugeColumns Q x)+
          spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)+
          K*spectralCoordinateEnergy (spectralGaugeColumns Q x) := by linarith only [hsmall]
      _ ≤ (1+K)*V := by
        dsimp only [V]
        nlinarith only [hterm,hterm',hweight]

theorem spectralGauge_weighted_energy_le (Q dQ : ℂ) (x dx : ℂ × ℂ) (c D w v : ℝ)
    (hc : 0 < c) (hm : c ≤ ‖Q‖^2) (hdQ : ‖dQ‖ ≤ D) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    w*‖Q‖^2*(spectralCoordinateEnergy x+spectralCoordinateEnergy dx)+
        v*‖Q‖^2*spectralCoordinateEnergy x ≤
      (1+D^2/c)*(w*(spectralCoordinateEnergy (spectralGaugeColumns Q x)+
        spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x))+
        v*spectralCoordinateEnergy (spectralGaugeColumns Q x)) := by
  have hbase := (spectralGauge_energy_comparison Q dQ x dx c D 0 hc hm hdQ le_rfl).2
  simp only [add_zero,one_mul] at hbase
  have hvalue : ‖Q‖^2*spectralCoordinateEnergy x ≤
      (1+D^2/c)*spectralCoordinateEnergy (spectralGaugeColumns Q x) := by
    rw [spectralGaugeColumns_energy]
    have hp : 0 ≤ ‖Q‖^2*spectralCoordinateEnergy x :=
      mul_nonneg (sq_nonneg _) (spectralCoordinateEnergy_nonneg _)
    have hk : 0 ≤ D^2/c := by positivity
    nlinarith [mul_nonneg hk hp]
  have h1 := mul_le_mul_of_nonneg_left hbase hw
  have h2 := mul_le_mul_of_nonneg_left hvalue hv
  nlinarith only [h1,h2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeJetIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical-to-gauge value identity differentiates to the same column map. -/

namespace DefocusingNLS

theorem spectralGauge_jet_identity (Q f g F G : ℝ → ℂ) (r : ℝ)
    (hQ : DifferentiableAt ℝ Q r) (hf : DifferentiableAt ℝ f r)
    (hg : DifferentiableAt ℝ g r)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t)) :
    spectralGaugeColumns (Q r) (f r,g r)=(F r,G r) ∧
      spectralGaugeColumns (Q r) (deriv f r,deriv g r)+
        spectralGaugeColumns (deriv Q r) (f r,g r)=(deriv F r,deriv G r) := by
  have hF : (fun t => Q t*(f t+Complex.I*g t))=F :=
    funext (fun t => congrArg Prod.fst (hp t))
  have hG : (fun t => star (Q t)*(f t-Complex.I*g t))=G :=
    funext (fun t => congrArg Prod.snd (hp t))
  have hdF := (hQ.hasDerivAt.mul (hf.hasDerivAt.add (hg.hasDerivAt.const_mul Complex.I))).deriv
  have hdG := (hQ.hasDerivAt.star.mul
    (hf.hasDerivAt.sub (hg.hasDerivAt.const_mul Complex.I))).deriv
  change deriv (fun t => Q t*(f t+Complex.I*g t)) r=
    deriv Q r*(f r+Complex.I*g r)+Q r*(deriv f r+Complex.I*deriv g r) at hdF
  change deriv (fun t => star (Q t)*(f t-Complex.I*g t)) r=
    star (deriv Q r)*(f r-Complex.I*g r)+star (Q r)*(deriv f r-Complex.I*deriv g r) at hdG
  rw [hF] at hdF
  rw [hG] at hdG
  constructor
  · rw [spectralGaugeColumns_apply]
    exact hp r
  · rw [spectralGaugeColumns_apply,spectralGaugeColumns_apply]
    apply Prod.ext
    · exact add_comm _ _ |>.trans hdF.symm
    · exact add_comm _ _ |>.trans hdG.symm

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialGaugeEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-ball physical normalization controls the full weighted gauge energy,
including the angular term and the regular origin. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadialEnergyDensity_eq (eta : ℝ) (f g : ℝ → ℂ) (r : ℝ) :
    spectralRadialEnergyDensity eta f g r = spectralPhysicalShellDensity f g r+
      eta*r^9*(‖f r‖^2+‖g r‖^2) := by
  dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy,spectralPhysicalShellDensity]
  ring

theorem spectralRadialEnergyDensity_continuous (eta : ℝ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Continuous (spectralRadialEnergyDensity eta f g) := by
  have hdf := hf.continuous_deriv (by norm_num)
  have hdg := hg.continuous_deriv (by norm_num)
  change Continuous (fun r : ℝ => r^11*((‖f r‖^2+‖g r‖^2)+
    (‖deriv f r‖^2+‖deriv g r‖^2))+eta*r^9*(‖f r‖^2+‖g r‖^2))
  fun_prop

theorem spectralRadialGaugeEnergy_pointwise (eta c D r : ℝ) (hc : 0 < c)
    (heta : 0 ≤ eta) (hr : 0 ≤ r) (Q f g F G : ℝ → ℂ)
    (hQ : DifferentiableAt ℝ Q r) (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hm : c ≤ ‖Q r‖^2) (hdQ : ‖deriv Q r‖ ≤ D) :
    ‖Q r‖^2*spectralRadialEnergyDensity eta f g r ≤
      (1+D^2/c)*spectralRadialEnergyDensity eta F G r := by
  obtain ⟨hv,hd⟩ := spectralGauge_jet_identity Q f g F G r hQ hf hg hp
  have h := spectralGauge_weighted_energy_le (Q r) (deriv Q r) (f r,g r)
    (deriv f r,deriv g r) c D (r^11) (eta*r^9) hc hm hdQ (by positivity) (by positivity)
  rw [hv,hd] at h
  dsimp only [spectralRadialEnergyDensity]
  nlinarith only [h]

theorem spectralRadialGaugeEnergy_integral (eta c D R : ℝ) (hc : 0 < c)
    (heta : 0 ≤ eta) (hR : 0 ≤ R) (Q f g F G : ℝ → ℂ)
    (hQ : ContDiff ℝ 2 Q) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hm : ∀ r ∈ Icc 0 R, c ≤ ‖Q r‖^2) (hdQ : ∀ r ∈ Ioc 0 R, ‖deriv Q r‖ ≤ D) :
    (∫ r in (0 : ℝ)..R, ‖Q r‖^2*spectralRadialEnergyDensity eta f g r) ≤
      (1+D^2/c)*(∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta F G r) := by
  have hleft := (hQ.continuous.norm.pow 2).mul (spectralRadialEnergyDensity_continuous eta f g hf hg)
  have hright := (spectralRadialEnergyDensity_continuous eta F G hF hG).const_mul (1+D^2/c)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hR (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _)
  intro r hr
  by_cases hz : r=0
  · simp [hz,spectralRadialEnergyDensity]
  · exact spectralRadialGaugeEnergy_pointwise eta c D r hc heta hr.1 Q f g F G
      (hQ.differentiable (by norm_num)).differentiableAt
      (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt hp (hm r hr)
      (hdQ r ⟨lt_of_le_of_ne hr.1 (Ne.symm hz),hr.2⟩)

theorem spectralGaugeCrossEnergy_le_full (eta r mu : ℝ) (heta : 0 ≤ eta)
    (hr : 0 ≤ r) (hmu : 0 ≤ mu) (f g : ℝ → ℂ) :
    r^11*mu*(‖f r‖^2+‖deriv g r‖^2)+eta*r^9*mu*‖g r‖^2 ≤
      mu*spectralRadialEnergyDensity eta f g r := by
  have h1 : 0 ≤ r^11*mu*‖g r‖^2 := by positivity
  have h2 : 0 ≤ r^11*mu*‖deriv f r‖^2 := by positivity
  have h3 : 0 ≤ eta*r^9*mu*‖f r‖^2 := by positivity
  dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy]
  nlinarith only [h1,h2,h3]

theorem spectralGaugeCrossEnergy_integral_le (eta R : ℝ) (heta : 0 ≤ eta) (hR : 0 ≤ R)
    (mu : ℝ → ℝ) (hmu : Continuous mu) (hm : ∀ r ∈ Icc 0 R, 0 ≤ mu r)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ r in (0 : ℝ)..R, r^11*mu r*(‖f r‖^2+‖deriv g r‖^2)+eta*r^9*mu r*‖g r‖^2) ≤
      ∫ r in (0 : ℝ)..R, mu r*spectralRadialEnergyDensity eta f g r := by
  have hdf := hf.continuous_deriv (by norm_num)
  have hdg := hg.continuous_deriv (by norm_num)
  have hl : Continuous (fun r : ℝ =>
      r^11*mu r*(‖f r‖^2+‖deriv g r‖^2)+eta*r^9*mu r*‖g r‖^2) := by fun_prop
  have hr := hmu.mul (spectralRadialEnergyDensity_continuous eta f g hf hg)
  exact intervalIntegral.integral_mono_on hR (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _)
    (fun r h => spectralGaugeCrossEnergy_le_full eta r (mu r) heta h.1 (hm r h) f g)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeBoundaryEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A pointwise Cauchy-energy bound controls the pressure-free boundary pairing. -/

namespace DefocusingNLS

theorem spectralGaugeSecondFlux_energy_bound (mu A : ℝ → ℝ) (f g : ℝ → ℂ)
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hm : 0 ≤ mu r) (hA : |A r| ≤ C*mu r) :
    ‖star (g r)*spectralGaugeSecondFlux mu A f g r‖ ≤
      r^11*(1+C)*mu r*(spectralCoordinateEnergy (f r,g r)+
        spectralCoordinateEnergy (deriv f r,deriv g r)) := by
  have hcross1 : ‖g r‖*‖deriv g r‖ ≤
      spectralCoordinateEnergy (f r,g r)+spectralCoordinateEnergy (deriv f r,deriv g r) := by
    dsimp only [spectralCoordinateEnergy]
    nlinarith [sq_nonneg (‖g r‖-‖deriv g r‖),sq_nonneg ‖f r‖,sq_nonneg ‖deriv f r‖]
  have hcross2 : ‖g r‖*‖f r‖ ≤
      spectralCoordinateEnergy (f r,g r)+spectralCoordinateEnergy (deriv f r,deriv g r) := by
    dsimp only [spectralCoordinateEnergy]
    nlinarith [sq_nonneg (‖g r‖-‖f r‖),sq_nonneg ‖deriv g r‖,sq_nonneg ‖deriv f r‖]
  have h := norm_add_le ((mu r : ℂ)*deriv g r) ((A r : ℂ)*f r)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm] at h
  have hb := mul_le_mul_of_nonneg_left h (norm_nonneg (g r))
  have ha := mul_le_mul_of_nonneg_left hA (mul_nonneg (norm_nonneg (g r)) (norm_nonneg (f r)))
  have h1 := mul_le_mul_of_nonneg_left hcross1 hm
  have h2 := mul_le_mul_of_nonneg_left hcross2 (mul_nonneg hC hm)
  have hsum : ‖g r‖*‖(mu r : ℂ)*deriv g r+(A r : ℂ)*f r‖ ≤
      (1+C)*mu r*(spectralCoordinateEnergy (f r,g r)+spectralCoordinateEnergy (deriv f r,deriv g r)) := by
    nlinarith only [hb,ha,h1,h2]
  have hh := mul_le_mul_of_nonneg_left hsum (pow_nonneg hr 11)
  simpa only [spectralGaugeSecondFlux,norm_mul,norm_star,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hr,mul_assoc,mul_left_comm] using hh

theorem spectralGaugeSecondFlux_physical_energy_bound (mu A : ℝ → ℝ)
    (Q f g F G : ℝ → ℂ) (r C c D : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hc : 0 < c)
    (hm : c ≤ ‖Q r‖^2) (hmass : mu r=‖Q r‖^2) (hA : |A r| ≤ C*mu r)
    (hQ : DifferentiableAt ℝ Q r) (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hdQ : ‖deriv Q r‖ ≤ D) :
    ‖star (g r)*spectralGaugeSecondFlux mu A f g r‖ ≤
      (1+C)*(1+D^2/c)*spectralPhysicalShellDensity F G r := by
  have hb := spectralGaugeSecondFlux_energy_bound mu A f g r C hr hC
    (by rw [hmass]; positivity) hA
  have he := spectralRadialGaugeEnergy_pointwise 0 c D r hc le_rfl hr Q f g F G
    hQ hf hg hp hm hdQ
  simp only [spectralRadialEnergyDensity_eq,zero_mul,add_zero] at he
  have hs := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1+C)
  rw [hmass] at hb
  dsimp only [spectralCoordinateEnergy,spectralPhysicalShellDensity] at hb hs ⊢
  nlinarith only [hb,hs]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformGaugeBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform physical Cauchy data give the boundary bound for the actual
pressure-free gauge equation. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatched_uniform_gauge_boundary (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (F G f g : ℕ → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r)) = (F i r,G i r))
    (hnorm : ∀ᶠ i in atTop, spectralPhysicalShellDensity (F i) (G i) R ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop,
      ‖star (g i R)*spectralGaugeSecondFlux
        (radialMatchedMassFunction (s i) (z i))
        (radialMatchedTransportFunction (s i) (z i)) (f i) (g i) R‖ ≤ L := by
  obtain ⟨c,_,hc,_,_,hb⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  obtain ⟨D,_,hd⟩ := radialMatched_uniform_derivative_bound s hs z z₀ hz hX hm R hR
  obtain ⟨C,hC,hA⟩ := radialMatched_uniform_transport_bound s hs z z₀ hz hX hm R hR.le
  let K := (1+C)*(1+D^2/c)
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  refine ⟨K*M,mul_nonneg hK hM,?_⟩
  filter_upwards [hb,hd,hA,hnorm] with i hi hdi hai hni
  have hmass : radialMatchedMassFunction (s i) (z i) R=
      ‖radialMatchedEvenProfile (s i) (z i) R‖^2 := by
    rw [radialMatchedEvenProfile_nonneg (s i) (z i) R hR.le]
    rfl
  have hQi := (radialMatchedEvenProfile_contDiff (s i) (z i) (hX i) (hm i)).differentiable
    (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hci : c ≤ ‖radialMatchedEvenProfile (s i) (z i) R‖^2 := by
    simpa only [radialMatchedEvenProfile_nonneg (s i) (z i) R hR.le] using (hi R ⟨hR.le,le_rfl⟩).1
  have hbound := spectralGaugeSecondFlux_physical_energy_bound
    (radialMatchedMassFunction (s i) (z i)) (radialMatchedTransportFunction (s i) (z i))
    (radialMatchedEvenProfile (s i) (z i)) (f i) (g i) (F i) (G i) R C c D hR.le hC hc
    hci hmass (hai R ⟨hR.le,le_rfl⟩).2 hQi.differentiableAt
    ((hf i).differentiable (by norm_num)).differentiableAt
    ((hg i).differentiable (by norm_num)).differentiableAt
    (hpair i) (hdi R ⟨hR,le_rfl⟩)
  exact hbound.trans (mul_le_mul_of_nonneg_left hni hK)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformGaugeEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Physical unit energy gives the uniform gauge energy needed for the
pressure-free cross pairing. Constants depend only on the fixed ball. -/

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

theorem radialMatched_uniform_gauge_energy (R : ℝ) (hR : 0 < R)
    (ell : ℕ → ℕ) (F G f g : ℕ → ℝ → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hG : ∀ i, ContDiff ℝ 2 (G i))
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r)) = (F i r,G i r))
    (hnorm : ∀ i, (∫ r in (0 : ℝ)..R,
      spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (F i) (G i) r) ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
      (∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
        spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (f i) (g i) r) ≤ K := by
  obtain ⟨c,M,hc,_,_,hb⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  obtain ⟨D,_,hd⟩ := radialMatched_uniform_derivative_bound s hs z z₀ hz hX hm R hR
  let K := 1+D^2/c
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,hd] with i hi hdi
  have hQi : ContDiff ℝ 2 (radialMatchedEvenProfile (s i) (z i)) :=
    (radialMatchedEvenProfile_contDiff _ _ (hX i) (hm i)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hbound := spectralRadialGaugeEnergy_integral ((ell i : ℝ)*(ell i+10)) c D R hc
    (by positivity) hR.le (radialMatchedEvenProfile (s i) (z i)) (f i) (g i) (F i) (G i)
    hQi (hf i) (hg i) (hF i) (hG i) (hpair i) (fun r hr => ?_) hdi
  · have heq : (∫ r in (0 : ℝ)..R, ‖radialMatchedEvenProfile (s i) (z i) r‖^2*
        spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (f i) (g i) r) =
        (∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
        spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (f i) (g i) r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hR.le] at hr
      dsimp only
      rw [radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1]
      rfl
    rw [heq] at hbound
    exact hbound.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm i) hK)
  · simpa only [radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1] using (hi r hr).1

theorem radialMatched_uniform_cross_energy (R : ℝ) (hR : 0 < R)
    (ell : ℕ → ℕ) (F G f g : ℕ → ℝ → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hG : ∀ i, ContDiff ℝ 2 (G i))
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r)) = (F i r,G i r))
    (hnorm : ∀ i, (∫ r in (0 : ℝ)..R,
      spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (F i) (G i) r) ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
      (∫ r in (0 : ℝ)..R,
        r^11*radialMatchedMassFunction (s i) (z i) r*(‖f i r‖^2+‖deriv (g i) r‖^2)+
        ((ell i : ℝ)*(ell i+10))*r^9*radialMatchedMassFunction (s i) (z i) r*‖g i r‖^2) ≤ K := by
  obtain ⟨K,hK,hb⟩ := radialMatched_uniform_gauge_energy s hs z z₀ hz hX hm R hR
    ell F G f g hF hG hf hg hpair hnorm
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with i hi
  apply le_trans _ hi
  exact spectralGaugeCrossEnergy_integral_le _ R (by positivity) hR.le
    (radialMatchedMassFunction (s i) (z i))
    (radialMatchedMassFunction_continuous (s i) (z i) (hX i) (hm i))
    (fun r _ => sq_nonneg _) (f i) (g i) (hf i) (hg i)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralActionGronwall
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedFrameTerminal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bounded approximate oscillatory frame controls true solutions from their
terminal data. The bound uses the integrated residual, uniformly over every
subinterval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_bounded_frame_terminal_bound
    (R E C c J : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hVc : ContinuousOn V (Icc R E))
    (hec : ContinuousOn e (Icc R E)) (hkc : ContinuousOn k (Icc R E))
    (hk : ∀ t ∈ Icc R E, 0 < k t) (hW : c ≤ ‖W‖)
    (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hDb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (D t) ≤ C)
    (hUb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (U t) ≤ C)
    (hJ : (∫ t in R..E, ‖e t‖/(k t)^2) ≤ J) :
    ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r) ≤
      (2*(2*C^2/c)*Real.exp ((2*C^2/c)*J))*spectralShellNorm (k E) (q E) := by
  let A := 2*C^2/c
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  intro r hr
  have hsub : Icc r E ⊆ Icc R E := Icc_subset_Icc hr.1 le_rfl
  have hRE : R ≤ E := hr.1.trans hr.2
  have hE : E ∈ Icc R E := ⟨hRE,le_rfl⟩
  have hg : ContinuousOn (fun t => ‖e t‖/(k t)^2) (Icc R E) :=
    hec.norm.div (hkc.pow 2) (fun t ht => pow_ne_zero _ (hk t ht).ne')
  have hi : (∫ t in r..E, ‖e t‖/(k t)^2) ≤ J := by
    apply le_trans _ hJ
    exact intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
      (Filter.Eventually.of_forall (fun t => by positivity))
      (ContinuousOn.intervalIntegrable_of_Icc hRE hg)
  have hforward (u : ℝ → ℂ × ℂ) (huc : ContinuousOn u (Icc r E))
      (hu : ∀ t ∈ Ioo r E, HasDerivAt u (spectralScalarField (V t-e t) (u t)) t) :
      spectralShellNorm (k E) (u E) ≤
        (A*Real.exp (A*J))*spectralShellNorm (k r) (u r) := by
    have hu' (t : ℝ) (ht : t ∈ Ioo r E) : HasDerivAt u
        (spectralScalarField (V t) (u t)+(0,e t*(u t).1)) t := by
      apply (hu t ht).congr_deriv
      apply Prod.ext
      · simp only [spectralScalarField,Prod.fst_add,add_zero]
      · dsimp only [spectralScalarField,Prod.snd_add]
        ring
    have ht := spectral_perturbed_transfer r E C c hr.2 hC hc D U u V e W k
      (fun _ => 0) (hDc.mono hsub) (hUc.mono hsub) huc (hec.mono hsub)
      (hkc.mono hsub) continuousOn_const (fun t ht => hk t (hsub ht))
      (fun _ _ _ _ _ => le_rfl) hW (fun t ht => hdet t (hsub ht))
      (fun t ht => hD t ⟨hr.1.trans_lt ht.1,ht.2⟩)
      (fun t ht => hU t ⟨hr.1.trans_lt ht.1,ht.2⟩) hu'
      (fun t ht => by simpa only [Real.exp_zero,mul_one] using hDb t (hsub ht))
      (fun t ht => by simpa only [neg_zero,Real.exp_zero,mul_one] using hUb t (hsub ht))
      E ⟨hr.2,le_rfl⟩
    have hI : (∫ t in r..E, (2*C^2/c)*‖e t‖/(k t)^2) ≤ A*J := by
      simp only [mul_div_assoc,intervalIntegral.integral_const_mul]
      simpa only [A,mul_div_assoc] using mul_le_mul_of_nonneg_left hi hA
    calc
      _ ≤ A*spectralShellNorm (k r) (u r)*
          Real.exp (∫ t in r..E, (2*C^2/c)*‖e t‖/(k t)^2) := by
        simpa only [A,zero_sub,neg_zero,add_zero,zero_add] using ht
      _ ≤ A*spectralShellNorm (k r) (u r)*Real.exp (A*J) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI)
          (mul_nonneg hA (spectralShellNorm_nonneg (k r) (hk r hr).le _))
      _ = _ := by ring
  have hq' (t : ℝ) (ht : t ∈ Ioo r E) :
      HasDerivAt q (spectralScalarField (V t-e t) (q t)) t := by
    apply (hq t ⟨hr.1.trans_lt ht.1,ht.2⟩).congr_deriv
    apply Prod.ext
    · simp only [spectralScalarField,Prod.fst_add,add_zero]
    · dsimp only [spectralScalarField,Prod.snd_add]
      ring
  have hrev := spectralScalar_reverse_transfer r E (k r) (k E) (A*Real.exp (A*J))
    hr.2 (hk r hr) (hk E hE) (fun t => V t-e t) ((hVc.sub hec).mono hsub)
    hforward q (hqc.mono hsub) hq'
  simpa only [A,mul_assoc] using hrev

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarTerminalDuhamel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Variation of constants from the right endpoint. This keeps the prescribed
outgoing data explicit in the oscillatory WKB comparison. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarTransferKernel_integral (a b r : ℝ) (hab : a ≤ b)
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ)
    (hD : ContinuousOn D (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, (f t) • spectralScalarTransferKernel D U W r t) =
      (∫ t in a..b, (D t).1*f t/W) • U r -
        (∫ t in a..b, (U t).1*f t/W) • D r := by
  have hA : IntervalIntegrable (fun t => ((D t).1*f t/W) • U r) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (((hD.fst.mul hf).div_const W).smul continuousOn_const)
  have hB : IntervalIntegrable (fun t => ((U t).1*f t/W) • D r) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (((hU.fst.mul hf).div_const W).smul continuousOn_const)
  have he (t : ℝ) : (f t) • spectralScalarTransferKernel D U W r t =
      ((D t).1*f t/W) • U r - ((U t).1*f t/W) • D r := by
    dsimp only [spectralScalarTransferKernel]
    rw [smul_sub,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub hA hB,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]

theorem spectralScalar_terminal_representation
    (R E : ℝ) (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W ≠ 0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (r : ℝ) (hr : r ∈ Icc R E) :
    q r = (spectralScalarWronskian (q E) (U E)/W) • D r +
      (spectralScalarWronskian (D E) (q E)/W) • U r -
      ∫ t in r..E, (f t) • spectralScalarTransferKernel D U W r t := by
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
  have hs : Icc r E ⊆ Icc R E := Icc_subset_Icc hr.1 le_rfl
  have hiA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 (hAc.mono hs)
    (fun t ht => hAD t ⟨hr.1.trans_lt ht.1,ht.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.2 (((hDc.fst.mul hfc).div_const W).mono hs))
  have hiB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 (hBc.mono hs)
    (fun t ht => hBD t ⟨hr.1.trans_lt ht.1,ht.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.2 ((((hUc.fst.mul hfc).div_const W).neg).mono hs))
  rw [intervalIntegral.integral_neg] at hiB
  have ha : A r = A E - ∫ t in r..E, (D t).1*f t/W := by linear_combination hiA
  have hb : B r = B E + ∫ t in r..E, (U t).1*f t/W := by linear_combination hiB
  have he := spectralScalarWronskian_decomposition (D r) (U r) (q r) W hW (hdet r hr)
  change B r • D r + A r • U r = q r at he
  rw [ha,hb] at he
  rw [spectralScalarTransferKernel_integral r E r hr.2 D U W f
    (hDc.mono hs) (hUc.mono hs) (hfc.mono hs),← he]
  dsimp only [A,B]
  module

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTerminalResidualBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A terminal comparison error is controlled by the integral of the scaled
residual and a bound for the true Cauchy data. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalar_terminal_residual_bound
    (R E kr A B : ℝ) (hRE : R ≤ E) (hkr : 0 ≤ kr) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (D U q : ℝ → ℂ × ℂ) (W : ℂ) (e : ℝ → ℂ) (k : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R E)) (hU : ContinuousOn U (Icc R E))
    (hq : ContinuousOn q (Icc R E)) (he : ContinuousOn e (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ t ∈ Icc R E, 0 < k t)
    (hkernel : ∀ t ∈ Icc R E,
      spectralShellNorm kr (spectralScalarTransferKernel D U W R t) ≤ A/k t)
    (hqbound : ∀ t ∈ Icc R E, spectralShellNorm (k t) (q t) ≤ B) :
    spectralShellNorm kr
      (∫ t in R..E, (e t*(q t).1) • spectralScalarTransferKernel D U W R t) ≤
      A*B*(∫ t in R..E, ‖e t‖/(k t)^2) := by
  have hK : ContinuousOn (fun t => spectralScalarTransferKernel D U W R t) (Icc R E) :=
    ((hD.fst.div_const W).smul continuousOn_const).sub
      ((hU.fst.div_const W).smul continuousOn_const)
  have hg : ContinuousOn (fun t => A*B*(‖e t‖/(k t)^2)) (Icc R E) :=
    continuousOn_const.mul (he.norm.div (hk.pow 2) (fun t ht => pow_ne_zero _ (hk0 t ht).ne'))
  have hval (t : ℝ) (ht : t ∈ Icc R E) : ‖(q t).1‖ ≤ B/k t :=
    (spectralShellNorm_value (k t) (hk0 t ht) (q t)).trans
      (div_le_div_of_nonneg_right (hqbound t ht) (hk0 t ht).le)
  have hb := spectralShellNorm_integral_bound R E kr hRE hkr
    (fun t => (e t*(q t).1) • spectralScalarTransferKernel D U W R t)
    (fun t => A*B*(‖e t‖/(k t)^2)) ((he.mul hq.fst).smul hK) hg (by
      intro t ht
      have hkt := hk0 t ht
      rw [spectralShellNorm_smul,norm_mul]
      calc
        _ = ‖e t‖*(‖(q t).1‖*spectralShellNorm kr (spectralScalarTransferKernel D U W R t)) := by ring
        _ ≤ ‖e t‖*((B/k t)*(A/k t)) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hval t ht) (hkernel t ht)
            (spectralShellNorm_nonneg kr hkr _) (by positivity)) (norm_nonneg _)
        _ = A*B*(‖e t‖/(k t)^2) := by ring)
  rw [intervalIntegral.integral_const_mul] at hb
  exact hb

theorem spectralScalar_terminal_comparison_error
    (R E A B : ℝ) (hRE : R ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hec : ContinuousOn e (Icc R E))
    (hkc : ContinuousOn k (Icc R E)) (hk : ∀ t ∈ Icc R E, 0 < k t)
    (hW : W ≠ 0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hkernel : ∀ t ∈ Icc R E,
      spectralShellNorm (k R) (spectralScalarTransferKernel D U W R t) ≤ A/k t)
    (hqbound : ∀ t ∈ Icc R E, spectralShellNorm (k t) (q t) ≤ B) :
    spectralShellNorm (k R)
      (q R - ((spectralScalarWronskian (q E) (U E)/W) • D R +
        (spectralScalarWronskian (D E) (q E)/W) • U R)) ≤
      A*B*(∫ t in R..E, ‖e t‖/(k t)^2) := by
  have hrep := spectralScalar_terminal_representation R E D U q V
    (fun t => e t*(q t).1) W hDc hUc hqc (hec.mul hqc.fst) hW hdet hD hU hq R ⟨le_rfl,hRE⟩
  have herr : q R - ((spectralScalarWronskian (q E) (U E)/W) • D R +
      (spectralScalarWronskian (D E) (q E)/W) • U R) =
      -(∫ t in R..E, (e t*(q t).1) • spectralScalarTransferKernel D U W R t) := by
    rw [hrep]
    abel
  rw [herr,spectralShellNorm_neg]
  exact spectralScalar_terminal_residual_bound R E (k R) A B hRE
    (hk R ⟨le_rfl,hRE⟩).le hA hB D U q W e k hDc hUc hqc hec hkc hk hkernel hqbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedFrameError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative terminal transfer error for a bounded oscillatory frame.
The factor multiplying the terminal data tends to zero with the integrated
residual. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_bounded_frame_terminal_error
    (R E C c J : ℝ) (hRE : R ≤ E) (hC : 0 ≤ C) (hc : 0 < c)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hVc : ContinuousOn V (Icc R E))
    (hec : ContinuousOn e (Icc R E)) (hkc : ContinuousOn k (Icc R E))
    (hk : ∀ t ∈ Icc R E, 0 < k t) (hW : c ≤ ‖W‖)
    (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hDb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (D t) ≤ C)
    (hUb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (U t) ≤ C)
    (hJ : (∫ t in R..E, ‖e t‖/(k t)^2) ≤ J) :
    spectralShellNorm (k R)
      (q R - ((spectralScalarWronskian (q E) (U E)/W) • D R +
        (spectralScalarWronskian (D E) (q E)/W) • U R)) ≤
      (2*(2*C^2/c)^2*Real.exp ((2*C^2/c)*J)*J)*spectralShellNorm (k E) (q E) := by
  let A := 2*C^2/c
  let B := (2*A*Real.exp (A*J))*spectralShellNorm (k E) (q E)
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  have hB : 0 ≤ B := mul_nonneg (by positivity)
    (spectralShellNorm_nonneg (k E) (hk E ⟨hRE,le_rfl⟩).le _)
  have hqbound := spectral_bounded_frame_terminal_bound R E C c J hC hc D U q V e W k
    hDc hUc hqc hVc hec hkc hk hW hdet hD hU hq hDb hUb hJ
  have hkernel (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k R) (spectralScalarTransferKernel D U W R t) ≤ A/k t := by
    have hh := spectralScalarTransferKernel_bound D U W (k R) (k t) C c 0 0 R t
      (hk R ⟨le_rfl,hRE⟩).le (hk t ht) hC hc hW
      (by simpa only [Real.exp_zero,mul_one] using hDb R ⟨le_rfl,hRE⟩)
      (by simpa only [Real.exp_zero,mul_one] using hDb t ht)
      (by simpa only [neg_zero,Real.exp_zero,mul_one] using hUb R ⟨le_rfl,hRE⟩)
      (by simpa only [neg_zero,Real.exp_zero,mul_one] using hUb t ht)
    simpa only [A,sub_self,abs_zero,Real.exp_zero,mul_one,div_div] using hh
  have hb := spectralScalar_terminal_comparison_error R E A B hRE hA hB D U q V e W k
    hDc hUc hqc hec hkc hk (norm_pos_iff.mp (hc.trans_le hW)) hdet hD hU hq hkernel hqbound
  calc
    _ ≤ A*B*(∫ t in R..E, ‖e t‖/(k t)^2) := hb
    _ ≤ A*B*J := mul_le_mul_of_nonneg_left hJ (mul_nonneg hA hB)
    _ = _ := by dsimp only [A,B] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBranchCloseness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A small weighted error from a nonzero scalar branch gives a nonzero
value and a quantitative logarithmic derivative estimate. -/

namespace DefocusingNLS

theorem spectralBranch_value_lower (k c eps : ℝ) (hk : 0 < k) (hc : 0 < c)
    (heps : eps ≤ c/2) (q D : ℂ × ℂ) (z : ℂ)
    (hD : k*‖D.1‖ = 1) (hz : c ≤ ‖z‖)
    (herr : spectralShellNorm k (q-z • D) ≤ eps) :
    c/2 ≤ k*‖q.1‖ ∧ q.1 ≠ 0 := by
  have hv := (spectralShellNorm_value k hk (q-z • D)).trans
    (div_le_div_of_nonneg_right herr hk.le)
  have ht : ‖z*D.1‖ ≤ ‖q.1‖+‖q.1-z*D.1‖ := by
    calc
      _ = ‖q.1-(q.1-z*D.1)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have he : k*‖z*D.1‖ = ‖z‖ := by rw [norm_mul]; nlinarith [hD]
  have he' := mul_le_mul_of_nonneg_left ht hk.le
  have hve : k*‖q.1-z*D.1‖ ≤ eps := by
    change ‖q.1-z*D.1‖ ≤ eps/k at hv
    simpa only [mul_comm] using (le_div_iff₀ hk).mp hv
  have hlow : c/2 ≤ k*‖q.1‖ := by nlinarith
  refine ⟨hlow,?_⟩
  intro hq
  rw [hq,norm_zero,mul_zero] at hlow
  linarith

theorem spectralBranch_slope_residual (k B eps : ℝ) (hk : 0 < k) (hB : 0 ≤ B)
    (_heps : 0 ≤ eps) (q D : ℂ × ℂ) (z L : ℂ)
    (hD : D.2 = L*D.1) (hL : ‖L‖ ≤ B*k^2)
    (herr : spectralShellNorm k (q-z • D) ≤ eps) :
    ‖q.2-L*q.1‖ ≤ (1+B)*k*eps := by
  let e := q-z • D
  have he1 : ‖e.1‖ ≤ eps/k := (spectralShellNorm_value k hk e).trans
    (div_le_div_of_nonneg_right herr hk.le)
  have he2 : ‖e.2‖ ≤ k*eps := (spectralShellNorm_slope k hk e).trans
    (mul_le_mul_of_nonneg_left herr hk.le)
  have hid : q.2-L*q.1 = e.2-L*e.1 := by dsimp only [e,Prod.snd_sub,Prod.fst_sub,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]; rw [hD]; ring
  rw [hid]
  calc
    _ ≤ ‖e.2‖+‖L*e.1‖ := norm_sub_le _ _
    _ = ‖e.2‖+‖L‖*‖e.1‖ := by rw [norm_mul]
    _ ≤ k*eps+(B*k^2)*(eps/k) := add_le_add he2 (mul_le_mul hL he1 (norm_nonneg _) (by positivity))
    _ = _ := by field_simp

theorem spectralBranch_logarithmic_bound (k B c eps : ℝ) (hk : 0 < k) (hB : 0 ≤ B)
    (hc : 0 < c) (heps : 0 ≤ eps) (heps' : eps ≤ c/2) (q D : ℂ × ℂ) (z L : ℂ)
    (hDn : k*‖D.1‖ = 1) (hz : c ≤ ‖z‖)
    (hD : D.2 = L*D.1) (hL : ‖L‖ ≤ B*k^2)
    (herr : spectralShellNorm k (q-z • D) ≤ eps) :
    q.1 ≠ 0 ∧ ‖q.2/q.1-L‖ ≤ (2*(1+B)*eps/c)*k^2 := by
  obtain ⟨hlo,hq⟩ := spectralBranch_value_lower k c eps hk hc heps' q D z hDn hz herr
  have hres := spectralBranch_slope_residual k B eps hk hB heps q D z L hD hL herr
  refine ⟨hq,?_⟩
  have hid : q.2/q.1-L = (q.2-L*q.1)/q.1 := by field_simp
  rw [hid,norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hq)).mpr
  apply hres.trans
  have hh := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*(1+B)*eps*k/c by positivity)
  have heq : (2*(1+B)*eps*k/c)*(c/2) = (1+B)*k*eps := by field_simp
  rw [heq] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  ring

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
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoupledBoundarySystem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar Green data, and the resulting two-channel outgoing boundary
estimate. The remote error is measured against the two endpoint values. -/

open Set
namespace DefocusingNLS

theorem SpectralScalarBoundarySystem.inner_slope_bound {R E A : ℝ}
    (S : SpectralScalarBoundarySystem R E A) (hRE : R ≤ E) (q : ℂ × ℂ) (eps : ℝ)
    (herror : spectralShellNorm (S.k R) (q-S.extension q.1 R) ≤ eps) :
    ‖q.2-((S.U R).2/(S.U R).1)*q.1‖ ≤ S.k R*eps := by
  have hk := S.positive_k R ⟨le_rfl,hRE⟩
  have hs := spectralShellNorm_slope (S.k R) hk (q-S.extension q.1 R)
  have he : (q-S.extension q.1 R).2 = q.2-((S.U R).2/(S.U R).1)*q.1 := by
    dsimp only [SpectralScalarBoundarySystem.extension,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
    ring
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left herror hk.le)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBWeightedPrimitives
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSqrtApproximation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOscillatoryPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bound for the whole positive-frequency phase, in either oscillatory
orientation, follows from the real phase integral. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_positive_phase_bound
    (h b eta omega gamma R E A : ℝ) (hR : 0 < R) (hRE : R ≤ E)
    (chi : ℂ) (hchi : ‖chi‖ = 1) (hchiRe : chi.re = 0)
    (hF : ∀ t ∈ Icc R E, 0 < homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hA : (∫ t in R..E, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega t)) ≤ A) :
    ∀ r ∈ Icc R E,
      |(spectralWKBPhase R chi (spectralLiouvilleMomentum 1 h b eta omega gamma) r).re| ≤
        |gamma| * A := by
  have hFc : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc R E) :=
    fun t ht => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (fun t => 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega t)) (Icc R E) :=
    continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hFc)
      (fun t ht => (Real.sqrt_pos.mpr (hF t ht)).ne')
  intro r hr
  have hs : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
  have hp := spectralLiouville_phase_error 1 h b eta omega gamma R r (by norm_num)
    hR hr.1 chi hchi (fun t ht => by simpa only [one_mul] using hF t (hs ht))
  have hi : (∫ t in R..r, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega t)) ≤ A := by
    apply le_trans _ hA
    exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (Filter.Eventually.of_forall (fun t => by positivity))
      (ContinuousOn.intervalIntegrable_of_Icc hRE hgc)
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (abs_nonneg gamma))
  simpa only [one_mul,hchiRe,zero_mul,sub_zero] using hp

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBTerminalError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Terminal transfer error for the constructed WKB frame on an oscillatory
interval. The bounded real action is retained in the explicit constant. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_terminal_error
    (R E B J : ℝ) (hRE : R ≤ E) (chi : ℂ) (hchi : ‖chi‖ = 1)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0 < k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2 = ‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖ ≤ ‖p r‖^2)
    (hphase : ∀ r ∈ Icc R E, |(spectralWKBPhase R chi p r).re| ≤ B)
    (hJ : (∫ r in R..E, ‖homogeneousSpectralWKBResidual (p r) (v r) (w r)‖/(k r)^2) ≤ J)
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (-chi^2*(p r)^2) (q r)) r) :
    let D := spectralWKBFrame R chi p v
    let U := spectralWKBFrame R (-chi) p v
    let W := (-2 : ℂ)*chi
    let C := (5/2 : ℝ)*Real.exp B
    spectralShellNorm (k R)
      (q R - ((spectralScalarWronskian (q E) (U E)/W) • D R +
        (spectralScalarWronskian (D E) (q E)/W) • U R)) ≤
      (2*(C^2)^2*Real.exp (C^2*J)*J)*spectralShellNorm (k E) (q E) := by
  dsimp only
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
  have hDb0 (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (D t)≤(5/2 : ℝ)*Real.exp (H t) := by
    exact spectralWKBState_shell_bound chi (p t) (v t) _ _ (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      hchi.le (hsmall t ht)
  have hUb0 (t : ℝ) (ht : t ∈ Icc R E) :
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
  let C := (5/2 : ℝ)*Real.exp B
  have hC : 0 ≤ C := by dsimp only [C] <;> positivity
  have hDb (t : ℝ) (ht : t ∈ Icc R E) : spectralShellNorm (k t) (D t) ≤ C := by
    apply (hDb0 t ht).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self (H t)).trans (hphase t ht)))
      (by norm_num)
  have hUb (t : ℝ) (ht : t ∈ Icc R E) : spectralShellNorm (k t) (U t) ≤ C := by
    apply (hUb0 t ht).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_le_abs (H t)).trans (hphase t ht)))
      (by norm_num)
  have hVc : ContinuousOn V (Icc R E) :=
    ((continuousOn_const.mul (hp.pow 2)).sub he).neg
  have herr := spectral_bounded_frame_terminal_error R E C 2 J hRE hC (by norm_num)
    D U q V e ((-2 : ℂ)*chi) k hDc hUc hq hVc he hk hk0 (by rw [hnorm])
    (spectralWKBFrame_wronskian R E hRE chi p v hp hv hp0 hpD) hD hU hODE' hDb hUb
    (by simpa only [e,norm_neg] using hJ)
  simpa only [C,D,U,show 2*C^2/2=C^2 by ring] using herr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact normalized outgoing Cauchy data and their nonzero flux. -/

namespace DefocusingNLS

theorem spectralOscillatoryData_flux (h k : ℝ) (hk : k≠0) :
    spectralScalarFlux (spectralOscillatoryData h k)=h := by
  have hkC : (k : ℂ)≠0 := by exact_mod_cast hk
  have he : star (spectralOscillatoryData h k).1*(spectralOscillatoryData h k).2=
      (h : ℂ)*Complex.I := by
    simp only [spectralOscillatoryData,Complex.star_def,map_inv₀,Complex.conj_ofReal]
    field_simp [hkC]
  change (star (spectralOscillatoryData h k).1*(spectralOscillatoryData h k).2).im=h
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,
    mul_one,mul_zero,add_zero]

theorem spectralOscillatoryData_norm (h k K : ℝ) (hh : h^2=1) (hk : 0<k) :
    spectralShellNorm K (spectralOscillatoryData h k)=K/k+k/K := by
  have habs : |h|=1 := by nlinarith [sq_abs h,abs_nonneg h]
  simp only [spectralShellNorm,spectralOscillatoryData,norm_inv,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hk,Complex.norm_I,habs,one_mul]
  ring

theorem spectralOscillatoryData_norm_le_three (h k K : ℝ) (hh : h^2=1) (hk : 0<k)
    (hlo : k≤K) (hhi : K≤2*k) :
    spectralShellNorm K (spectralOscillatoryData h k)≤3 := by
  have hK : 0<K := hk.trans_le hlo
  rw [spectralOscillatoryData_norm h k K hh hk]
  have h1 : K/k≤2 := (div_le_iff₀ hk).2 (by linarith)
  have h2 : k/K≤1 := (div_le_iff₀ hK).2 (by simpa using hlo)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSlopeError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The WKB slope at the remote endpoint differs from the prescribed outgoing
slope by the imaginary-potential error and the amplitude derivative. -/

namespace DefocusingNLS

theorem spectralWKB_oscillatory_slope_error (h F gamma g : ℝ)
    (hh : h^2 = 1) (hF : 0 < F) :
    ‖((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ) -
      homogeneousSpectralWKBLog ((h : ℂ)*Complex.I)
        (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ)))
        ((g : ℂ)/(2*Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))))‖ ≤
      |gamma|/Real.sqrt F + |g|/(4*F) := by
  let p := Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))
  have hsp : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hlo : Real.sqrt F ≤ ‖p‖ := by
    simpa only [spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,abs_of_pos hF] using
      spectralWKBSqrt_frequency_lower 1 F gamma (by norm_num)
  have hpn : p ≠ 0 := norm_pos_iff.mp (hsp.trans_le hlo)
  have hpp : 0 < ‖p‖ := hsp.trans_le hlo
  have hp2 : F ≤ ‖p‖^2 := by nlinarith [Real.sq_sqrt hF.le]
  have hhabs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have hchi : ‖(h : ℂ)*Complex.I‖ = 1 := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hhabs,Complex.norm_I,mul_one]
  have he : ((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ) -
      homogeneousSpectralWKBLog ((h : ℂ)*Complex.I) p ((g : ℂ)/(2*p)) =
      ((h : ℂ)*Complex.I)*((Real.sqrt F : ℂ)-p) + (g : ℂ)/(4*p^2) := by
    dsimp only [homogeneousSpectralWKBLog]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ ‖((h : ℂ)*Complex.I)*((Real.sqrt F : ℂ)-p)‖ + ‖(g : ℂ)/(4*p^2)‖ := norm_add_le _ _
    _ = ‖p-(Real.sqrt F : ℂ)‖ + |g|/(4*‖p‖^2) := by
      rw [norm_mul,hchi,one_mul,norm_sub_rev,norm_div,norm_mul,norm_pow]
      simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    _ ≤ |gamma|/Real.sqrt F + |g|/(4*F) :=
      add_le_add (spectralComplexSqrt_approx F gamma hF)
        (div_le_div_of_nonneg_left (abs_nonneg g) (by positivity)
          (mul_le_mul_of_nonneg_left hp2 (by norm_num)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBRemoteMismatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! At a remote endpoint the normalized slope mismatch is of order E⁻²,
uniformly under the radial frequency and derivative bounds. -/

namespace DefocusingNLS

theorem spectralWKB_remote_mismatch (h F gamma g E : ℝ)
    (hh : h^2 = 1) (hE : 0 < E) (hF : E^2/32 ≤ F) (hg : |g| ≤ 4*F/E) :
    ‖((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ) -
      homogeneousSpectralWKBLog ((h : ℂ)*Complex.I)
        (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ)))
        ((g : ℂ)/(2*Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))))‖ / Real.sqrt F ≤
      (32*|gamma|+8)/E^2 := by
  have hFp : 0 < F := (by positivity : 0 < E^2/32).trans_le hF
  have hS : 0 < Real.sqrt F := Real.sqrt_pos.mpr hFp
  have hSq := Real.sq_sqrt hFp.le
  have hSlo : E/8 ≤ Real.sqrt F := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ E/8) hS.le).mp
    nlinarith [sq_nonneg E]
  have hγ : |gamma|/Real.sqrt F/Real.sqrt F ≤ 32*|gamma|/E^2 := by
    calc
      _ = |gamma|/F := by rw [div_div,← sq,hSq]
      _ ≤ |gamma|/(E^2/32) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hF
      _ = _ := by ring
  have hg' : |g|/(4*F) ≤ 1/E := by
    apply (div_le_iff₀ (by positivity : 0 < 4*F)).mpr
    exact hg.trans_eq (by ring)
  have hrem : (1/E)/Real.sqrt F ≤ 8/E^2 := by
    calc
      _ ≤ (1/E)/(E/8) := div_le_div_of_nonneg_left (by positivity) (by positivity) hSlo
      _ = _ := by ring
  calc
    _ ≤ (|gamma|/Real.sqrt F+|g|/(4*F))/Real.sqrt F :=
      div_le_div_of_nonneg_right (spectralWKB_oscillatory_slope_error h F gamma g hh hFp) hS.le
    _ = |gamma|/Real.sqrt F/Real.sqrt F + (|g|/(4*F))/Real.sqrt F := add_div _ _ _
    _ ≤ 32*|gamma|/E^2 + (1/E)/Real.sqrt F :=
      add_le_add hγ (div_le_div_of_nonneg_right hg' hS.le)
    _ ≤ 32*|gamma|/E^2 + 8/E^2 := add_le_add le_rfl hrem
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryMismatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The prescribed outgoing data select the WKB branch up to the remote
slope error, measured in the same weighted Cauchy norm. -/

namespace DefocusingNLS

theorem spectralCauchy_slope_error_norm (k : ℝ) (q u : ℂ × ℂ) (lambda : ℂ)
    (hu : u.1 ≠ 0) (hq : q.2 = lambda*q.1) :
    spectralShellNorm k (q-(q.1/u.1) • u) =
      (‖q.1‖/k)*‖lambda-u.2/u.1‖ := by
  have hf : q.1-(q.1/u.1)*u.1 = 0 := by field_simp <;> ring
  have hs : q.2-(q.1/u.1)*u.2 = q.1*(lambda-u.2/u.1) := by rw [hq]; ring
  dsimp only [spectralShellNorm,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [hf,hs,norm_zero,mul_zero,zero_add,norm_mul]
  ring

theorem spectralOscillatoryData_mismatch_bound (h F K : ℝ) (L : ℂ) (u : ℂ × ℂ)
    (hF : 0 < F) (hK : Real.sqrt (Real.sqrt F) ≤ K)
    (hu : u.1 ≠ 0) (hL : u.2 = L*u.1) :
    spectralShellNorm K (spectralOscillatoryData h (Real.sqrt (Real.sqrt F)) -
      ((spectralOscillatoryData h (Real.sqrt (Real.sqrt F))).1/u.1) • u) ≤
      ‖((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ)-L‖/Real.sqrt F := by
  let k := Real.sqrt (Real.sqrt F)
  have hS : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hk : 0 < k := Real.sqrt_pos.mpr hS
  have hk2 : k^2 = Real.sqrt F := Real.sq_sqrt hS.le
  have hKC : 0 < K := hk.trans_le hK
  have hkC : (k : ℂ)^2 = (Real.sqrt F : ℂ) := by exact_mod_cast hk2
  have hq : (spectralOscillatoryData h k).2 =
      (((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ))*(spectralOscillatoryData h k).1 := by
    simpa only [hkC] using spectralOscillatoryData_robin h k hk.ne'
  have hratio : u.2/u.1 = L := by rw [hL,mul_div_cancel_right₀ _ hu]
  have hnorm : ‖(spectralOscillatoryData h k).1‖ = 1/k := by
    simp only [spectralOscillatoryData,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hk,one_div]
  change spectralShellNorm K (spectralOscillatoryData h k -
    ((spectralOscillatoryData h k).1/u.1) • u) ≤ _
  rw [spectralCauchy_slope_error_norm K _ u _ hu hq,hratio,hnorm]
  have hden : Real.sqrt F ≤ k*K := by nlinarith
  calc
    _ = ‖((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ)-L‖/(k*K) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) hS hden

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFrameBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Isolate one approximate branch from the two-column transfer by subtracting
the matching first-coordinate multiple at the terminal point. -/

namespace DefocusingNLS

theorem spectralFrameTransfer_sub_branch
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (r t : ℝ) (q : ℂ × ℂ) (z : ℂ)
    (hW : W ≠ 0) (hdet : spectralScalarWronskian (D t) (U t) = W) :
    spectralFrameTransfer D U W r t (q-z • D t) =
      spectralFrameTransfer D U W r t q - z • D r := by
  have he : (D t).1*(U t).2 - (D t).2*(U t).1 = W := hdet
  apply Prod.ext
  · dsimp only [spectralFrameTransfer,spectralScalarWronskian,Prod.fst_add,Prod.fst_sub,
      Prod.smul_fst,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
    field_simp
    linear_combination -z*(D r).1*he
  · dsimp only [spectralFrameTransfer,spectralScalarWronskian,Prod.snd_add,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,smul_eq_mul]
    field_simp
    linear_combination -z*(D r).2*he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFluxMargin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The selected oscillatory WKB branch has flux of the outgoing sign.
The derivative smallness already used for transfer supplies a fixed margin. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_re_two_thirds (F gamma : ℝ) (hF : 0 < F) :
    (2/3 : ℝ)*‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖ ≤
      (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))).re := by
  let p := Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))
  have hr : 0 ≤ p.re := spectralComplexSqrt_re_nonneg _
  have he := congrArg Complex.re (spectralComplexSqrt_sq ((F : ℂ)+Complex.I*(gamma : ℂ)))
  change (p^2).re = ((F : ℂ)+Complex.I*(gamma : ℂ)).re at he
  simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_self,add_zero] at he
  have hn : ‖p‖^2 = p.re^2+p.im^2 := by
    simpa only [Complex.normSq_apply,pow_two] using Complex.sq_norm p
  apply (sq_le_sq₀ (by positivity : 0 ≤ (2/3 : ℝ)*‖p‖) hr).mp
  nlinarith [sq_nonneg p.re,sq_nonneg p.im]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBStateFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing WKB logarithmic slope gives a lower bound for the flux of
the full Cauchy state, measured by its scaled first coordinate. -/

namespace DefocusingNLS

theorem spectralWKBState_value_norm (chi p v a S : ℂ) (k : ℝ)
    (hk : 0 < k) (hkp : k^2 = ‖p‖) (ha : p*a^2 = 1) :
    k*‖(spectralWKBState chi p v a S).1‖ = Real.exp S.re := by
  have hka := spectralWKB_amplitude_norm p a k hk hkp ha
  simp only [spectralWKBState,spectralWKBValue,norm_mul,Complex.norm_exp]
  rw [← mul_assoc,hka,one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFrameAmplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Terminal normalization bounds the coefficient of a single WKB branch
above and below when its real action is bounded. -/

namespace DefocusingNLS

theorem spectralFrame_amplitude_bounds (k H B : ℝ) (z u : ℂ) (hk : 0 < k)
    (hU : k*‖u‖ = Real.exp H) (hH : |H| ≤ B)
    (hzlo : 1 ≤ k*‖z‖) (hzhi : k*‖z‖ ≤ 2) :
    Real.exp (-B) ≤ ‖z/u‖ ∧ ‖z/u‖ ≤ 2*Real.exp B := by
  have hu : 0 < ‖u‖ := by
    have he := Real.exp_pos H
    nlinarith
  have heq : ‖z/u‖ = (k*‖z‖)*Real.exp (-H) := by
    rw [norm_div,Real.exp_neg]
    apply (div_eq_iff hu.ne').mpr
    field_simp
    nlinarith [hU]
  have hneg : -B ≤ -H := neg_le_neg ((le_abs_self H).trans hH)
  have hpos : -H ≤ B := (neg_le_abs H).trans hH
  rw [heq]
  constructor
  · calc
      _ = 1*Real.exp (-B) := by ring
      _ ≤ (k*‖z‖)*Real.exp (-H) := mul_le_mul hzlo (Real.exp_le_exp.mpr hneg)
        (Real.exp_pos _).le (by positivity)
  · exact mul_le_mul hzhi (Real.exp_le_exp.mpr hpos) (Real.exp_pos _).le (by norm_num)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrameValue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact first-coordinate normalization of the constructed WKB frame and
the positive outgoing flux at its reference point. -/

open Set
namespace DefocusingNLS

theorem spectralWKBFrame_value_norm (R E : ℝ) (hRE : R ≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hp0 : ∀ t ∈ Icc R E, p t ≠ 0)
    (hpD : ∀ t ∈ Ioo R E, HasDerivAt p (v t) t)
    (k r : ℝ) (hk : 0 < k) (hkp : k^2 = ‖p r‖) (hr : r ∈ Icc R E) :
    k*‖(spectralWKBFrame R chi p v r).1‖ = Real.exp (spectralWKBPhase R chi p r).re := by
  exact spectralWKBState_value_norm chi (p r) (v r) _ _ k hk hkp
    (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
      (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) r hr)

theorem spectralWKBFrame_initial (R : ℝ) (chi : ℂ) (p v : ℝ → ℂ) :
    spectralWKBFrame R chi p v R =
      spectralWKBState chi (p R) (v R) (spectralWKBInitialAmplitude (p R)) 0 := by
  simp only [spectralWKBFrame,spectralWKBAmplitude_initial,spectralWKBPhase,
    intervalIntegral.integral_same,mul_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSingleBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Separate the selected WKB branch from the true solution. The two errors
are the integrated residual and the mismatch of the prescribed terminal data. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_single_branch_error
    (R E B J eps : ℝ) (hRE : R ≤ E) (chi : ℂ) (hchi : ‖chi‖ = 1)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0 < k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2 = ‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖ ≤ ‖p r‖^2)
    (hphase : ∀ r ∈ Icc R E, |(spectralWKBPhase R chi p r).re| ≤ B)
    (hJ : (∫ r in R..E, ‖homogeneousSpectralWKBResidual (p r) (v r) (w r)‖/(k r)^2) ≤ J)
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q (spectralScalarField (-chi^2*(p r)^2) (q r)) r)
    (hend : spectralShellNorm (k E) (q E -
      ((q E).1/(spectralWKBFrame R chi p v E).1) • spectralWKBFrame R chi p v E) ≤ eps) :
    let D := spectralWKBFrame R chi p v
    let C := (5/2 : ℝ)*Real.exp B
    spectralShellNorm (k R) (q R - ((q E).1/(D E).1) • D R) ≤
      (2*(C^2)^2*Real.exp (C^2*J)*J)*spectralShellNorm (k E) (q E) + C^2*eps := by
  dsimp only
  let D := spectralWKBFrame R chi p v
  let U := spectralWKBFrame R (-chi) p v
  let C := (5/2 : ℝ)*Real.exp B
  let W := (-2 : ℂ)*chi
  let z := (q E).1/(D E).1
  let P := spectralFrameTransfer D U W R E (q E)
  have hC : 0 ≤ C := by dsimp only [C] <;> positivity
  have hp0 (r : ℝ) (hr : r ∈ Icc R E) : p r ≠ 0 := by
    apply norm_pos_iff.mp
    rw [← hkp r hr]
    exact sq_pos_of_pos (hk0 r hr)
  have hN (sig : ℂ) (hsig : ‖sig‖ = 1)
      (hS : ∀ r ∈ Icc R E, (spectralWKBPhase R sig p r).re ≤ B)
      (r : ℝ) (hr : r ∈ Icc R E) :
      spectralShellNorm (k r) (spectralWKBFrame R sig p v r) ≤ C := by
    have hb := spectralWKBState_shell_bound sig (p r) (v r)
      (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v r)
      (spectralWKBPhase R sig p r) (k r) (hk0 r hr) (hkp r hr)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) r hr)
      hsig.le (hsmall r hr)
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hS r hr)) (by norm_num))
  have hDb (r : ℝ) (hr : r ∈ Icc R E) : spectralShellNorm (k r) (D r) ≤ C :=
    hN chi hchi (fun t ht => (le_abs_self _).trans (hphase t ht)) r hr
  have hUb (r : ℝ) (hr : r ∈ Icc R E) : spectralShellNorm (k r) (U r) ≤ C := by
    apply hN (-chi) (by simpa only [norm_neg] using hchi) _ r hr
    intro t ht
    have he : (spectralWKBPhase R (-chi) p t).re = -(spectralWKBPhase R chi p t).re := by
      simp only [spectralWKBPhase,neg_mul,Complex.neg_re]
    rw [he]
    exact (neg_le_abs _).trans (hphase t ht)
  have hWnorm : ‖W‖ = 2 := by dsimp only [W]; rw [norm_mul,hchi,mul_one]; norm_num
  have hWe : W ≠ 0 := norm_ne_zero_iff.mp (by rw [hWnorm]; norm_num)
  have hdet : spectralScalarWronskian (D E) (U E) = W :=
    spectralWKBFrame_wronskian R E hRE chi p v hp hv hp0 hpD E ⟨hRE,le_rfl⟩
  have hterm : spectralShellNorm (k R) (P-z • D R) ≤ C^2*eps := by
    rw [← spectralFrameTransfer_sub_branch D U W R E (q E) z hWe hdet]
    have hb := spectralScalarInitialTerm_bound D U W (q E-z • D E)
      (k R) (k E) C 2 0 0 R E (hk0 R ⟨le_rfl,hRE⟩).le (hk0 E ⟨hRE,le_rfl⟩) hC
      (by norm_num) (by rw [hWnorm])
      (by simpa using hDb R ⟨le_rfl,hRE⟩) (by simpa using hDb E ⟨hRE,le_rfl⟩)
      (by simpa using hUb R ⟨le_rfl,hRE⟩) (by simpa using hUb E ⟨hRE,le_rfl⟩)
    have hb' : spectralShellNorm (k R) (spectralFrameTransfer D U W R E (q E-z • D E)) ≤
        C^2*spectralShellNorm (k E) (q E-z • D E) := by
      simpa only [spectralFrameTransfer,sub_self,abs_zero,Real.exp_zero,mul_one,show 2*C^2/2=C^2 by ring] using hb
    exact hb'.trans (mul_le_mul_of_nonneg_left hend (sq_nonneg C))
  have herr := spectralWKB_terminal_error R E B J hRE chi hchi p v w q k
    hp hv hw hq hk hk0 hkp hpD hvD hsmall hphase hJ hODE
  have heq : q R-z • D R = (q R-P)+(P-z • D R) := by abel
  rw [heq]
  exact (spectralShellNorm_add_le (k R) (hk0 R ⟨le_rfl,hRE⟩).le _ _).trans (add_le_add herr hterm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOutgoingBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compare the actual radial scalar solution with its selected WKB branch.
The terminal mismatch is derived from the prescribed outgoing data. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_outgoing_branch_error
    (h b eta omega gamma R E Bnd J : ℝ) (hh : h^2 = 1)
    (hR : 0 < R) (hRE : R ≤ E) (hE : 0 < E)
    (hF : ∀ t ∈ Icc R E, 0 < 1*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t| ≤
      2*‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖^3)
    (hphase : ∀ t ∈ Icc R E,
      |(spectralWKBPhase R ((h : ℂ)*Complex.I) (spectralLiouvilleMomentum 1 h b eta omega gamma) t).re| ≤ Bnd)
    (hJ : (∫ t in R..E, ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖) ≤ J)
    (hFar : E^2/32 ≤ homogeneousSpectralLocalizationFrequency h b eta omega E)
    (hgFar : |spectralLiouvilleSlope eta E| ≤
      4*homogeneousSpectralLocalizationFrequency h b eta omega E/E)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hqE : q E = spectralOscillatoryData h
      (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E))))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    let p := spectralLiouvilleMomentum 1 h b eta omega gamma
    let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
    let D := spectralWKBFrame R ((h : ℂ)*Complex.I) p v
    let C := (5/2 : ℝ)*Real.exp Bnd
    spectralShellNorm (Real.sqrt ‖p R‖) (q R - ((q E).1/(D E).1) • D R) ≤
      (2*(C^2)^2*Real.exp (C^2*J)*J)*spectralShellNorm (Real.sqrt ‖p E‖) (q E) +
        C^2*((32*|gamma|+8)/E^2) := by
  dsimp only
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  let chi := (h : ℂ)*Complex.I
  have hchi : ‖chi‖ = 1 := by
    have habs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
    simp only [chi,norm_mul,Complex.norm_real,Real.norm_eq_abs,habs,Complex.norm_I,mul_one]
  have hchi2 : chi^2*(1 : ℂ) = -1 := by
    have hhC : (h : ℂ)^2 = 1 := by exact_mod_cast hh
    simp only [chi,mul_pow,hhC,Complex.I_sq,one_mul,mul_one]
  let p := spectralLiouvilleMomentum 1 h b eta omega gamma
  let D := fun t => (1 : ℂ)*(spectralLiouvilleSlope eta t : ℂ)
  let B := fun t => (1 : ℂ)*(spectralLiouvilleSecond eta t : ℂ)
  let v := fun t => D t/(2*p t)
  let w := fun t => B t/(2*p t)-(D t)^2/(4*(p t)^3)
  let k := fun t => Real.sqrt ‖p t‖
  have ht0 (t : ℝ) (ht : t ∈ Icc R E) : 0<t := hR.trans_le ht.1
  have hpD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt p (v t) t :=
    spectralLiouvilleMomentum_hasDerivAt 1 h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hvD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt v (w t) t :=
    spectralLiouvilleMomentumSlope_hasDerivAt 1 h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hp : ContinuousOn p (Icc R E) := fun t ht => (hpD t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc R E) := fun t ht => (hvD t ht).continuousAt.continuousWithinAt
  have hpn (t : ℝ) (ht : t ∈ Icc R E) : p t≠0 := by
    have hf : homogeneousSpectralLocalizationFrequency h b eta omega t≠0 := by
      intro he
      have hh := hF t ht
      rw [he,mul_zero] at hh
      exact lt_irrefl _ hh
    have hk := spectralWKBSqrt_frequency_lower 1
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
  have hsv (t : ℝ) (ht : t ∈ Icc R E) : ‖v t‖≤‖p t‖^2 := by
    have hpos : 0<‖p t‖ := norm_pos_iff.mpr (hpn t ht)
    dsimp only [v,D]
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      one_mul,Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0<2*‖p t‖)).mpr
    nlinarith [hsmall t ht]
  have hqD (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (-chi^2*(p t)^2) (q t)) t := by
    have hsq : (p t)^2=(1 : ℂ)*
        ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) :=
      spectralComplexSqrt_sq _
    have he : -chi^2*(p t)^2=
        (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ) := by
      rw [hsq]
      calc
        _ = -(chi^2*(1 : ℂ))*
            ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) := by ring
        _ = _ := by rw [hchi2]; ring
    rw [he]
    exact hODE t ht
  let Q := spectralWKBFrame R chi p v
  have hKE : 0 < k E := hk0 E ⟨hRE,le_rfl⟩
  have hQE := spectralWKBFrame_value_norm R E hRE chi p v hp hv hpn
    (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩) (k E) E hKE (hk2 E) ⟨hRE,le_rfl⟩
  have hQnonzero : (Q E).1 ≠ 0 := by
    intro hz
    change k E*‖(Q E).1‖ = _ at hQE
    rw [hz,norm_zero,mul_zero] at hQE
    exact (Real.exp_ne_zero _ hQE.symm)
  have hFE : 0 < homogeneousSpectralLocalizationFrequency h b eta omega E := by
    simpa only [one_mul] using hF E ⟨hRE,le_rfl⟩
  have hKlower : Real.sqrt (Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega E)) ≤ k E := by
    have hh := Real.sqrt_le_sqrt (spectralWKBSqrt_frequency_lower 1
      (homogeneousSpectralLocalizationFrequency h b eta omega E) gamma (by norm_num))
    simpa only [k,p,spectralLiouvilleMomentum,abs_of_pos hFE] using hh
  have hQrel : (Q E).2 = (homogeneousSpectralWKBLog chi (p E) (v E))*(Q E).1 := rfl
  have hmis := spectralOscillatoryData_mismatch_bound h
    (homogeneousSpectralLocalizationFrequency h b eta omega E) (k E)
    (homogeneousSpectralWKBLog chi (p E) (v E)) (Q E) hFE hKlower hQnonzero hQrel
  have hrem := spectralWKB_remote_mismatch h
    (homogeneousSpectralLocalizationFrequency h b eta omega E) gamma
    (spectralLiouvilleSlope eta E) E hh hE hFar hgFar
  have hend : spectralShellNorm (k E) (q E - ((q E).1/(Q E).1) • Q E) ≤
      (32*|gamma|+8)/E^2 := by
    rw [hqE]
    apply hmis.trans
    simpa only [chi,p,v,D,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,
      Complex.ofReal_one,one_mul] using hrem
  have hJ' : (∫ t in R..E, ‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2) ≤ J := by
    simpa only [hk2,p,v,w,D,B,spectralLiouvilleResidual,Complex.ofReal_one,one_mul] using hJ
  have he := spectralWKB_single_branch_error R E Bnd J ((32*|gamma|+8)/E^2) hRE chi hchi
    p v w q k hp hv hw hq hk hk0 (fun t _ => hk2 t)
    (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩) (fun t ht => hvD t ⟨ht.1.le,ht.2.le⟩)
    hsv hphase hJ' hqD hend
  simpa only [k,p,v,D,chi,Complex.ofReal_one,one_mul] using he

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The no-turn momentum has a uniform lower bound, a bounded phase
integral, and the small derivative needed by the scalar WKB theorem. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralNoTurn_momentum_lower (b eta omega gamma C R r : ℝ)
    (hb : 0 ≤ b) (hw : 0 < omega) (hR : 0 < R) (hr : R ≤ r)
    (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2) :
    Real.sqrt (omega/2) ≤ ‖spectralLiouvilleMomentum 1 (-1) b eta omega gamma r‖ := by
  have hf := spectralNoTurn_frequency_lower b eta omega C R r hb hw hR hr hL hCR
  have hFp : 0 < homogeneousSpectralLocalizationFrequency (-1) b eta omega r :=
    lt_of_lt_of_le (by positivity) hf
  calc
    _ ≤ Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega r) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
    _ = Real.sqrt |homogeneousSpectralLocalizationFrequency (-1) b eta omega r| := by rw [abs_of_pos hFp]
    _ ≤ _ := spectralWKBSqrt_frequency_lower 1 _ gamma (by norm_num)

theorem spectralNoTurn_derivative_small (b eta omega gamma C R r : ℝ)
    (hb : 0 ≤ b) (heta : 0 ≤ eta) (hw : 0 < omega) (hC : 0 ≤ C)
    (hR : 0 < R) (hr : R ≤ r) (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2)
    (hlarge : 2/R+4*C/R^3 ≤ 2*Real.sqrt (omega/2)) :
    |spectralLiouvilleSlope eta r| ≤ 2*‖spectralLiouvilleMomentum 1 (-1) b eta omega gamma r‖^3 := by
  let p := ‖spectralLiouvilleMomentum 1 (-1) b eta omega gamma r‖
  let K := 2/R+4*C/R^3
  have hp : Real.sqrt (omega/2) ≤ p := spectralNoTurn_momentum_lower b eta omega gamma C R r hb hw hR hr hL hCR
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  have hnorm : homogeneousSpectralLocalizationFrequency (-1) b eta omega r ≤ p^2 := by
    have hl := spectralWKBSquaredMomentum_norm_lower 1
      (homogeneousSpectralLocalizationFrequency (-1) b eta omega r) gamma (by norm_num)
    have he := spectralComplexSqrt_norm_sq
      (spectralWKBSquaredMomentum 1 (homogeneousSpectralLocalizationFrequency (-1) b eta omega r) gamma)
    exact (le_abs_self _).trans (hl.trans_eq he.symm)
  have hg := (spectralNoTurn_slope_bound b eta omega C R r hb heta hw hC hR hr hL hCR).trans
    (mul_le_mul_of_nonneg_left hnorm hK)
  have hgp : K ≤ 2*p := hlarge.trans (by linarith)
  have ht := mul_le_mul_of_nonneg_right hgp (sq_nonneg p)
  have hg0 : 0 ≤ spectralLiouvilleSlope eta r := by
    have hr0 := hR.trans_le hr
    dsimp only [spectralLiouvilleSlope]
    positivity
  rw [abs_of_nonneg hg0]
  nlinarith

theorem spectralNoTurn_phase_bound (b eta omega C R E P : ℝ)
    (hb : 0 ≤ b) (hw : 0 < omega) (hR : 0 < R) (hRE : R ≤ E)
    (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2)
    (hE : E ≤ P*Real.sqrt (omega/2)) :
    (∫ t in R..E, 1/Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega t)) ≤ P := by
  have hF (t : ℝ) (ht : t ∈ Icc R E) : 0 < homogeneousSpectralLocalizationFrequency (-1) b eta omega t :=
    lt_of_lt_of_le (by positivity) (spectralNoTurn_frequency_lower b eta omega C R t hb hw hR ht.1 hL hCR)
  have hfc : ContinuousOn (fun t => 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency (-1) b eta omega t)) (Icc R E) :=
    continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn (fun t ht =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt (-1) b eta omega t
        (hR.trans_le ht.1)).continuousAt.continuousWithinAt))
      (fun t ht => (Real.sqrt_pos.mpr (hF t ht)).ne')
  have hp : 0 < Real.sqrt (omega/2) := Real.sqrt_pos.mpr (by positivity)
  have hi := intervalIntegral.integral_mono_on hRE (hfc.intervalIntegrable_of_Icc hRE)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 1/Real.sqrt (omega/2)) volume R E)
    (fun t ht => one_div_le_one_div_of_le hp (Real.sqrt_le_sqrt (by
      have hh := spectralNoTurn_frequency_lower b eta omega C R t hb hw hR ht.1 hL hCR
      nlinarith [sq_nonneg t])))
  rw [intervalIntegral.integral_const] at hi
  change (∫ t in R..E, 1/Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega t)) ≤ P
  apply hi.trans
  change (E-R)*(1/Real.sqrt (omega/2)) ≤ P
  calc
    (E-R)*(1/Real.sqrt (omega/2)) = (E-R)/Real.sqrt (omega/2) := by ring
    _ ≤ P := (div_le_iff₀ hp).mpr (by linarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnRemoteSlope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual no-turn frequency has the remote derivative bound used to
compare the prescribed outgoing data with the WKB branch. -/

namespace DefocusingNLS

theorem spectralNoTurn_remote_slope (b eta omega C E : ℝ)
    (hb : 0 ≤ b) (heta : 0 ≤ eta) (hw : 0 < omega) (_hC : 0 ≤ C) (hCw : C ≤ omega)
    (hE : 0 < E) (hEs : E^2 = 256*omega) (hL : eta+99/4 ≤ C*omega) :
    E^2/32 ≤ homogeneousSpectralLocalizationFrequency (-1) b eta omega E ∧
      |spectralLiouvilleSlope eta E| ≤
        4*homogeneousSpectralLocalizationFrequency (-1) b eta omega E/E := by
  let F := homogeneousSpectralLocalizationFrequency (-1) b eta omega E
  have hCE : 2*C ≤ E^2 := by nlinarith
  have hFlo : E^2/16+omega/2 ≤ F :=
    spectralNoTurn_frequency_lower b eta omega C E E hb hw hE le_rfl hL hCE
  have hL2 : eta+99/4 ≤ omega^2 := by nlinarith [mul_le_mul_of_nonneg_right hCw hw.le]
  have hE4 : E^4 = 65536*omega^2 := by
    calc
      _ = (E^2)^2 := by ring
      _ = (256*omega)^2 := by rw [hEs]
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_right hFlo (show 0 ≤ 4*E^2 by positivity)
  have hge : spectralLiouvilleSlope eta E*E^3 = E^4/8+2*(eta+99/4) := by
    dsimp only [spectralLiouvilleSlope]
    field_simp
  have hg0 : 0 ≤ spectralLiouvilleSlope eta E := by
    dsimp only [spectralLiouvilleSlope]
    positivity
  refine ⟨by nlinarith [sq_nonneg E],?_⟩
  rw [abs_of_nonneg hg0]
  apply (mul_le_mul_iff_left₀ (pow_pos hE 3)).mp
  rw [hge]
  have heq : (4*F/E)*E^3 = 4*F*E^2 := by field_simp
  change E^4/8+2*(eta+99/4) ≤ (4*F/E)*E^3
  rw [heq]
  nlinarith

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleRelativeResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrate the residual using the exact derivative of the reciprocal
real momentum and a relative bound for the frequency slope. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_relative_residual (p g e K L : ℝ) (hp : 0 < p) (hg : 0 ≤ g)
    (_hK : 0 ≤ K) (_hL : 0 ≤ L) (hgp : g ≤ K*p^2) (he : |e| ≤ L*g) :
    (5/16 : ℝ)*g^2/p^5+|e|/(4*p^3) ≤ ((5/16)*K+L/4)*(g/p^3) := by
  have hsq : g^2 ≤ K*p^2*g := by nlinarith [mul_le_mul_of_nonneg_right hgp hg]
  calc
    _ ≤ (5/16 : ℝ)*(K*p^2*g)/p^5+(L*g)/(4*p^3) := by
      exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity))
        (div_le_div_of_nonneg_right he (by positivity))
    _ = _ := by field_simp

theorem spectralLiouville_relative_residual_integral
    (h b eta omega gamma R E K : ℝ) (hR : 0 < R) (hRE : R ≤ E)
    (heta : 0 ≤ eta) (hK : 0 ≤ K)
    (hF : ∀ t ∈ Icc R E, 0 < homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hg : ∀ t ∈ Icc R E, spectralLiouvilleSlope eta t ≤
      K*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    (∫ t in R..E, ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖) ≤
        2*((5/16)*K+3/(4*R))/Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega R) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  let p := fun t => Real.sqrt (F t)
  let g := spectralLiouvilleSlope eta
  let B := (5/16 : ℝ)*K+3/(4*R)
  have hB : 0 ≤ B := by dsimp only [B] <;> positivity
  have hFD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt F (g t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (hR.trans_le ht.1)
  have hFc : ContinuousOn F (Icc R E) := fun t ht => (hFD t ht).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc R E) := Real.continuous_sqrt.comp_continuousOn hFc
  have hgc : ContinuousOn g (Icc R E) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  have hp (t : ℝ) (ht : t ∈ Icc R E) : 0 < p t := Real.sqrt_pos.mpr (hF t ht)
  have hg0 (t : ℝ) (ht : t ∈ Icc R E) : 0 ≤ g t := by
    dsimp only [g,spectralLiouvilleSlope]
    have ht0 := hR.trans_le ht.1
    positivity
  have hps (t : ℝ) (ht : t ∈ Icc R E) : (p t)^2 = F t := Real.sq_sqrt (hF t ht).le
  have hbound (t : ℝ) (ht : t ∈ Icc R E) :
      ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖ ≤ B*(g t/(p t)^3) := by
    have he := spectralLiouville_weighted_residual_le 1 h b eta omega gamma t (by norm_num) (hF t ht).ne'
    rw [abs_of_pos (hF t ht)] at he
    apply he.trans
    rw [show B = (5/16 : ℝ)*K+(3/R)/4 by dsimp only [B]; ring]
    apply spectralWKB_relative_residual (p t) (g t) (spectralLiouvilleSecond eta t) K (3/R) (hp t ht) (hg0 t ht) hK (by positivity)
    · simpa only [hps t ht] using hg t ht
    · exact (spectralLiouvilleSecond_relative eta t heta (hR.trans_le ht.1)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hR ht.1) (hg0 t ht))
  have hi : IntervalIntegrable (fun t => g t/(p t)^3) volume R E :=
    (hgc.div (hpc.pow 3) (fun t ht => pow_ne_zero _ (hp t ht).ne')).intervalIntegrable_of_Icc hRE
  have hf := (spectralLiouvilleResidual_continuousOn 1 h b eta omega gamma R E
    (by norm_num) hR (by simpa only [one_mul] using hF)).2
  have hcomp := intervalIntegral.integral_mono_on hRE (hf.intervalIntegrable_of_Icc hRE)
    (hi.const_mul B) hbound
  rw [intervalIntegral.integral_const_mul] at hcomp
  have hInt := spectralWKB_integral_cube R E hRE p g hpc hgc hp
    (fun t ht => (hFD t ⟨ht.1.le,ht.2.le⟩).sqrt (hF t ⟨ht.1.le,ht.2.le⟩).ne')
  rw [hInt] at hcomp
  calc
    _ ≤ B*(2/p R-2/p E) := hcomp
    _ ≤ B*(2/p R) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hB
    _ = _ := by dsimp only [B,p,F] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The full no-turn residual tends to zero in the frequency-dominated case. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem spectralNoTurn_residual_integral (b eta omega gamma C R E : ℝ)
    (hb : 0 ≤ b) (heta : 0 ≤ eta) (hw : 0 < omega) (hC : 0 ≤ C)
    (hR : 0 < R) (hRE : R ≤ E) (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2) :
    (∫ t in R..E, ‖spectralLiouvilleResidual 1 (-1) b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum 1 (-1) b eta omega gamma t‖) ≤
        2*((5/16)*(2/R+4*C/R^3)+3/(4*R))/Real.sqrt (omega/2) := by
  have hF (t : ℝ) (ht : t ∈ Icc R E) :
      0 < homogeneousSpectralLocalizationFrequency (-1) b eta omega t :=
    lt_of_lt_of_le (by positivity) (spectralNoTurn_frequency_lower b eta omega C R t hb hw hR ht.1 hL hCR)
  have hj := spectralLiouville_relative_residual_integral (-1) b eta omega gamma R E
    (2/R+4*C/R^3) hR hRE heta (by positivity) hF
    (fun t ht => spectralNoTurn_slope_bound b eta omega C R t hb heta hw hC hR ht.1 hL hCR)
  apply hj.trans
  apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
  apply Real.sqrt_le_sqrt
  have hlo := spectralNoTurn_frequency_lower b eta omega C R R hb hw hR le_rfl hL hCR
  nlinarith [sq_nonneg R]

theorem spectralNoTurn_residual_tendsto (b eta omega gamma E : ℕ → ℝ) (C R : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ 0 ≤ eta n ∧ R ≤ E n ∧ eta n+99/4 ≤ C*omega n) :
    Tendsto (fun n => ∫ t in R..E n,
      ‖spectralLiouvilleResidual 1 (-1) (b n) (eta n) (omega n) (gamma n) t‖/
        ‖spectralLiouvilleMomentum 1 (-1) (b n) (eta n) (omega n) (gamma n) t‖) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n => Real.sqrt (omega n/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hw.atTop_div_const (by norm_num))
  have hbound := (tendsto_inv_atTop_zero.comp hroot).const_mul
    (2*((5/16 : ℝ)*(2/R+4*C/R^3)+3/(4*R)))
  have hbound' : Tendsto (fun n =>
      2*((5/16 : ℝ)*(2/R+4*C/R^3)+3/(4*R))/Real.sqrt (omega n/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using hbound
  apply squeeze_zero' _ _ hbound'
  · filter_upwards [hdata] with n hn
    exact intervalIntegral.integral_nonneg hn.2.2.1 (fun t _ => by positivity)
  · filter_upwards [hdata,hw.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hwn
    exact spectralNoTurn_residual_integral (b n) (eta n) (omega n) (gamma n) C R (E n)
      hn.1 hn.2.1 hwn hC hR hn.2.2.1 hn.2.2.2 hCR

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The prescribed outgoing data follow a single WKB branch throughout
the actual frequency-dominated, no-turn channel. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralNoTurn_outgoing_branch_error
    (b eta omega gamma C R E : ℝ)
    (hb : 0 ≤ b) (heta : 0 ≤ eta) (hw : 0 < omega) (hC : 0 ≤ C) (hCw : C ≤ omega)
    (hR : 0 < R) (hRE : R ≤ E) (hE : 0 < E) (hEs : E^2 = 256*omega)
    (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2)
    (hgamma : |gamma| ≤ 8) (hEbound : E ≤ 32*Real.sqrt (omega/2))
    (hlarge : 2/R+4*C/R^3 ≤ 2*Real.sqrt (omega/2))
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hqE : q E = spectralOscillatoryData (-1)
      (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega E))))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency (-1) b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    let p := spectralLiouvilleMomentum 1 (-1) b eta omega gamma
    let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
    let D := spectralWKBFrame R (-Complex.I) p v
    let B := (5/2 : ℝ)*Real.exp 256
    let J := 2*((5/16)*(2/R+4*C/R^3)+3/(4*R))/Real.sqrt (omega/2)
    spectralShellNorm (Real.sqrt ‖p R‖) (q R-((q E).1/(D E).1) • D R) ≤
      (2*(B^2)^2*Real.exp (B^2*J)*J)*spectralShellNorm (Real.sqrt ‖p E‖) (q E)+
        B^2*((32*|gamma|+8)/E^2) := by
  have hF (t : ℝ) (ht : t ∈ Icc R E) :
      0 < homogeneousSpectralLocalizationFrequency (-1) b eta omega t :=
    lt_of_lt_of_le (by positivity) (spectralNoTurn_frequency_lower b eta omega C R t hb hw hR ht.1 hL hCR)
  have hsmall (t : ℝ) (ht : t ∈ Icc R E) := spectralNoTurn_derivative_small
    b eta omega gamma C R t hb heta hw hC hR ht.1 hL hCR hlarge
  have hphase := spectralNoTurn_phase_bound b eta omega C R E 32 hb hw hR hRE hL hCR hEbound
  have hp := spectralLiouville_positive_phase_bound (-1) b eta omega gamma R E 32 hR hRE
    (-Complex.I) (by simp only [norm_neg,Complex.norm_I]) (by simp only [Complex.neg_re,Complex.I_re,neg_zero]) hF hphase
  have hp' (t : ℝ) (ht : t ∈ Icc R E) :
      |(spectralWKBPhase R (-Complex.I) (spectralLiouvilleMomentum 1 (-1) b eta omega gamma) t).re| ≤ 256 :=
    (hp t ht).trans (by linarith)
  have hj := spectralNoTurn_residual_integral b eta omega gamma C R E hb heta hw hC hR hRE hL hCR
  obtain ⟨hFar,hgFar⟩ := spectralNoTurn_remote_slope b eta omega C E hb heta hw hC hCw hE hEs hL
  have hb := spectralLiouville_outgoing_branch_error (-1) b eta omega gamma R E 256
    (2*((5/16)*(2/R+4*C/R^3)+3/(4*R))/Real.sqrt (omega/2))
    (by norm_num) hR hRE hE (by simpa only [one_mul] using hF) hsmall
    (by simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using hp')
    hj hFar hgFar q hq hqE hODE
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit no-turn branch error vanishes with the escaping imaginary
spectral parameter. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralNoTurn_branch_error_tendsto (omega E : ℕ → ℝ) (C R : ℝ)
    (hw : Tendsto omega atTop atTop) (hE : Tendsto E atTop atTop) :
    Tendsto (fun n => spectralNoTurnBranchError C R (omega n) (E n)) atTop (𝓝 0) := by
  let B : ℝ := (5/2)*Real.exp 256
  have hroot : Tendsto (fun n => Real.sqrt (omega n/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hw.atTop_div_const (by norm_num))
  have hj : Tendsto (fun n => spectralNoTurnResidualBound C R (omega n)) atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_zero.comp hroot).const_mul
      (2*((5/16 : ℝ)*(2/R+4*C/R^3)+3/(4*R)))
    convert ht using 1
    · funext n
      dsimp only [spectralNoTurnResidualBound,Function.comp_def]
      ring
    · rw [mul_zero]
  have he : Tendsto (fun n => (E n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hE
  have ht := (((Real.continuous_exp.tendsto _).comp (hj.const_mul (B^2))).mul hj).const_mul (6*(B^2)^2)
  have hs := (he.pow 2).const_mul (B^2*264)
  convert ht.add hs using 1
  · funext n
    dsimp only [spectralNoTurnBranchError,B,Function.comp_def]
    ring
  · simp only [mul_zero,Real.exp_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero]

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnRemote
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! In the bounded angular-ratio regime, the remote radius is comparable
to the square root of the imaginary spectral parameter. -/

namespace DefocusingNLS

theorem spectralNoTurn_remote (ell : ℕ) (omega C R E : ℝ)
    (hC : 0 ≤ C) (hw : C+2 ≤ omega) (hR : 0 < R) (hRw : R^2 ≤ omega)
    (hL : (ell : ℝ)*(ell+10)+99/4 ≤ C*omega)
    (hE : 0 < E) (hEs : E^2 = 256*max ((ell : ℝ)+1) omega) :
    R ≤ E ∧ E ≤ 32*Real.sqrt (omega/2) := by
  have hwp : 0 < omega := by linarith
  have hell : 0 ≤ (ell : ℝ) := Nat.cast_nonneg ell
  have hdom : (ell : ℝ)+1 ≤ omega := by
    by_contra hn
    have hgt : omega-1 < (ell : ℝ) := by linarith
    have hsq : (omega-1)^2 < (ell : ℝ)^2 := by nlinarith
    have hnon := mul_nonneg hwp.le (sub_nonneg.mpr hw)
    nlinarith
  rw [max_eq_right hdom] at hEs
  have hroot : (Real.sqrt (omega/2))^2 = omega/2 := Real.sq_sqrt (by positivity)
  have hr0 := Real.sqrt_nonneg (omega/2)
  constructor
  · nlinarith [sq_nonneg R]
  · nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnEventual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! All numerical prerequisites for the no-turn outgoing comparison hold
eventually for the actual frequency-dominated parameter sequence. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralNoTurn_eventual_data
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ) (C R : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ |gamma n| ≤ 8 ∧ 0 < E n ∧
      (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    (Tendsto E atTop atTop) ∧ ∀ᶠ n in atTop,
      0 < omega n ∧ C ≤ omega n ∧ R ≤ E n ∧
      (E n)^2 = 256*omega n ∧ E n ≤ 32*Real.sqrt (omega n/2) ∧
      2/R+4*C/R^3 ≤ 2*Real.sqrt (omega n/2) ∧
      spectralNoTurnBranchError C R (omega n) (E n) ≤ Real.exp (-256)/2 := by
  have hE : Tendsto E atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (Real.tendsto_sqrt_atTop.comp hw)
    filter_upwards [hdata,hw.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hwn
    have he := hn.2.2.2.2
    have hm : omega n ≤ max ((ell n : ℝ)+1) (omega n) := le_max_right _ _
    have hs := Real.sq_sqrt hwn.le
    have hs0 := Real.sqrt_nonneg (omega n)
    change Real.sqrt (omega n) ≤ E n
    nlinarith [hn.2.2.1]
  have herr := spectralNoTurn_branch_error_tendsto omega E C R hw hE
  have hroot : Tendsto (fun n => Real.sqrt (omega n/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hw.atTop_div_const (by norm_num))
  refine ⟨hE,?_⟩
  filter_upwards [hdata,hw.eventually (eventually_ge_atTop (C+2)),
    hw.eventually (eventually_ge_atTop (R^2)),
    hroot.eventually (eventually_ge_atTop ((2/R+4*C/R^3)/2)),
    herr.eventually (gt_mem_nhds (half_pos (Real.exp_pos (-256))))]
    with n hn hcn hrn hkn hen
  have hwn : 0 < omega n := by linarith
  have hdom : (ell n : ℝ)+1 ≤ omega n := by
    by_contra hh
    have hgt : omega n-1 < (ell n : ℝ) := by linarith
    have hell : 0 ≤ (ell n : ℝ) := Nat.cast_nonneg _
    have hsq : (omega n-1)^2 < (ell n : ℝ)^2 := by nlinarith
    have hm := mul_nonneg hwn.le (sub_nonneg.mpr hcn)
    nlinarith [hn.2.2.2.1]
  have he := spectralNoTurn_remote (ell n) (omega n) C R (E n) hC hcn hR hrn
    hn.2.2.2.1 hn.2.2.1 hn.2.2.2.2
  exact ⟨hwn,by linarith,he.1,by simpa only [max_eq_right hdom] using hn.2.2.2.2,
    he.2,by linarith,hen.le⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex momentum weight and the real outgoing normalization are
uniformly comparable at a positive-frequency remote endpoint. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_weight_comparable (x gamma : ℝ) (hx : 0<x) (hg : |gamma|≤x) :
    Real.sqrt (Real.sqrt x)≤Real.sqrt ‖Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))‖ ∧
    Real.sqrt ‖Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))‖≤2*Real.sqrt (Real.sqrt x) := by
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))
  have hlo : Real.sqrt x≤‖p‖ := by
    simpa only [spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,abs_of_pos hx] using
      spectralWKBSqrt_frequency_lower 1 x gamma (by norm_num)
  have hZ : ‖(x : ℂ)+Complex.I*(gamma : ℂ)‖≤2*x := by
    have hh := norm_add_le (x : ℂ) (Complex.I*(gamma : ℂ))
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,norm_mul,Complex.norm_I,one_mul] at hh
    linarith
  have hp2 : ‖p‖^2≤2*x := (spectralComplexSqrt_norm_sq _).trans_le hZ
  have hxs : (Real.sqrt x)^2=x := Real.sq_sqrt hx.le
  have hpup : ‖p‖≤2*Real.sqrt x := by nlinarith [norm_nonneg p,Real.sqrt_nonneg x]
  refine ⟨Real.sqrt_le_sqrt hlo,?_⟩
  have hK := Real.sq_sqrt (norm_nonneg p)
  have hk := Real.sq_sqrt (Real.sqrt_nonneg x)
  nlinarith [Real.sqrt_nonneg ‖p‖,Real.sqrt_nonneg (Real.sqrt x)]

theorem spectralOscillatoryData_complex_norm (h x gamma : ℝ) (hh : h^2=1)
    (hx : 0<x) (hg : |gamma|≤x) :
    spectralShellNorm (Real.sqrt ‖Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))‖)
      (spectralOscillatoryData h (Real.sqrt (Real.sqrt x)))≤3 := by
  obtain ⟨hl,hu⟩ := spectralComplexSqrt_weight_comparable x gamma hx hg
  exact spectralOscillatoryData_norm_le_three h _ _ hh
    (Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)) hl hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBBranchAmplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coefficient selected by the terminal first coordinate stays away
from zero under a bounded oscillatory action. -/

open Set
namespace DefocusingNLS

theorem spectralWKB_branch_amplitude
    (R E B kR kE : ℝ) (hRE : R ≤ E) (chi : ℂ) (hchi : ‖chi‖ = 1)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hp0 : ∀ t ∈ Icc R E, p t ≠ 0)
    (hpD : ∀ t ∈ Ioo R E, HasDerivAt p (v t) t)
    (hkR : 0 < kR) (hkE : 0 < kE) (hkRp : kR^2 = ‖p R‖) (hkEp : kE^2 = ‖p E‖)
    (hsmall : ‖v R‖ ≤ ‖p R‖^2)
    (hphase : |(spectralWKBPhase R chi p E).re| ≤ B)
    (x : ℂ) (hxlo : 1 ≤ kE*‖x‖) (hxhi : kE*‖x‖ ≤ 2) :
    let z := x/(spectralWKBFrame R chi p v E).1
    Real.exp (-B) ≤ ‖z‖ ∧ ‖z‖ ≤ 2*Real.exp B ∧
      spectralShellNorm kR (z • spectralWKBFrame R chi p v R) ≤ 5*Real.exp B := by
  dsimp only
  have hvE := spectralWKBFrame_value_norm R E hRE chi p v hp hv hp0 hpD kE E hkE hkEp ⟨hRE,le_rfl⟩
  obtain ⟨hzlo,hzhi⟩ := spectralFrame_amplitude_bounds kE (spectralWKBPhase R chi p E).re B x
    (spectralWKBFrame R chi p v E).1 hkE hvE hphase hxlo hxhi
  refine ⟨hzlo,hzhi,?_⟩
  have hDr : spectralShellNorm kR (spectralWKBFrame R chi p v R) ≤ 5/2 := by
    rw [spectralWKBFrame_initial]
    simpa only [Complex.zero_re,Real.exp_zero,mul_one] using
      spectralWKBState_shell_bound chi (p R) (v R) (spectralWKBInitialAmplitude (p R)) 0
        kR hkR hkRp (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩))
        hchi.le hsmall
  rw [spectralShellNorm_smul]
  calc
    _ ≤ (2*Real.exp B)*(5/2) := mul_le_mul hzhi hDr
      (spectralShellNorm_nonneg kR hkR.le _) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleBranchData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value normalization and slope size of the branch selected by the
actual oscillatory terminal data. -/

open Set
namespace DefocusingNLS

theorem spectralLiouville_outgoing_branch_data
    (h b eta omega gamma R E Bnd : ℝ) (hh : h^2 = 1) (hR : 0 < R) (hRE : R ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : |spectralLiouvilleSlope eta R| ≤
      2*‖spectralLiouvilleMomentum 1 h b eta omega gamma R‖^3)
    (hphase : |(spectralWKBPhase R ((h : ℂ)*Complex.I)
      (spectralLiouvilleMomentum 1 h b eta omega gamma) E).re| ≤ Bnd)
    (hgamma : |gamma| ≤ homogeneousSpectralLocalizationFrequency h b eta omega E) :
    let p := spectralLiouvilleMomentum 1 h b eta omega gamma
    let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
    let D := spectralWKBFrame R ((h : ℂ)*Complex.I) p v
    let x := spectralOscillatoryData h
      (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E)))
    let z := x.1/(D E).1
    (Real.exp (-Bnd) ≤ ‖z‖ ∧ ‖z‖ ≤ 2*Real.exp Bnd) ∧
      Real.sqrt ‖p R‖*‖(D R).1‖ = 1 ∧
      ‖homogeneousSpectralWKBLog ((h : ℂ)*Complex.I) (p R) (v R)‖ ≤ (3/2 : ℝ)*‖p R‖ := by
  dsimp only
  let p := spectralLiouvilleMomentum 1 h b eta omega gamma
  let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
  let k := fun t => Real.sqrt ‖p t‖
  let chi := (h : ℂ)*Complex.I
  let D := spectralWKBFrame R chi p v
  let x := spectralOscillatoryData h
    (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E)))
  let z := x.1/(D E).1
  have hRI : R ∈ Icc R E := ⟨le_rfl,hRE⟩
  have hEI : E ∈ Icc R E := ⟨hRE,le_rfl⟩
  have hk (t : ℝ) (ht : t ∈ Icc R E) : 0 < k t := by
    apply Real.sqrt_pos.mpr
    apply lt_of_lt_of_le (Real.sqrt_pos.mpr (hF t ht))
    simpa only [p,spectralLiouvilleMomentum,abs_of_pos (hF t ht)] using
      spectralWKBSqrt_frequency_lower 1 (homogeneousSpectralLocalizationFrequency h b eta omega t)
        gamma (by norm_num)
  have hpn (t : ℝ) (ht : t ∈ Icc R E) : p t ≠ 0 :=
    norm_pos_iff.mp ((Real.sqrt_pos.mp (hk t ht)))
  have hpD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt p (v t) t := by
    simpa only [Complex.ofReal_one,one_mul] using
      spectralLiouvilleMomentum_hasDerivAt 1 h b eta omega gamma t (hR.trans_le ht.1)
        (by simpa only [one_mul] using hF t ht)
  have hp : ContinuousOn p (Icc R E) := fun t ht => (hpD t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc R E) := by
    apply (Complex.continuous_ofReal.comp_continuousOn (show ContinuousOn (spectralLiouvilleSlope eta) (Icc R E) from
      fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (hR.trans_le ht.1)).continuousAt.continuousWithinAt)).div
      (continuousOn_const.mul hp)
    exact fun t ht => mul_ne_zero (by norm_num) (hpn t ht)
  have hkp (t : ℝ) : (k t)^2 = ‖p t‖ := Real.sq_sqrt (norm_nonneg _)
  have hchi : ‖chi‖ = 1 := by
    have hhabs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
    simp only [chi,norm_mul,Complex.norm_real,Real.norm_eq_abs,hhabs,Complex.norm_I,mul_one]
  have hvs : ‖v R‖ ≤ ‖p R‖^2 := by
    have hnp : 0 < ‖p R‖ := norm_pos_iff.mpr (hpn R hRI)
    dsimp only [v]
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0 < 2*‖p R‖)).mpr
    nlinarith
  have hEpos := hF E hEI
  have hkr : 0 < Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hEpos)
  have hweights := spectralComplexSqrt_weight_comparable
    (homogeneousSpectralLocalizationFrequency h b eta omega E) gamma hEpos hgamma
  have hxnorm : ‖x.1‖ = (Real.sqrt (Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega E)))⁻¹ := by
    simp only [x,spectralOscillatoryData,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hkr]
  have hxl : 1 ≤ k E*‖x.1‖ := by
    rw [hxnorm,← div_eq_mul_inv]
    apply (le_div_iff₀ hkr).mpr
    simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,k,one_mul] using hweights.1
  have hxu : k E*‖x.1‖ ≤ 2 := by
    rw [hxnorm,← div_eq_mul_inv]
    apply (div_le_iff₀ hkr).mpr
    simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,k] using hweights.2
  obtain ⟨hzlo,hzhi,_hzb⟩ := spectralWKB_branch_amplitude R E Bnd (k R) (k E) hRE chi hchi p v hp hv hpn
    (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩) (hk R hRI) (hk E hEI) (hkp R) (hkp E)
    hvs hphase x.1 hxl hxu
  have hDn := spectralWKBFrame_value_norm R E hRE chi p v hp hv hpn
    (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩) (k R) R (hk R hRI) (hkp R) hRI
  have hDnorm : k R*‖(D R).1‖ = 1 := by
    simpa only [D,spectralWKBPhase,intervalIntegral.integral_same,mul_zero,
      Complex.zero_re,Real.exp_zero] using hDn
  refine ⟨⟨hzlo,hzhi⟩,hDnorm,?_⟩
  have hpR : 0 < ‖p R‖ := norm_pos_iff.mpr (hpn R hRI)
  change ‖chi*p R-v R/(2*p R)‖ ≤ (3/2 : ℝ)*‖p R‖
  calc
    _ ≤ ‖chi*p R‖+‖v R/(2*p R)‖ := norm_sub_le _ _
    _ = ‖p R‖+‖v R‖/(2*‖p R‖) := by
      rw [norm_mul,hchi,one_mul,norm_div,norm_mul,Complex.norm_ofNat]
    _ ≤ ‖p R‖+‖p R‖^2/(2*‖p R‖) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hvs (by positivity))
    _ = _ := by field_simp <;> norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnValue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A small explicit no-turn error gives a uniform nonzero outgoing value
and controls its logarithmic slope. -/

open Set
namespace DefocusingNLS

theorem spectralNoTurn_outgoing_value
    (b eta omega gamma C R E : ℝ)
    (hb : 0 ≤ b) (heta : 0 ≤ eta) (hw : 0 < omega) (hC : 0 ≤ C) (hCw : C ≤ omega)
    (hR : 0 < R) (hRE : R ≤ E) (hE : 0 < E) (hEs : E^2 = 256*omega)
    (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2)
    (hgamma : |gamma| ≤ 8) (hEbound : E ≤ 32*Real.sqrt (omega/2))
    (hlarge : 2/R+4*C/R^3 ≤ 2*Real.sqrt (omega/2))
    (hgF : |gamma| ≤ homogeneousSpectralLocalizationFrequency (-1) b eta omega E)
    (herrSmall : spectralNoTurnBranchError C R omega E ≤ Real.exp (-256)/2)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hqE : q E = spectralOscillatoryData (-1)
      (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega E))))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency (-1) b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    let p := spectralLiouvilleMomentum 1 (-1) b eta omega gamma R
    let L := homogeneousSpectralWKBLog (-Complex.I) p ((spectralLiouvilleSlope eta R : ℂ)/(2*p))
    Real.exp (-256)/2 ≤ Real.sqrt ‖p‖*‖(q R).1‖ ∧ (q R).1 ≠ 0 ∧
      ‖(q R).2/(q R).1-L‖ ≤
        (5*spectralNoTurnBranchError C R omega E/Real.exp (-256))*‖p‖ := by
  let p := spectralLiouvilleMomentum 1 (-1) b eta omega gamma
  let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
  let D := spectralWKBFrame R (-Complex.I) p v
  let z := (q E).1/(D E).1
  let k := Real.sqrt ‖p R‖
  let err := spectralNoTurnBranchError C R omega E
  have hF (t : ℝ) (ht : t ∈ Icc R E) :
      0 < homogeneousSpectralLocalizationFrequency (-1) b eta omega t :=
    lt_of_lt_of_le (by positivity) (spectralNoTurn_frequency_lower b eta omega C R t hb hw hR ht.1 hL hCR)
  have hsm (t : ℝ) (ht : t ∈ Icc R E) := spectralNoTurn_derivative_small b eta omega gamma C R t
    hb heta hw hC hR ht.1 hL hCR hlarge
  have hp := spectralLiouville_positive_phase_bound (-1) b eta omega gamma R E 32 hR hRE
    (-Complex.I) (by simp only [norm_neg,Complex.norm_I])
    (by simp only [Complex.neg_re,Complex.I_re,neg_zero]) hF
    (spectralNoTurn_phase_bound b eta omega C R E 32 hb hw hR hRE hL hCR hEbound)
  have hdat := spectralLiouville_outgoing_branch_data (-1) b eta omega gamma R E 256
    (by norm_num) hR hRE hF (hsm R ⟨le_rfl,hRE⟩)
    (by simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using
      (hp E ⟨hRE,le_rfl⟩).trans (by linarith : |gamma| *32 ≤ 256)) hgF
  have hz : Real.exp (-256) ≤ ‖z‖ := by
    simpa only [z,hqE,D,p,v,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using hdat.1.1
  have hDn : k*‖(D R).1‖ = 1 := by
    simpa only [D,k,p,v,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using hdat.2.1
  have hLn : ‖homogeneousSpectralWKBLog (-Complex.I) (p R) (v R)‖ ≤ (3/2 : ℝ)*k^2 := by
    rw [Real.sq_sqrt (norm_nonneg _)]
    simpa only [p,v,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using hdat.2.2
  have hNE : spectralShellNorm (Real.sqrt ‖p E‖) (q E) ≤ 3 := by
    rw [hqE]
    simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul] using
      spectralOscillatoryData_complex_norm (-1) (homogeneousSpectralLocalizationFrequency (-1) b eta omega E)
        gamma (by norm_num) (hF E ⟨hRE,le_rfl⟩) hgF
  have he := spectralNoTurn_outgoing_branch_error b eta omega gamma C R E hb heta hw hC hCw
    hR hRE hE hEs hL hCR hgamma hEbound hlarge q hq hqE hODE
  have hJ : 0 ≤ spectralNoTurnResidualBound C R omega := by
    dsimp only [spectralNoTurnResidualBound]
    positivity
  let B0 : ℝ := (5/2)*Real.exp 256
  let J0 := spectralNoTurnResidualBound C R omega
  change spectralShellNorm k (q R-z • D R) ≤
    (2*(B0^2)^2*Real.exp (B0^2*J0)*J0)*spectralShellNorm (Real.sqrt ‖p E‖) (q E)+
      B0^2*((32*|gamma|+8)/E^2) at he
  have hc0 : 0 ≤ 2*(B0^2)^2*Real.exp (B0^2*J0)*J0 := by
    dsimp only [J0]
    positivity
  have hmismatch : B0^2*((32*|gamma|+8)/E^2) ≤ B0^2*(264/E^2) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg E)) (sq_nonneg B0)
  have herr : spectralShellNorm k (q R-z • D R) ≤ err := by
    apply he.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hNE hc0) hmismatch).trans_eq
    dsimp only [err,spectralNoTurnBranchError,B0,J0]
    ring
  have he0 : 0 ≤ err := (spectralShellNorm_nonneg k (Real.sqrt_nonneg _) _).trans herr
  have hk : 0 < k := spectralLiouville_norm_weight_pos 1 (-1) b eta omega gamma R
    (by norm_num) (hF R ⟨le_rfl,hRE⟩).ne'
  obtain ⟨hval,hq0⟩ := spectralBranch_value_lower k (Real.exp (-256)) err hk (Real.exp_pos _)
    herrSmall (q R) (D R) z hDn hz herr
  have hlog := (spectralBranch_logarithmic_bound k (3/2) (Real.exp (-256)) err hk (by norm_num)
    (Real.exp_pos _) he0 herrSmall (q R) (D R) z
    (homogeneousSpectralWKBLog (-Complex.I) (p R) (v R)) hDn hz rfl hLn herr).2
  refine ⟨hval,hq0,?_⟩
  convert hlog using 1
  all_goals try with_reducible_and_instances rfl
  rw [show 2*(1+(3/2 : ℝ)) = 5 by norm_num,Real.sq_sqrt (norm_nonneg _)]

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

theorem spectralScalarReflect_continuous (a b : ℝ) (q : ℝ → ℂ × ℂ) (hq : Continuous q) :
    Continuous (spectralScalarReflect a b q) := by
  have hc : Continuous (fun r => q (a+b-r)) := hq.comp (continuous_const.sub continuous_id)
  exact hc.fst.prodMk hc.snd.neg

theorem spectralScalar_terminal_exists (a b : ℝ) (hab : a≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q b=x ∧
      ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField (V r) (q r)) r := by
  let W := fun t : ℝ => V (a+b-t)
  have hW : ContinuousOn W (Icc a b) := hV.comp
    (continuous_const.sub continuous_id).continuousOn (by
      intro t ht
      constructor <;> linarith [ht.1,ht.2])
  obtain ⟨z,hz,hza,hzd⟩ := spectralScalar_local_exists a b hab W hW (x.1,-x.2)
  refine ⟨spectralScalarReflect a b z,spectralScalarReflect_continuous a b z hz,?_,?_⟩
  · simp only [spectralScalarReflect,add_sub_cancel_right,hza,neg_neg,Prod.mk.eta]
  · intro r hr
    have hrr : a+b-r ∈ Icc a b := by constructor <;> linarith [hr.1,hr.2]
    have hh := spectralScalarReflect_hasDerivAt a b r z (W (a+b-r)) (hzd _ hrr)
    have he : W (a+b-r)=V r := by dsimp only [W]; congr 1; ring
    simpa only [he] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar outgoing comparison solution is constructed from its exact
remote Cauchy data, including the normalized flux and size. -/

open Set
namespace DefocusingNLS

theorem spectralLiouville_outgoing_exists (h b eta omega gamma R E : ℝ)
    (hh : h^2=1) (hR : 0<R) (hRE : R≤E)
    (hF : 0<homogeneousSpectralLocalizationFrequency h b eta omega E)
    (hgamma : |gamma|≤homogeneousSpectralLocalizationFrequency h b eta omega E) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧
      q E=spectralOscillatoryData h
        (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E))) ∧
      spectralScalarFlux (q E)=h ∧
      spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma E‖) (q E)≤3 ∧
      ∀ t ∈ Icc R E, HasDerivAt q
        (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
          Complex.I*(gamma : ℂ)) (q t)) t := by
  let V := fun t => (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)
  let k := Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E))
  have hk : 0<k := Real.sqrt_pos.2 (Real.sqrt_pos.2 hF)
  have hV : ContinuousOn V (Icc R E) := by
    apply ContinuousOn.add _ continuousOn_const
    apply Complex.continuous_ofReal.comp_continuousOn
    intro t ht
    exact (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨q,hq,hqE,hqD⟩ := spectralScalar_terminal_exists R E hRE V hV (spectralOscillatoryData h k)
  refine ⟨q,hq,hqE,?_,?_,hqD⟩
  · rw [hqE]
    exact spectralOscillatoryData_flux h k hk.ne'
  · rw [hqE]
    simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul] using
      spectralOscillatoryData_complex_norm h
        (homogeneousSpectralLocalizationFrequency h b eta omega E) gamma hh hF hgamma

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLogarithmicRatio
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalize a logarithmic derivative error by the complex momentum. -/

namespace DefocusingNLS

theorem spectralLogarithmicRatio_bound (p z g chi : ℂ) (eps K : ℝ)
    (hp : p ≠ 0) (_hK : 0 ≤ K)
    (hz : ‖z-(chi*p-g/(4*p^2))‖ ≤ eps*‖p‖)
    (hg : ‖g‖ ≤ K*‖p‖^2) :
    ‖z/p-chi‖ ≤ eps+K/(4*‖p‖) := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have he : z/p-chi = (z-(chi*p-g/(4*p^2)))/p-g/(4*p^3) := by field_simp <;> ring
  rw [he]
  calc
    _ ≤ ‖(z-(chi*p-g/(4*p^2)))/p‖+‖g/(4*p^3)‖ := norm_sub_le _ _
    _ = ‖z-(chi*p-g/(4*p^2))‖/‖p‖+‖g‖/(4*‖p‖^3) := by
      simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    _ ≤ eps*‖p‖/‖p‖+(K*‖p‖^2)/(4*‖p‖^3) :=
      add_le_add (div_le_div_of_nonneg_right hz hp0.le)
        (div_le_div_of_nonneg_right hg (by positivity))
    _ = _ := by field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnLogarithmic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The no-turn logarithmic slope approaches the negative imaginary branch,
with an explicit error that vanishes with the spectral parameter. -/

open Set
namespace DefocusingNLS

theorem spectralNoTurn_outgoing_logarithmic_bound
    (b eta omega gamma C R E : ℝ)
    (hb : 0 ≤ b) (heta : 0 ≤ eta) (hw : 0 < omega) (hC : 0 ≤ C) (hCw : C ≤ omega)
    (hR : 0 < R) (hRE : R ≤ E) (hE : 0 < E) (hEs : E^2 = 256*omega)
    (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2)
    (hgamma : |gamma| ≤ 8) (hEbound : E ≤ 32*Real.sqrt (omega/2))
    (hlarge : 2/R+4*C/R^3 ≤ 2*Real.sqrt (omega/2))
    (hgF : |gamma| ≤ homogeneousSpectralLocalizationFrequency (-1) b eta omega E)
    (herrSmall : spectralNoTurnBranchError C R omega E ≤ Real.exp (-256)/2)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hqE : q E = spectralOscillatoryData (-1)
      (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega E))))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency (-1) b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    let p := spectralLiouvilleMomentum 1 (-1) b eta omega gamma R
    (q R).1 ≠ 0 ∧ ‖((q R).2/(q R).1)/p+Complex.I‖ ≤
      5*spectralNoTurnBranchError C R omega E/Real.exp (-256)+
        (2/R+4*C/R^3)/(4*‖p‖) := by
  let p := spectralLiouvilleMomentum 1 (-1) b eta omega gamma R
  let K := 2/R+4*C/R^3
  let eps := 5*spectralNoTurnBranchError C R omega E/Real.exp (-256)
  obtain ⟨_hval,hq0,hlog⟩ := spectralNoTurn_outgoing_value b eta omega gamma C R E hb heta hw hC hCw
    hR hRE hE hEs hL hCR hgamma hEbound hlarge hgF herrSmall q hq hqE hODE
  have hFlo := spectralNoTurn_frequency_lower b eta omega C R R hb hw hR le_rfl hL hCR
  have hF : 0 < homogeneousSpectralLocalizationFrequency (-1) b eta omega R :=
    lt_of_lt_of_le (by positivity) hFlo
  have hp0 : p ≠ 0 := norm_pos_iff.mp
    ((Real.sqrt_pos.mpr (by positivity : 0 < omega/2)).trans_le
      (spectralNoTurn_momentum_lower b eta omega gamma C R R hb hw hR le_rfl hL hCR))
  have hnorm : homogeneousSpectralLocalizationFrequency (-1) b eta omega R ≤ ‖p‖^2 := by
    have hl := spectralWKBSquaredMomentum_norm_lower 1
      (homogeneousSpectralLocalizationFrequency (-1) b eta omega R) gamma (by norm_num)
    have he := spectralComplexSqrt_norm_sq
      (spectralWKBSquaredMomentum 1 (homogeneousSpectralLocalizationFrequency (-1) b eta omega R) gamma)
    exact (le_abs_self _).trans (hl.trans_eq he.symm)
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  have hg : ‖(spectralLiouvilleSlope eta R : ℂ)‖ ≤ K*‖p‖^2 := by
    have hg0 : 0 ≤ spectralLiouvilleSlope eta R := by dsimp only [spectralLiouvilleSlope] <;> positivity
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg0]
    exact (spectralNoTurn_slope_bound b eta omega C R R hb heta hw hC hR le_rfl hL hCR).trans
      (mul_le_mul_of_nonneg_left hnorm hK)
  have heq : homogeneousSpectralWKBLog (-Complex.I) p ((spectralLiouvilleSlope eta R : ℂ)/(2*p)) =
      (-Complex.I)*p-(spectralLiouvilleSlope eta R : ℂ)/(4*p^2) := by
    dsimp only [homogeneousSpectralWKBLog]
    field_simp
    ring
  change ‖(q R).2/(q R).1-homogeneousSpectralWKBLog (-Complex.I) p
    ((spectralLiouvilleSlope eta R : ℂ)/(2*p))‖ ≤ eps*‖p‖ at hlog
  rw [heq] at hlog
  have hh := spectralLogarithmicRatio_bound p ((q R).2/(q R).1)
    (spectralLiouvilleSlope eta R : ℂ) (-Complex.I) eps K hp0 hK hlog hg
  exact ⟨hq0,by simpa only [sub_neg_eq_add] using hh⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPositiveMomentum
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Conversion from complex momentum to the positive real frequency. -/

namespace DefocusingNLS

theorem spectralPositiveMomentum_ratio_error (x gamma eps : ℝ) (z : ℂ)
    (hx : 0 < x) (hgamma : |gamma| ≤ x) (heps : 0 ≤ eps)
    (hz : ‖z/Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))+Complex.I‖ ≤ eps) :
    ‖z/(Real.sqrt x : ℂ)+Complex.I‖ ≤ 2*eps+|gamma|/x := by
  let s := Real.sqrt x
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hs2 : s^2 = x := Real.sq_sqrt hx.le
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hp : p ≠ 0 := spectralComplexSqrt_ne_zero _ (by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_self,add_zero,Complex.zero_re] at hh
    exact hx.ne' hh)
  have happrox : ‖p-(s : ℂ)‖ ≤ |gamma|/s := spectralComplexSqrt_approx x gamma hx
  have hnorms : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have hquot : |gamma|/s ≤ s := (div_le_iff₀ hs).mpr (by nlinarith)
  have hpn : ‖p‖ ≤ 2*s := by
    have hh := norm_add_le (p-(s : ℂ)) (s : ℂ)
    rw [sub_add_cancel,hnorms] at hh
    linarith
  have hdecomp : z/(s : ℂ)+Complex.I =
      (z/p+Complex.I)*(p/(s : ℂ))+Complex.I*((s : ℂ)-p)/(s : ℂ) := by
    field_simp
    ring
  rw [hdecomp]
  calc
    _ ≤ ‖(z/p+Complex.I)*(p/(s : ℂ))‖+‖Complex.I*((s : ℂ)-p)/(s : ℂ)‖ := norm_add_le _ _
    _ = ‖z/p+Complex.I‖*(‖p‖/s)+‖p-(s : ℂ)‖/s := by
      rw [norm_mul,norm_div,norm_div,norm_mul,Complex.norm_I,one_mul,hnorms,norm_sub_rev (s : ℂ)]
    _ ≤ eps*(2*s/s)+(|gamma|/s)/s := by
      apply add_le_add
      · exact mul_le_mul hz (div_le_div_of_nonneg_right hpn hs.le) (by positivity) heps
      · exact div_le_div_of_nonneg_right happrox hs.le
    _ = 2*eps+|gamma|/x := by
      rw [← hs2]
      field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnSlopeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The no-turn channel has the precise outgoing slope in the paper's real
frequency normalization, for every normalized terminal solution. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralNoTurn_real_error_tendsto (omega E : ℕ → ℝ) (C R : ℝ)
    (hw : Tendsto omega atTop atTop) (hE : Tendsto E atTop atTop) :
    Tendsto (fun n => spectralNoTurnRealError C R (omega n) (E n)) atTop (𝓝 0) := by
  have he := spectralNoTurn_branch_error_tendsto omega E C R hw hE
  have hs : Tendsto (fun n => (Real.sqrt (omega n/2))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (hw.atTop_div_const (by norm_num)))
  have hi := tendsto_inv_atTop_zero.comp hw
  have ht := (((he.const_mul 5).div_const (Real.exp (-256))).add
    (hs.const_mul ((2/R+4*C/R^3)/4))).const_mul 2
  convert ht.add (hi.const_mul 16) using 1
  · funext n
    dsimp only [spectralNoTurnRealError,Function.comp_def]
    ring
  · simp only [mul_zero,zero_div,add_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual no-turn Green system and its outgoing slope are selected
together. The normalized slope error tends to zero. -/

open Set Filter Topology
namespace DefocusingNLS

theorem SpectralNoTurnComparison.withBound {R E K : ℝ}
    {S : SpectralScalarBoundarySystem R E K} {J eps b eta omega gamma : ℝ}
    (hs : SpectralNoTurnComparison S J eps b eta omega gamma)
    (K' J' : ℝ) (hK : K ≤ K') (hJ : J ≤ J') :
    SpectralNoTurnComparison (S.withBound K' hK) J' eps b eta omega gamma := by
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩
  intro z r hr
  exact (hs.2.2.2.1 z r hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hJ
      (S.positive_k R ⟨le_rfl,hr.1.trans hr.2⟩).le) (norm_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The no-turn norm also has a diverging uniform weight floor. Combining
it with a turning-channel floor makes the coupled Green coefficient vanish. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralNoTurn_weight_lower (b eta omega gamma C R r : ℝ)
    (hb : 0 ≤ b) (hw : 0 < omega) (hR : 0 < R) (hr : R ≤ r)
    (hL : eta+99/4 ≤ C*omega) (hCR : 2*C ≤ R^2) :
    Real.sqrt (Real.sqrt (omega/2)) ≤
      Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) b eta omega gamma r‖ :=
  Real.sqrt_le_sqrt (spectralNoTurn_momentum_lower b eta omega gamma C R r hb hw hR hr hL hCR)

theorem spectralNoTurn_weight_floor_tendsto (omega : ℕ → ℝ)
    (hw : Tendsto omega atTop atTop) :
    Tendsto (fun n => Real.sqrt (Real.sqrt (omega n/2))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (hw.atTop_div_const (by norm_num)))

theorem spectralCommonWeight_tendsto (kp km : ℕ → ℝ)
    (hp : Tendsto kp atTop atTop) (hm : Tendsto km atTop atTop) :
    Tendsto (fun n => min (kp n) (km n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [hp.eventually (eventually_ge_atTop B),hm.eventually (eventually_ge_atTop B)] with n hn hn'
  exact le_min hn hn'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRadius
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Turning radii escape in both high-parameter cases used in the paper. -/

open Filter
namespace DefocusingNLS

theorem spectralTurning_positive_radius_bound (b eta omega r : ℝ)
    (hb : b≤1) (heta : 0≤eta) (hr : 0 < r)
    (hz : homogeneousSpectralLocalizationFrequency 1 b eta omega r=0) :
    16*(omega-1) ≤ r^2 := by
  have hp : 0≤(eta+99/4)/r^2 := by positivity
  dsimp only [homogeneousSpectralLocalizationFrequency] at hz
  norm_num only [one_mul] at hz
  linarith

theorem spectralTurning_radius_escape_caseII (b eta omega r : ℕ → ℝ)
    (hescape : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, b n≤1 ∧ 0≤eta n ∧ 0 < r n ∧
      homogeneousSpectralLocalizationFrequency 1 (b n) (eta n) (omega n) (r n)=0) :
    Tendsto r atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let C := max B 1
  have hC : 0≤C := le_trans (by norm_num : (0 : ℝ)≤1) (le_max_right _ _)
  filter_upwards [hdata,hescape.eventually (eventually_gt_atTop (1+C^2/16))] with n hn he
  have hb := spectralTurning_positive_radius_bound (b n) (eta n) (omega n) (r n)
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  by_contra hrB
  have hrC : r n≤C := (le_of_not_ge hrB).trans (le_max_left _ _)
  have h2 := pow_le_pow_left₀ hn.2.2.1.le hrC 2
  linarith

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRootConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Explicit construction of the unique positive turning radius and its
Airy scale for the actual radial frequency. -/

namespace DefocusingNLS

theorem spectralTurningRoot_data (h b eta omega : ℝ) (heta : 0 ≤ eta) :
    0 < spectralTurningRoot h b eta omega ∧
      homogeneousSpectralLocalizationFrequency h b eta omega (spectralTurningRoot h b eta omega) = 0 := by
  let t := b-h*omega
  let L := eta+99/4
  let Z := Real.sqrt (t^2+L/4)
  have hL : 0 < L := by dsimp only [L] <;> linarith
  have hD : 0 < t^2+L/4 := by positivity
  have hZ : Z^2 = t^2+L/4 := Real.sq_sqrt hD.le
  have habs : |t| < Z := (sq_lt_sq₀ (abs_nonneg t) (Real.sqrt_nonneg _)).mp (by
    rw [sq_abs,hZ]
    linarith)
  have ht : t < Z := (le_abs_self t).trans_lt habs
  have harg : 0 < 8*(Z-t) := by positivity
  have hr : 0 < spectralTurningRoot h b eta omega := Real.sqrt_pos.mpr harg
  have hr2 : (spectralTurningRoot h b eta omega)^2 = 8*(Z-t) := Real.sq_sqrt harg.le
  refine ⟨hr,?_⟩
  let r := spectralTurningRoot h b eta omega
  have hpoly : r^4/16+t*r^2-L = 0 := by
    change (spectralTurningRoot h b eta omega)^4/16+t*(spectralTurningRoot h b eta omega)^2-L = 0
    rw [show (spectralTurningRoot h b eta omega)^4 = ((spectralTurningRoot h b eta omega)^2)^2 by ring,hr2]
    nlinarith
  have hmul : r^2*homogeneousSpectralLocalizationFrequency h b eta omega r = r^4/16+t*r^2-L := by
    dsimp only [homogeneousSpectralLocalizationFrequency,t,L]
    have hr' : r ≠ 0 := hr.ne'
    field_simp [hr']
    ring
  apply (mul_left_cancel₀ (pow_ne_zero 2 hr.ne'))
  rw [hmul,mul_zero,hpoly]

theorem spectralTurningRootScale_data (eta r : ℝ) (heta : 0 ≤ eta) (hr : 0 < r) :
    0 < spectralTurningRootScale eta r ∧
      spectralLiouvilleSlope eta r*(spectralTurningRootScale eta r)^3 = 1 := by
  have hs : 0 < spectralLiouvilleSlope eta r := by
    dsimp only [spectralLiouvilleSlope]
    positivity
  refine ⟨inv_pos.mpr (Real.rpow_pos_of_pos hs _),?_⟩
  rw [spectralTurningRootScale,inv_pow,← Real.rpow_mul_natCast hs.le]
  norm_num
  exact mul_inv_cancel₀ hs.ne'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRootRemote
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit turn lies before half the natural remote radius. -/

namespace DefocusingNLS

theorem spectralTurningRoot_remote (ell : ℕ) (h b omega E : ℝ)
    (hh : |h| ≤ 1) (hb : 0 ≤ b) (hw : 0 ≤ omega) (hE : 0 < E)
    (hscale : E^2 = 256*max ((ell : ℝ)+1) omega) :
    2*spectralTurningRoot h b ((ell : ℝ)*(ell+10)) omega ≤ E := by
  let S := max ((ell : ℝ)+1) omega
  let r := E/2
  let L := (ell : ℝ)*(ell+10)+99/4
  have hell : 0 ≤ (ell : ℝ) := Nat.cast_nonneg ell
  have hS : 1 ≤ S := le_trans (by linarith) (le_max_left _ _)
  have hwS : omega ≤ S := le_max_right _ _
  have hr : 0 < r := by dsimp only [r] <;> positivity
  have hr2 : r^2 = 64*S := by dsimp only [r,S] <;> nlinarith [hscale]
  have hL : L ≤ 25*S^2 := by
    have he : ((ell : ℝ)+1)^2 ≤ S^2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).mpr (le_max_left _ _)
    dsimp only [L]
    nlinarith
  have hhw : h*omega ≤ omega := by nlinarith [abs_le.mp hh]
  have hprod : h*omega*r^2 ≤ S*r^2 :=
    mul_le_mul_of_nonneg_right (hhw.trans hwS) (sq_nonneg r)
  have hbr : 0 ≤ b*r^2 := mul_nonneg hb (sq_nonneg r)
  have hid : r^2*homogeneousSpectralLocalizationFrequency h b
      ((ell : ℝ)*(ell+10)) omega r = r^4/16+b*r^2-h*omega*r^2-L := by
    dsimp only [homogeneousSpectralLocalizationFrequency,L]
    field_simp [hr.ne']
  have hF : 0 < homogeneousSpectralLocalizationFrequency h b
      ((ell : ℝ)*(ell+10)) omega r := by
    have hS2 : 0 < S^2 := sq_pos_of_pos (by linarith)
    have hr4 : r^4 = (64*S)^2 := by rw [show r^4 = (r^2)^2 by ring,hr2]
    have hp : 0 < r^2*homogeneousSpectralLocalizationFrequency h b
        ((ell : ℝ)*(ell+10)) omega r := by
      rw [hid,hr4]
      rw [hr2] at hprod
      nlinarith
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp hp
  obtain ⟨ht,htF⟩ := spectralTurningRoot_data h b ((ell : ℝ)*(ell+10)) omega (by positivity)
  have hlt : spectralTurningRoot h b ((ell : ℝ)*(ell+10)) omega < r := by
    by_contra hn
    have hm := (homogeneousSpectralLocalizationFrequency_strictMono h b
      ((ell : ℝ)*(ell+10)) omega (by positivity)).monotoneOn hr ht (le_of_not_gt hn)
    rw [htF] at hm
    exact (not_le_of_gt hF) hm
  dsimp only [r] at hlt
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarTerminalUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Terminal uniqueness for the actual scalar comparison equation, using
the two normalized solutions and their conserved Wronskians. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_unique_left (a b : ℝ) (hab : a ≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Ioo a b, HasDerivAt p (spectralScalarField (V t) (p t)) t)
    (hinit : q b = p b) : q a = p a := by
  obtain ⟨D,hD,hDa,hDD⟩ := spectralScalar_local_exists a b hab V hV (1,0)
  obtain ⟨U,hU,hUa,hUD⟩ := spectralScalar_local_exists a b hab V hV (0,1)
  have hqU := spectralScalarWronskian_eq a b hab V q U hq hU.continuousOn hqD
    (fun t ht => hUD t ⟨ht.1.le,ht.2.le⟩)
  have hpU := spectralScalarWronskian_eq a b hab V p U hp hU.continuousOn hpD
    (fun t ht => hUD t ⟨ht.1.le,ht.2.le⟩)
  have hDq := spectralScalarWronskian_eq a b hab V D q hD.continuousOn hq
    (fun t ht => hDD t ⟨ht.1.le,ht.2.le⟩) hqD
  have hDp := spectralScalarWronskian_eq a b hab V D p hD.continuousOn hp
    (fun t ht => hDD t ⟨ht.1.le,ht.2.le⟩) hpD
  have he1 : spectralScalarWronskian (q a) (U a) = spectralScalarWronskian (p a) (U a) := by
    rw [← hqU,← hpU,hinit]
  have he2 : spectralScalarWronskian (D a) (q a) = spectralScalarWronskian (D a) (p a) := by
    rw [← hDq,← hDp,hinit]
  rw [hUa] at he1
  rw [hDa] at he2
  apply Prod.ext
  · simpa [spectralScalarWronskian] using he1
  · simpa [spectralScalarWronskian] using he2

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRobinCoercive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-shell growing cone gives a strictly inward logarithmic
slope for the scalar outgoing comparison. -/

namespace DefocusingNLS

theorem spectralRobin_ratio_coercive (p : ℂ) (u : ℂ × ℂ) (hu : u.1 ≠ 0)
    (hp : (2/3 : ℝ)*‖p‖ ≤ p.re)
    (hclose : ‖u.2+p*u.1‖ ≤ (5/8 : ℝ)*‖p‖*‖u.1‖) :
    (u.2/u.1).re ≤ -(1/24 : ℝ)*‖p‖ := by
  have hv : 0 < ‖u.1‖ := norm_pos_iff.mpr hu
  have he : u.2/u.1+p = (u.2+p*u.1)/u.1 := by field_simp
  have hn : ‖u.2/u.1+p‖ ≤ (5/8 : ℝ)*‖p‖ := by
    rw [he,norm_div]
    exact (div_le_iff₀ hv).mpr hclose
  have hr := (Complex.re_le_norm (u.2/u.1+p)).trans hn
  rw [Complex.add_re] at hr
  linarith

theorem spectralTurning_inner_robin_coercive (h b eta omega gamma r₀ R : ℝ)
    (heta : 0 ≤ eta) (hr₀ : 0 < r₀) (hR : 0 < R) (hRh : R ≤ r₀/2)
    (hlarge : 64 ≤ r₀*R)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀ = 0)
    (u : ℂ × ℂ) (hu : u.1 ≠ 0)
    (hcone :
      let p := spectralLiouvilleMomentum (-1) h b eta omega gamma R
      ‖u.2+(p-(spectralLiouvilleSlope eta R : ℂ)/(4*p^2))*u.1‖ ≤
        (1/2 : ℝ)*‖p‖*‖u.1‖) :
    (u.2/u.1).re ≤ -(1/24 : ℝ)*‖spectralLiouvilleMomentum (-1) h b eta omega gamma R‖ := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega R
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma R
  let g := spectralLiouvilleSlope eta R
  obtain ⟨hFlo,hFg⟩ := spectralTurning_forbidden_far h b eta omega r₀ R heta hr₀ hR hRh hz
  have hFp : 0 < -F := by dsimp only [F] <;> nlinarith [sq_pos_of_pos hr₀]
  have he : spectralWKBSquaredMomentum (-1) F gamma = ((-F : ℝ) : ℂ)+Complex.I*((-gamma : ℝ) : ℂ) := by
    dsimp only [spectralWKBSquaredMomentum]
    push_cast
    ring
  have hre : (2/3 : ℝ)*‖p‖ ≤ p.re := by
    dsimp only [p,spectralLiouvilleMomentum]
    rw [he]
    exact spectralComplexSqrt_re_two_thirds (-F) (-gamma) hFp
  have hsq : ‖p‖^2 = ‖spectralWKBSquaredMomentum (-1) F gamma‖ := spectralComplexSqrt_norm_sq _
  have hnorm : -F ≤ ‖p‖^2 := (neg_le_abs F).trans (by
    rw [hsq]
    exact spectralWKBSquaredMomentum_norm_lower (-1) F gamma (by norm_num))
  have hplower : r₀/8 ≤ ‖p‖ := by nlinarith [norm_nonneg p]
  have hpn : 0 < ‖p‖ := lt_of_lt_of_le (by positivity : 0 < r₀/8) hplower
  have hRp : 8 ≤ R*‖p‖ := by
    have hh := mul_le_mul_of_nonneg_left hplower hR.le
    nlinarith
  have hg : 0 ≤ g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hgBound : g ≤ 4*‖p‖^2/R :=
    hFg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num)) hR.le)
  have hc : ‖(g : ℂ)/(4*p^2)‖ ≤ ‖p‖/8 := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0 < 4*‖p‖^2)).mpr
    have hgR := (le_div_iff₀ hR).mp hgBound
    have hmult := mul_le_mul_of_nonneg_left hRp (by positivity : 0 ≤ ‖p‖^2)
    nlinarith
  apply spectralRobin_ratio_coercive p u hu hre
  have hrep : u.2+p*u.1 = (u.2+(p-(g : ℂ)/(4*p^2))*u.1)+((g : ℂ)/(4*p^2))*u.1 := by ring
  rw [hrep]
  calc
    _ ≤ ‖u.2+(p-(g : ℂ)/(4*p^2))*u.1‖+‖((g : ℂ)/(4*p^2))*u.1‖ := norm_add_le _ _
    _ ≤ (1/2 : ℝ)*‖p‖*‖u.1‖+(‖p‖/8)*‖u.1‖ := by
      rw [norm_mul]
      exact add_le_add hcone (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    _ = _ := by ring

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The comparison data needed by the actual two-channel argument. -/

open Set Filter Topology
namespace DefocusingNLS

theorem SpectralTurningComparison.withBound {R E K : ℝ}
    {S : SpectralScalarBoundarySystem R E K} {J h b eta omega gamma d : ℝ}
    (hs : SpectralTurningComparison S J h b eta omega gamma d)
    (K' J' : ℝ) (hK : K ≤ K') (hJ : J ≤ J') :
    SpectralTurningComparison (S.withBound K' hK) J' h b eta omega gamma d := by
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩
  intro z r hr
  exact (hs.2.2.2.1 z r hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hJ
      (S.positive_k R ⟨le_rfl,hr.1.trans hr.2⟩).le) (norm_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningCaseIIData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive channel turns and its Airy scale shrinks in Case II. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurningRoot_caseII_data
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ)
    (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ 1 ∧ 0 ≤ omega n ∧
      |gamma n| ≤ 8 ∧ 0 < E n ∧ (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    let r₀ := fun n => spectralTurningRoot 1 (b n) ((ell n : ℝ)*(ell n+10)) (omega n)
    let d := fun n => spectralTurningRootScale ((ell n : ℝ)*(ell n+10)) (r₀ n)
    Tendsto r₀ atTop atTop ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ n, 0 < d n) ∧ SpectralTurningFamilyData ell 1 b omega gamma r₀ d E := by
  dsimp only
  let r₀ := fun n => spectralTurningRoot 1 (b n) ((ell n : ℝ)*(ell n+10)) (omega n)
  let d := fun n => spectralTurningRootScale ((ell n : ℝ)*(ell n+10)) (r₀ n)
  have hr : ∀ n, 0 < r₀ n ∧ homogeneousSpectralLocalizationFrequency 1 (b n)
      ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 := fun n =>
    spectralTurningRoot_data 1 (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (by positivity)
  have hd : ∀ n, 0 < d n ∧ spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10))
      (r₀ n)*(d n)^3 = 1 := fun n =>
    spectralTurningRootScale_data _ _ (by positivity) (hr n).1
  have hrTop : Tendsto r₀ atTop atTop := spectralTurning_radius_escape_caseII b
    (fun n => (ell n : ℝ)*(ell n+10)) omega r₀ hw (by
      filter_upwards [hdata] with n hn
      exact ⟨hn.2.1,by positivity,(hr n).1,(hr n).2⟩)
  have hd0 : Tendsto d atTop (𝓝 0) := spectralTurningScale_tendsto
    (fun n => (ell n : ℝ)*(ell n+10)) r₀ d hrTop (Eventually.of_forall (fun n =>
      ⟨(hr n).1,(hd n).1.le,by positivity,(hd n).2⟩))
  refine ⟨hrTop,hd0,fun n => (hd n).1,?_⟩
  filter_upwards [hdata] with n hn
  exact ⟨(hr n).1,(hd n).1.le,hn.1,hn.2.1,hn.2.2.2.1,
    spectralTurningRoot_remote (ell n) 1 (b n) (omega n) (E n) (by norm_num) hn.1 hn.2.2.1
      hn.2.2.2.2.1 hn.2.2.2.2.2,hn.2.2.2.2.2,(hr n).2,(hd n).2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningWeightEscape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regularized weight has a spatially uniform lower bound tending to
infinity, even at the moving turning point. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_weight_floor_tendsto (d : ℕ → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hdpos : ∀ᶠ n in atTop, 0 < d n) :
    Tendsto (fun n => (Real.sqrt (d n))⁻¹) atTop atTop := by
  have hs : Tendsto (fun n => Real.sqrt (d n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hd
  apply tendsto_inv_nhdsGT_zero.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hs,hdpos.mono (fun n hn => Real.sqrt_pos.mpr hn)⟩

theorem spectralTurning_weight_floor (h b eta omega gamma d r : ℝ) :
    (Real.sqrt d)⁻¹ ≤ spectralTurningRegularizedWeight h b eta omega gamma d r :=
  le_max_left _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnRadiusOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit no-turn errors decrease when the inner radius increases. -/

namespace DefocusingNLS

theorem spectralNoTurn_derivative_radius_mono (C R L : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRL : R ≤ L) :
    2/L+4*C/L^3 ≤ 2/R+4*C/R^3 := by
  have h1 : 2/L ≤ 2/R := div_le_div_of_nonneg_left (by norm_num) hR hRL
  have h2 : 4*C/L^3 ≤ 4*C/R^3 := div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hR.le hRL 3)
  exact add_le_add h1 h2

theorem spectralNoTurn_residual_radius_mono (C R L omega : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRL : R ≤ L) :
    spectralNoTurnResidualBound C L omega ≤ spectralNoTurnResidualBound C R omega := by
  have h1 := spectralNoTurn_derivative_radius_mono C R L hC hR hRL
  have h2 : 3/(4*L) ≤ 3/(4*R) := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by linarith)
  unfold spectralNoTurnResidualBound
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem spectralNoTurn_branch_radius_mono (C R L omega E : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRL : R ≤ L) :
    spectralNoTurnBranchError C L omega E ≤ spectralNoTurnBranchError C R omega E := by
  have hL : 0 < L := hR.trans_le hRL
  have hJ := spectralNoTurn_residual_radius_mono C R L omega hC hR hRL
  have hJL : 0 ≤ spectralNoTurnResidualBound C L omega := by
    unfold spectralNoTurnResidualBound
    positivity
  unfold spectralNoTurnBranchError
  dsimp only
  gcongr

theorem spectralNoTurn_real_radius_mono (C R L omega E : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRL : R ≤ L) :
    spectralNoTurnRealError C L omega E ≤ spectralNoTurnRealError C R omega E := by
  have h1 := spectralNoTurn_derivative_radius_mono C R L hC hR hRL
  have h2 := spectralNoTurn_branch_radius_mono C R L omega E hC hR hRL
  unfold spectralNoTurnRealError
  gcongr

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

theorem spectralLiouvilleResidual_unscaled_mono (sign h b eta omega gamma R L E : ℝ)
    (hs : sign^2 = 1) (hR : 0 < R) (hRL : R ≤ L) (hLE : L ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    (∫ t in L..E, ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖) ≤
    ∫ t in R..E, ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖ := by
  have hc := (spectralLiouvilleResidual_continuousOn sign h b eta omega gamma R E
    hs hR hF).2
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (hRL.trans hLE)
  exact intervalIntegral.integral_mono_interval hRL hLE le_rfl
    (Filter.Eventually.of_forall (fun _ => by positivity)) hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnUniformTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform scalar transfer on the whole interval in the no-turn channel. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralNoTurn_uniform_inner_transfer
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ) (C R B : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (_hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ |gamma n| ≤ 8 ∧ 0 < E n ∧
      (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    ∀ᶠ n in atTop, ∀ L ∈ Icc R B, ∀ q : ℝ → ℂ × ℂ, ContinuousOn q (Icc L (E n)) →
      (∀ t ∈ Ioo L (E n), HasDerivAt q (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency (-1) (b n) ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+
          Complex.I*(gamma n : ℂ)) (q t)) t) →
      ∀ r ∈ Icc L (E n), ∀ t ∈ Icc L (E n), r ≤ t →
        let k := fun s => Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) (b n)
          ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) s‖
        spectralShellNorm (k t) (q t) ≤ (25*Real.exp (256+25/4))*spectralShellNorm (k r) (q r) ∧
        spectralShellNorm (k r) (q r) ≤ (25*Real.exp (256+25/4))*spectralShellNorm (k t) (q t) := by
  let eta := fun n => (ell n : ℝ)*(ell n+10)
  have hgeom : ∀ᶠ n in atTop, R ≤ E n ∧ E n ≤ 32*Real.sqrt (omega n/2) := by
    filter_upwards [hdata,hw.eventually (eventually_ge_atTop (C+2)),
      hw.eventually (eventually_ge_atTop (R^2))] with n hn hcn hrn
    exact spectralNoTurn_remote (ell n) (omega n) C R (E n) hC hcn hR hrn hn.2.2.2.1 hn.2.2.1 hn.2.2.2.2
  have hd : ∀ᶠ n in atTop, 0 ≤ b n ∧ 0 ≤ eta n ∧ R ≤ E n ∧ eta n+99/4 ≤ C*omega n := by
    filter_upwards [hdata,hgeom] with n hn hg
    exact ⟨hn.1,by dsimp only [eta] <;> positivity,hg.1,hn.2.2.2.1⟩
  have hres := spectralNoTurn_residual_tendsto b eta omega gamma E C R hC hR hCR hw hd
  have hroot : Tendsto (fun n => Real.sqrt (omega n/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hw.atTop_div_const (by norm_num))
  have hE := (spectralNoTurn_eventual_data ell b omega gamma E C R hC hR hw hdata).1
  filter_upwards [hdata,hgeom,hres.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hroot.eventually (eventually_ge_atTop ((2/R+4*C/R^3)/2)),
    hw.eventually (eventually_gt_atTop (0 : ℝ)),
    hE.eventually (eventually_ge_atTop B)] with n hn hg hj hk hwn hBE
  have hF (t : ℝ) (ht : t ∈ Icc R (E n)) :
      0 < homogeneousSpectralLocalizationFrequency (-1) (b n) (eta n) (omega n) t :=
    lt_of_lt_of_le (by positivity) (spectralNoTurn_frequency_lower (b n) (eta n) (omega n) C R t
      hn.1 hwn hR ht.1 hn.2.2.2.1 hCR)
  have hsmall (t : ℝ) (ht : t ∈ Icc R (E n)) :=
    spectralNoTurn_derivative_small (b n) (eta n) (omega n) (gamma n) C R t hn.1
      (by dsimp only [eta] <;> positivity) hwn hC hR ht.1 hn.2.2.2.1 hCR (by linarith)
  intro L hL q hq hqD r hr t ht hrt
  have hL0 : 0 < L := hR.trans_le hL.1
  have hLE : L ≤ E n := hL.2.trans hBE
  have hCL : 2*C ≤ L^2 := hCR.trans (pow_le_pow_left₀ hR.le hL.1 2)
  have hphaseL := spectralNoTurn_phase_bound (b n) (eta n) (omega n) C L (E n) 32
    hn.1 hwn hL0 hLE hn.2.2.2.1 hCL hg.2
  have hjL := (spectralLiouvilleResidual_unscaled_mono 1 (-1) (b n) (eta n)
    (omega n) (gamma n) R L (E n) (by norm_num) hR hL.1 hLE
    (by simpa only [one_mul] using hF)).trans hj.le
  have hb := spectralLiouville_oscillatory_subinterval (-1) (b n) (eta n) (omega n) (gamma n)
    L (E n) 32 1 hL0 hLE
      (fun x hx => hF x ⟨hL.1.trans hx.1,hx.2⟩)
      (fun x hx => hsmall x ⟨hL.1.trans hx.1,hx.2⟩) hphaseL hjL r t hr ht hrt q hq hqD
  have hNr := spectralShellNorm_nonneg (Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) (b n)
    (eta n) (omega n) (gamma n) r‖) (Real.sqrt_nonneg _) (q r)
  have hNt := spectralShellNorm_nonneg (Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) (b n)
    (eta n) (omega n) (gamma n) t‖) (Real.sqrt_nonneg _) (q t)
  have he : Real.exp (|gamma n| *32+(25/4)*1) ≤ Real.exp (256+25/4) :=
    Real.exp_le_exp.mpr (by linarith [hn.2.1])
  have hc : 2*((25/4 : ℝ)*Real.exp (|gamma n| *32+(25/4)*1)) ≤ 25*Real.exp (256+25/4) := by
    nlinarith [Real.exp_pos (256+(25/4 : ℝ))]
  have hc' : (25/4 : ℝ)*Real.exp (|gamma n| *32+(25/4)*1) ≤ 25*Real.exp (256+25/4) := by
    nlinarith [Real.exp_pos (|gamma n| *32+(25/4)*1)]
  exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right hc' hNr),hb.2.trans (mul_le_mul_of_nonneg_right hc hNt)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnUniformGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the normalized outgoing comparison and its uniformly bounded
Dirichlet Green kernel in the no-turn channel. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralNoTurn_outgoing_green_extension_uniform_inner
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ) (C R B : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ |gamma n| ≤ 8 ∧ 0 < E n ∧
      (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      let k := fun t => Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) t‖
      ∃ (U D : ℝ → ℂ × ℂ) (W : ℂ), Continuous U ∧
        U (E n) = spectralOscillatoryData (-1) (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency (-1) (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
        (∀ t ∈ Icc L (E n), HasDerivAt U (spectralScalarField
          ((homogeneousSpectralLocalizationFrequency (-1) (b n) ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+
            Complex.I*(gamma n : ℂ)) (U t)) t) ∧ (U L).1 ≠ 0 ∧
        Continuous D ∧ D L = (0,(k L : ℂ)) ∧
        (∀ t ∈ Icc L (E n), HasDerivAt D (spectralScalarField
          ((homogeneousSpectralLocalizationFrequency (-1) (b n) ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+
            Complex.I*(gamma n : ℂ)) (D t)) t) ∧
        W ≠ 0 ∧ (∀ t ∈ Icc L (E n), spectralScalarWronskian (D t) (U t) = W) ∧
        (∀ r ∈ Icc L (E n), ∀ t ∈ Icc L (E n),
          spectralShellNorm (k r) (spectralScalarGreenState D U W r t) ≤ K/(k t)) ∧
        ∀ z : ℂ, ∀ r ∈ Icc L (E n),
          spectralShellNorm (k r) ((z/(U L).1) • U r) ≤ J*k L*‖z‖ := by
  let Q : ℝ := 25*Real.exp (256+25/4)
  let c : ℝ := Real.exp (-256)/2
  let K : ℝ := Q*(3*Q)/c
  let J : ℝ := (3*Q)/c
  have hQ : 0 ≤ Q := by dsimp only [Q] <;> positivity
  have hc : 0 < c := by dsimp only [c] <;> positivity
  have hp0 := spectralNoTurn_eventual_data ell b omega gamma E C R hC hR hw hdata
  have hp := hp0.2
  have ht := spectralNoTurn_uniform_inner_transfer ell b omega gamma E C R B hC hR hRB hCR hw hdata
  refine ⟨K,J,by dsimp only [K] <;> positivity,by dsimp only [J] <;> positivity,?_⟩
  filter_upwards [hdata,hp,ht,hw.eventually (eventually_ge_atTop (16 : ℝ)),
    hp0.1.eventually (eventually_ge_atTop B)] with n hn hpn htn h16 hBE
  intro L hL
  have hL0 : 0 < L := hR.trans_le hL.1
  have hLE : L ≤ E n := hL.2.trans hBE
  have hCL : 2*C ≤ L^2 := hCR.trans (pow_le_pow_left₀ hR.le hL.1 2)
  have hKL := (spectralNoTurn_derivative_radius_mono C R L hC hR hL.1).trans hpn.2.2.2.2.2.1
  have herrL := (spectralNoTurn_branch_radius_mono C R L (omega n) (E n) hC hR hL.1).trans hpn.2.2.2.2.2.2
  let eta := (ell n : ℝ)*(ell n+10)
  let p := spectralLiouvilleMomentum 1 (-1) (b n) eta (omega n) (gamma n)
  let k := fun t => Real.sqrt ‖p t‖
  let V := fun t => (homogeneousSpectralLocalizationFrequency (-1) (b n) eta (omega n) t : ℂ)+
    Complex.I*(gamma n : ℂ)
  have heta : 0 ≤ eta := by dsimp only [eta] <;> positivity
  have hF (t : ℝ) (htr : R ≤ t) :
      0 < homogeneousSpectralLocalizationFrequency (-1) (b n) eta (omega n) t :=
    lt_of_lt_of_le (by positivity) (spectralNoTurn_frequency_lower (b n) eta (omega n) C R t
      hn.1 hpn.1 hR htr hn.2.2.2.1 hCR)
  have hgF : |gamma n| ≤ homogeneousSpectralLocalizationFrequency (-1) (b n) eta (omega n) (E n) := by
    have hf := spectralNoTurn_frequency_lower (b n) eta (omega n) C R (E n)
      hn.1 hpn.1 hR hpn.2.2.1 hn.2.2.2.1 hCR
    nlinarith [hn.2.1,sq_nonneg (E n)]
  obtain ⟨U,hUc,hUE,hflux,hUN,hUDR⟩ := spectralLiouville_outgoing_exists (-1) (b n) eta (omega n)
    (gamma n) R (E n) (by norm_num) hR hpn.2.2.1 (hF (E n) hpn.2.2.1) hgF
  have hUD (t : ℝ) (ht : t ∈ Icc L (E n)) : HasDerivAt U
      (spectralScalarField (V t) (U t)) t := hUDR t ⟨hL.1.trans ht.1,ht.2⟩
  obtain ⟨hval,hUR,_⟩ := spectralNoTurn_outgoing_value (b n) eta (omega n) (gamma n) C L (E n)
    hn.1 heta hpn.1 hC hpn.2.1 hL0 hLE hn.2.2.1 hpn.2.2.2.1 hn.2.2.2.1 hCL
    hn.2.1 hpn.2.2.2.2.1 hKL hgF herrL U hUc.continuousOn hUE
    (fun t htr => hUD t ⟨htr.1.le,htr.2.le⟩)
  have hk (t : ℝ) (htr : t ∈ Icc L (E n)) : 0 < k t :=
    spectralLiouville_norm_weight_pos 1 (-1) (b n) eta (omega n) (gamma n) t
      (by norm_num) (hF t (hL.1.trans htr.1)).ne'
  have hV : ContinuousOn V (Icc L (E n)) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun t htr =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt (-1) (b n) eta (omega n) t
        (hL0.trans_le htr.1)).continuousAt.continuousWithinAt)).add continuousOn_const
  have hUb (r : ℝ) (hr : r ∈ Icc L (E n)) : spectralShellNorm (k r) (U r) ≤ (3*Q)*1*Real.exp (0 : ℝ) := by
    have hh := (htn L hL U hUc.continuousOn (fun t htr => hUD t ⟨htr.1.le,htr.2.le⟩)
      r hr (E n) ⟨hLE,le_rfl⟩ hr.2).2
    have hb := hh.trans (mul_le_mul_of_nonneg_left hUN hQ)
    change spectralShellNorm (k r) (U r) ≤ Q*3 at hb
    simpa only [mul_one,Real.exp_zero,mul_comm Q] using hb
  obtain ⟨D,W,hDc,hDR,hDD,hW,hdet,_hDb,_hWb,hgreen⟩ :=
    spectralScalar_dirichlet_green_scaled_data L (E n) Q (3*Q) c 1 hLE hQ
      (by positivity) hc (by norm_num) V k (fun _ => 0) hV hk
      (by intro r hr s hs hrs; exact le_rfl) U hUc.continuousOn
      (fun t htr => hUD t ⟨htr.1.le,htr.2.le⟩) hUb
      (by simpa only [mul_one,Real.exp_zero] using hval)
      (by
        intro v hvc hvD r hr
        have hh := (htn L hL v hvc hvD L ⟨le_rfl,hLE⟩ r hr hr.1).1
        simpa only [sub_self,Real.exp_zero,mul_one] using hh)
  refine ⟨U,D,W,hUc,hUE,hUD,hUR,hDc,hDR,hDD,hW,hdet,?_,?_⟩
  · intro r hr t htr
    apply (hgreen r hr t htr).trans_eq
    dsimp only [K]
    ring
  · intro z r hr
    exact spectralOutgoing_extension_bound (k r) (k L) (3*Q) c 1 0 0 (U r) (U L) z
      (by positivity) hc (by norm_num) le_rfl (hUb r hr)
      (by simpa only [mul_one,Real.exp_zero] using hval)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnUniformBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The no-turn comparison supplies the exact outgoing boundary system
and a uniform bound for extension of the inner boundary value. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralNoTurn_uniform_boundary_systems
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ) (C R B : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ |gamma n| ≤ 8 ∧ 0 < E n ∧
      (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      ∃ S : SpectralScalarBoundarySystem L (E n) K,
        S.k = (fun r => Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) (b n)
          ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) r‖) ∧
        S.V = (fun r => (homogeneousSpectralLocalizationFrequency (-1) (b n)
          ((ell n : ℝ)*(ell n+10)) (omega n) r : ℂ)+Complex.I*(gamma n : ℂ)) ∧
        S.beta = -Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1)
          (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (E n)) : ℂ) ∧
        S.U (E n) = spectralOscillatoryData (-1) (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency (-1) (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
        ∀ z : ℂ, ∀ r ∈ Icc L (E n),
          spectralShellNorm (S.k r) (S.extension z r) ≤ J*S.k L*‖z‖ := by
  obtain ⟨K,J,hK,hJ,hall⟩ := spectralNoTurn_outgoing_green_extension_uniform_inner
    ell b omega gamma E C R B hC hR hRB hCR hw hdata
  refine ⟨K,J,hK,hJ,?_⟩
  filter_upwards [hall,hdata,hw.eventually (eventually_gt_atTop 0),
    hw.eventually (eventually_ge_atTop (B^2))] with n hn hdn hwp hlarge
  intro L hL
  have hL0 : 0 < L := hR.trans_le hL.1
  have hCL : 2*C ≤ L^2 := hCR.trans (pow_le_pow_left₀ hR.le hL.1 2)
  obtain ⟨U,D,W,hUc,hUE,hUD,hUR,hDc,hDR,hDD,hW,hdet,hgreen,hext⟩ := hn L hL
  obtain ⟨hb,hg,hEp,hAngular,hscale⟩ := hdn
  have hRE : L ≤ E n := by
    have hm := hlarge.trans (le_max_right ((ell n : ℝ)+1) (omega n))
    nlinarith [sq_nonneg B,hL.2]
  let eta := (ell n : ℝ)*(ell n+10)
  let k := fun r => Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) (b n) eta (omega n) (gamma n) r‖
  let V := fun r => (homogeneousSpectralLocalizationFrequency (-1) (b n) eta (omega n) r : ℂ)+
    Complex.I*(gamma n : ℂ)
  have hV : ContinuousOn V (Icc L (E n)) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun r hr =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt (-1) (b n) eta (omega n) r
        (hL0.trans_le hr.1)).continuousAt.continuousWithinAt)).add continuousOn_const
  have hk : ContinuousOn k (Icc L (E n)) := by
    simpa only [k,V,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
      one_mul,spectralComplexSqrt_norm,Function.comp_def] using
      Real.continuous_sqrt.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hV.norm)
  have hkp : ∀ r ∈ Icc L (E n), 0 < k r := by
    intro r hr
    have hf : 0 < homogeneousSpectralLocalizationFrequency (-1) (b n) eta (omega n) r :=
      lt_of_lt_of_le (by positivity) (spectralNoTurn_frequency_lower (b n) eta (omega n) C L r
        hb hwp hL0 hr.1 hAngular hCL)
    exact spectralLiouville_norm_weight_pos 1 (-1) (b n) eta (omega n) (gamma n) r
      (by norm_num) hf.ne'
  let S := spectralNormalizedBoundarySystem L (E n) K (-1)
    (homogeneousSpectralLocalizationFrequency (-1) (b n) eta (omega n) (E n)) hRE
    k V D U W hk hkp hDc.continuousOn hUc.continuousOn hDD hUD hDR hUE hW hdet hgreen
  refine ⟨S,rfl,rfl,?_,hUE,hext⟩
  simp only [S,spectralNormalizedBoundarySystem,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,eta]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNoTurnUniformSlope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform outgoing slope control over a fixed shell. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralNoTurn_eventual_uniform_slope
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ) (C R B : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (_hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ |gamma n| ≤ 8 ∧ 0 < E n ∧
      (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    ∀ᶠ n in atTop, ∀ L ∈ Icc R B, ∀ U : ℝ → ℂ × ℂ,
      ContinuousOn U (Icc L (E n)) →
      U (E n) = spectralOscillatoryData (-1) (Real.sqrt (Real.sqrt
        (homogeneousSpectralLocalizationFrequency (-1) (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) →
      (∀ t ∈ Ioo L (E n), HasDerivAt U (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency (-1) (b n) ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+
          Complex.I*(gamma n : ℂ)) (U t)) t) →
      (U L).1 ≠ 0 ∧
      ‖((U L).2/(U L).1)/(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) L) : ℂ)+Complex.I‖ ≤
        spectralNoTurnRealError C R (omega n) (E n) := by
  obtain ⟨hE,hp⟩ := spectralNoTurn_eventual_data ell b omega gamma E C R hC hR hw hdata
  filter_upwards [hdata,hp,hw.eventually (eventually_ge_atTop (16 : ℝ)),
    hE.eventually (eventually_ge_atTop B)] with n hn hpn h16 hBE
  intro L hL U hUc hUE hUD
  have hL0 : 0 < L := hR.trans_le hL.1
  have hLE : L ≤ E n := hL.2.trans hBE
  have hCL : 2*C ≤ L^2 := hCR.trans (pow_le_pow_left₀ hR.le hL.1 2)
  have hKL := (spectralNoTurn_derivative_radius_mono C R L hC hR hL.1).trans hpn.2.2.2.2.2.1
  have herrL := (spectralNoTurn_branch_radius_mono C R L (omega n) (E n) hC hR hL.1).trans hpn.2.2.2.2.2.2
  let eta := (ell n : ℝ)*(ell n+10)
  let F := homogeneousSpectralLocalizationFrequency (-1) (b n) eta (omega n) L
  let p := spectralLiouvilleMomentum 1 (-1) (b n) eta (omega n) (gamma n) L
  let K := 2/L+4*C/L^3
  have heta : 0 ≤ eta := by dsimp only [eta] <;> positivity
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  have hFlo : omega n/2 ≤ F := by
    have hh := spectralNoTurn_frequency_lower (b n) eta (omega n) C L L
      hn.1 hpn.1 hL0 le_rfl hn.2.2.2.1 hCL
    dsimp only [F]
    nlinarith [sq_nonneg L]
  have hF : 0 < F := (half_pos hpn.1).trans_le hFlo
  have hgF : |gamma n| ≤ F := hn.2.1.trans (by linarith)
  have hgE : |gamma n| ≤ homogeneousSpectralLocalizationFrequency (-1) (b n) eta (omega n) (E n) := by
    have hh := spectralNoTurn_frequency_lower (b n) eta (omega n) C L (E n)
      hn.1 hpn.1 hL0 hLE hn.2.2.2.1 hCL
    nlinarith [hn.2.1,sq_nonneg (E n)]
  have hl := spectralNoTurn_outgoing_logarithmic_bound (b n) eta (omega n) (gamma n) C L (E n)
    hn.1 heta hpn.1 hC hpn.2.1 hL0 hLE hn.2.2.1 hpn.2.2.2.1 hn.2.2.2.1 hCL
    hn.2.1 hpn.2.2.2.2.1 hKL hgE herrL U hUc hUE hUD
  let eps := 5*spectralNoTurnBranchError C L (omega n) (E n)/Real.exp (-256)+K/(4*‖p‖)
  have heps : 0 ≤ eps := (norm_nonneg _).trans hl.2
  have hreal := spectralPositiveMomentum_ratio_error F (gamma n) eps
    ((U L).2/(U L).1) hF hgF heps (by
      simpa only [eps,K,p,F,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul] using hl.2)
  have hpnorm : Real.sqrt (omega n/2) ≤ ‖p‖ :=
    spectralNoTurn_momentum_lower (b n) eta (omega n) (gamma n) C L L
      hn.1 hpn.1 hL0 le_rfl hn.2.2.2.1 hCL
  have hc : K/(4*‖p‖) ≤ K/(4*Real.sqrt (omega n/2)) :=
    div_le_div_of_nonneg_left hK (by positivity) (by linarith)
  have hg : |gamma n|/F ≤ 16/omega n := by
    calc
      _ ≤ 8/(omega n/2) := div_le_div₀ (by norm_num) hn.2.1 (half_pos hpn.1) hFlo
      _ = _ := by ring
  refine ⟨hl.1,le_trans (hreal.trans ?_)
    (spectralNoTurn_real_radius_mono C R L (omega n) (E n) hC hR hL.1)⟩
  dsimp only [spectralNoTurnRealError,eps,K] at *
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformSlope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The turning-channel logarithmic derivative estimate applies to every
comparison solution with the normalized outgoing terminal data. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_normalized_uniform_slope
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R B : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hRB : R ≤ B) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop,
      ∀ L ∈ Icc R B, ∀ U : ℝ → ℂ × ℂ, ContinuousOn U (Icc L (E (φ n))) →
      (∀ r ∈ Icc L (E (φ n)), HasDerivAt U (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ))
        (U r)) r) →
      U (E (φ n)) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
        (homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))))) →
      let p := spectralLiouvilleMomentum (-1) h (b (φ n))
        ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) L
      (U L).1 ≠ 0 ∧
        ‖(U L).2/(U L).1+(p-(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) L : ℂ)/(4*p^2))‖ ≤
          eps*‖p‖ := by
  obtain ⟨q,φ,hφ,hq,hcone⟩ := spectralTurning_outgoing_uniform_relative_bounds
    ell h b omega gamma r₀ d E R B hh hR hRB hr₀ hdata
  refine ⟨φ,hφ,?_⟩
  intro eps heps
  obtain ⟨M,_hM,hc⟩ := hcone eps heps
  filter_upwards [hc,hφ.tendsto_atTop.eventually hq,
    hφ.tendsto_atTop.eventually hdata,
    (hr₀.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop B)] with n hcn hqn hdn hlarge
  intro L hL U hUc hUD hUE
  have hcn := (hcn L hL).1
  change B ≤ r₀ (φ n) at hlarge
  have hL0 : 0 < L := hR.trans_le hL.1
  have hRE : L ≤ E (φ n) := by linarith [hdn.1,hdn.2.2.2.2.2.1,hL.2]
  let V := fun r => (homogeneousSpectralLocalizationFrequency h (b (φ n))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ)
  have hV : ContinuousOn V (Icc L (E (φ n))) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun r hr =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt h (b (φ n))
        ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r
        (hL0.trans_le hr.1)).continuousAt.continuousWithinAt)).add continuousOn_const
  have heq : q (φ n) L = U L := spectralScalar_unique_left L (E (φ n)) hRE V hV
    (q (φ n)) U hqn.1.continuousOn hUc
    (fun r hr => hqn.2.2.2 r ⟨hL.1.trans hr.1.le,hr.2.le⟩)
    (fun r hr => hUD r ⟨hr.1.le,hr.2.le⟩) (hqn.2.1.trans hUE.symm)
  dsimp only at hcn ⊢
  rw [heq] at hcn
  refine ⟨hcn.1,?_⟩
  let p := spectralLiouvilleMomentum (-1) h (b (φ n))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) L
  let c := p-(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) L : ℂ)/(4*p^2)
  change ‖(U L).2/(U L).1+c‖ ≤ eps*‖p‖
  rw [show (U L).2/(U L).1+c = ((U L).2+c*(U L).1)/(U L).1 by
    field_simp [hcn.1]]
  rw [norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hcn.1)).mpr hcn.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformInward
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every normalized outgoing scalar comparison has a strictly inward
logarithmic slope on a fixed inner sphere along an escaping turn. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_normalized_uniform_inward
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R B : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hRB : R ≤ B) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop,
      ∀ L ∈ Icc R B, ∀ U : ℝ → ℂ × ℂ, ContinuousOn U (Icc L (E (φ n))) →
      (∀ r ∈ Icc L (E (φ n)), HasDerivAt U (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ))
        (U r)) r) →
      U (E (φ n)) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
        (homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))))) →
      ((U L).2/(U L).1).re ≤ -(1/24 : ℝ)*‖spectralLiouvilleMomentum (-1) h (b (φ n))
        ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) L‖ := by
  obtain ⟨φ,hφ,hslope⟩ := spectralTurning_normalized_uniform_slope
    ell h b omega gamma r₀ d E R B hh hR hRB hr₀ hdata
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hslope (1/2) (by norm_num),hφ.tendsto_atTop.eventually hdata,
    (hr₀.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop (max (2*B) (64/R)))]
    with n hsn hdn hlarge
  intro L hL U hUc hUD hUE
  obtain ⟨hU0,hUn⟩ := hsn L hL U hUc hUD hUE
  have hL0 : 0 < L := hR.trans_le hL.1
  change max (2*B) (64/R) ≤ r₀ (φ n) at hlarge
  have hRh : L ≤ r₀ (φ n)/2 := by linarith [(le_max_left (2*B) (64/R)).trans hlarge,hL.2]
  have h64 : 64 ≤ r₀ (φ n)*R := by
    have hh := mul_le_mul_of_nonneg_right ((le_max_right (2*B) (64/R)).trans hlarge) hR.le
    rwa [div_mul_cancel₀ _ hR.ne'] at hh
  have h64L : 64 ≤ r₀ (φ n)*L := h64.trans (mul_le_mul_of_nonneg_left hL.1 hdn.1.le)
  apply spectralTurning_inner_robin_coercive h (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
    (omega (φ n)) (gamma (φ n)) (r₀ (φ n)) L (by positivity) hdn.1 hL0 hRh h64L
    hdn.2.2.2.2.2.2.2.1 (U L) hU0
  let p := spectralLiouvilleMomentum (-1) h (b (φ n))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) L
  let c := p-(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) L : ℂ)/(4*p^2)
  change ‖(U L).2+c*(U L).1‖ ≤ (1/2 : ℝ)*‖p‖*‖(U L).1‖
  rw [show (U L).2+c*(U L).1 = ((U L).2/(U L).1+c)*(U L).1 by field_simp [hU0]]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hUn (norm_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformSystems
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual normalized turning comparison has an inward boundary slope
in the same regularized norm used by the coupled Green estimate. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_uniform_inward_systems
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
        (∀ z : ℂ, ∀ r ∈ Icc L (E (φ n)),
          spectralShellNorm (S.k r) (S.extension z r) ≤ J*S.k L*‖z‖) ∧
        ((S.U L).2/(S.U L).1).re ≤ -(1/24 : ℝ)*(S.k L)^2 ∧
        S.U (E (φ n)) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))))) := by
  have hddata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧
      0 ≤ (ell n : ℝ)*(ell n+10) ∧ |gamma n| ≤ 8 ∧
      homogeneousSpectralLocalizationFrequency h (b n) ((ell n : ℝ)*(ell n+10))
        (omega n) (r₀ n) = 0 ∧
      (r₀ n/8+2*((ell n : ℝ)*(ell n+10)+99/4)/(r₀ n)^3)*(d n)^3 = 1 := by
    filter_upwards [hdata] with n hn
    exact ⟨hn.1,hn.2.1,by positivity,hn.2.2.2.2.1,hn.2.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.2⟩
  have hd0 := spectralTurningScale_tendsto (fun n => (ell n : ℝ)*(ell n+10)) r₀ d hr₀
    (hddata.mono (fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.2⟩))
  have hout := spectralTurning_regularized_outer_weights h b
    (fun n => (ell n : ℝ)*(ell n+10)) omega gamma r₀ d 2 8 (by norm_num) hr₀ hddata
  have hinner : ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      (spectralTurningRegularizedWeight h (b n) ((ell n : ℝ)*(ell n+10))
        (omega n) (gamma n) (d n) L)^2 =
      ‖spectralLiouvilleMomentum (-1) h (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) L‖ := by
    filter_upwards [hout,hr₀.eventually (eventually_ge_atTop (B+2)),
      hd0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hr hd
    intro L hL
    rw [hn.1 L (hR.trans_le hL.1) (by linarith [hL.2]),Real.sq_sqrt (norm_nonneg _)]
  obtain ⟨φ,hφ,hin⟩ := spectralTurning_normalized_uniform_inward ell h b omega gamma r₀ d E R B hh hR hRB hr₀ hdata
  obtain ⟨ψ,K,J,hψ,hK,hJ,hsys⟩ := spectralTurning_uniform_boundary_systems
    (ell ∘ φ) h (b ∘ φ) (omega ∘ φ) (gamma ∘ φ) (r₀ ∘ φ) (d ∘ φ) (E ∘ φ) R B hh hR hRB
    (hr₀.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hdata)
  refine ⟨φ ∘ ψ,K,J,hφ.comp hψ,hK,hJ,?_⟩
  filter_upwards [hsys,hψ.tendsto_atTop.eventually hin,
    (hφ.comp hψ).tendsto_atTop.eventually hinner] with n hsn hinn hkn
  intro L hL
  obtain ⟨S,hk,hV,hbeta,hUE,hext⟩ := hsn L hL
  have hkn := hkn L hL
  refine ⟨S,hk,hV,hbeta,hext,?_,hUE⟩
  have hi := hinn L hL S.U S.continuous_U (by simpa only [hV,Function.comp_def] using S.ode_U) hUE
  rw [hk]
  simp only [Function.comp_def] at hkn ⊢
  rw [hkn]
  exact hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralUniformComparisons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual scalar comparisons have common constants for every inner
endpoint in a fixed shell. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_uniform_comparisons
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R B : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hRB : R ≤ B) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : SpectralTurningFamilyData ell h b omega gamma r₀ d E) :
    ∃ (φ : ℕ → ℕ) (K J : ℝ), StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧
      ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      ∃ S : SpectralScalarBoundarySystem L (E (φ n)) K,
        SpectralTurningComparison S J h (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (gamma (φ n)) (d (φ n)) :=
  spectralTurning_uniform_inward_systems ell h b omega gamma r₀ d E R B hh hR hRB hr₀ hdata

theorem spectralNoTurn_uniform_comparisons
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ) (C R B : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ |gamma n| ≤ 8 ∧ 0 < E n ∧
      (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    ∃ (K J : ℝ) (eps : ℕ → ℝ), 0 ≤ K ∧ 0 ≤ J ∧
      (∀ n, 0 ≤ eps n) ∧ Tendsto eps atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      ∃ S : SpectralScalarBoundarySystem L (E n) K,
        SpectralNoTurnComparison S J (eps n) (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) := by
  obtain ⟨K,J,hK,hJ,hsys⟩ := spectralNoTurn_uniform_boundary_systems
    ell b omega gamma E C R B hC hR hRB hCR hw hdata
  have hslope := spectralNoTurn_eventual_uniform_slope ell b omega gamma E C R B hC hR hRB hCR hw hdata
  have hE := (spectralNoTurn_eventual_data ell b omega gamma E C R hC hR hw hdata).1
  let eps := fun n => max 0 (spectralNoTurnRealError C R (omega n) (E n))
  have heps : Tendsto eps atTop (𝓝 0) := by
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have ht := hzero.max (spectralNoTurn_real_error_tendsto omega E C R hw hE)
    simpa only [max_self] using ht
  refine ⟨K,J,eps,hK,hJ,fun _ => le_max_left _ _,heps,?_⟩
  filter_upwards [hsys,hslope] with n hn hsn
  intro L hL
  obtain ⟨S,hk,hV,hbeta,hUE,hext⟩ := hn L hL
  refine ⟨S,hk,hV,hbeta,hext,?_⟩
  have hh := hsn L hL S.U S.continuous_U hUE (fun t ht => by
    simpa only [hV] using S.ode_U t ⟨ht.1.le,ht.2.le⟩)
  exact hh.2.trans (le_max_right _ _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMixedUniformComparisons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A common Green bound and diverging weight floor for the mixed
turning/no-turn exterior problem. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralMixed_uniform_comparisons
    (ell : ℕ → ℕ) (b omega gamma rp dp E : ℕ → ℝ) (C R B : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop) (hrp : Tendsto rp atTop atTop)
    (hdp : Tendsto dp atTop (𝓝 0)) (hdpp : ∀ n, 0 < dp n)
    (hp : SpectralTurningFamilyData ell 1 b omega gamma rp dp E)
    (hm : ∀ᶠ n in atTop, 0 ≤ b n ∧ |gamma n| ≤ 8 ∧ 0 < E n ∧
      (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    ∃ (φ : ℕ → ℕ) (K J : ℝ) (kap eps : ℕ → ℝ),
      StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧ Tendsto kap atTop atTop ∧
      (∀ n, 0 ≤ eps n) ∧ Tendsto eps atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      ∃ Sp Sm : SpectralScalarBoundarySystem L (E (φ n)) K,
        SpectralTurningComparison Sp J 1 (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (gamma (φ n)) (dp (φ n)) ∧
        SpectralNoTurnComparison Sm J (eps n) (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (-gamma (φ n)) ∧
        (∀ r ∈ Icc L (E (φ n)), kap n ≤ Sp.k r) ∧
        (∀ r ∈ Icc L (E (φ n)), kap n ≤ Sm.k r) := by
  obtain ⟨φ,Kp,Jp,hφ,hKp,hJp,hplus⟩ := spectralTurning_uniform_comparisons ell 1 b omega gamma
    rp dp E R B (by norm_num) hR hRB hrp hp
  obtain ⟨Km,Jm,eps,hKm,hJm,heps,heps0,hminus⟩ := spectralNoTurn_uniform_comparisons (ell ∘ φ)
    (b ∘ φ) (omega ∘ φ) ((-gamma) ∘ φ) (E ∘ φ) C R B hC hR hRB hCR
    (hw.comp hφ.tendsto_atTop) (by
      simpa only [Function.comp_def,Pi.neg_apply,abs_neg] using hφ.tendsto_atTop.eventually hm)
  let kap := fun n => min ((Real.sqrt (dp (φ n)))⁻¹) (Real.sqrt (Real.sqrt (omega (φ n)/2)))
  have hkap : Tendsto kap atTop atTop := spectralCommonWeight_tendsto _ _
    ((spectralTurning_weight_floor_tendsto dp hdp (Eventually.of_forall hdpp)).comp hφ.tendsto_atTop)
    ((spectralNoTurn_weight_floor_tendsto omega hw).comp hφ.tendsto_atTop)
  refine ⟨φ,max Kp Km,max Jp Jm,kap,eps,hφ,hKp.trans (le_max_left _ _),
    hJp.trans (le_max_left _ _),hkap,heps,heps0,?_⟩
  filter_upwards [hplus,hminus,hφ.tendsto_atTop.eventually hm,
    (hw.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hpn hmn hdn hwn
  intro L hL
  obtain ⟨Sp,hsp⟩ := hpn L hL
  obtain ⟨Sm,hsm⟩ := hmn L hL
  refine ⟨Sp.withBound _ (le_max_left _ _),Sm.withBound _ (le_max_right _ _),
    hsp.withBound _ _ (le_max_left _ _) (le_max_left _ _),
    hsm.withBound _ _ (le_max_right _ _) (le_max_right _ _),?_,?_⟩
  · intro r _
    change kap n ≤ Sp.k r
    rw [hsp.1]
    exact (min_le_left _ _).trans (spectralTurning_weight_floor _ _ _ _ _ _ _)
  · intro r hr
    change kap n ≤ Sm.k r
    rw [hsm.1]
    exact (min_le_right _ _).trans (spectralNoTurn_weight_lower _ _ _ _ C R r hdn.1 hwn
      hR (hL.1.trans hr.1) hdn.2.2.2.1 hCR)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCaseIIUniformComparisons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual frequency-dominated geometry constructs the mixed pair;
no turning radius or Airy scale is assumed. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralCaseII_uniform_comparisons
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ) (C R B : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ 1 ∧ |gamma n| ≤ 8 ∧ 0 < E n ∧
      (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    let dp := fun n => spectralTurningRootScale ((ell n : ℝ)*(ell n+10))
      (spectralTurningRoot 1 (b n) ((ell n : ℝ)*(ell n+10)) (omega n))
    ∃ (φ : ℕ → ℕ) (K J : ℝ) (kap eps : ℕ → ℝ),
      StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧ Tendsto kap atTop atTop ∧
      (∀ n, 0 ≤ eps n) ∧ Tendsto eps atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      ∃ Sp Sm : SpectralScalarBoundarySystem L (E (φ n)) K,
        SpectralTurningComparison Sp J 1 (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (gamma (φ n)) (dp (φ n)) ∧
        SpectralNoTurnComparison Sm J (eps n) (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (-gamma (φ n)) ∧
        (∀ r ∈ Icc L (E (φ n)), kap n ≤ Sp.k r) ∧
        (∀ r ∈ Icc L (E (φ n)), kap n ≤ Sm.k r) := by
  obtain ⟨hrp,hdp,hdpp,hp⟩ := spectralTurningRoot_caseII_data ell b omega gamma E hw (by
    filter_upwards [hdata,hw.eventually (eventually_ge_atTop 0)] with n hn hwn
    exact ⟨hn.1,hn.2.1,hwn,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.2⟩)
  exact spectralMixed_uniform_comparisons ell b omega gamma _ _ E C R B hC hR hRB hCR hw hrp hdp hdpp hp
    (hdata.mono (fun _ hn => ⟨hn.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.1,hn.2.2.2.2.2⟩))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCaseIIWeightBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! On a Case II shell the scalar momentum is comparable to sqrt(omega). -/

namespace DefocusingNLS

theorem spectralWKBSquaredMomentum_norm_upper (sign F gamma : ℝ)
    (hs : sign^2 = 1) : ‖spectralWKBSquaredMomentum sign F gamma‖ ≤ |F|+|gamma| := by
  have hsign : |sign| = 1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  unfold spectralWKBSquaredMomentum
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hsign,one_mul]
  simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using
    norm_add_le (F : ℂ) (Complex.I*(gamma : ℂ))

theorem spectralWKB_momentum_shell_bounds (sign F gamma omega A : ℝ)
    (hs : sign^2 = 1) (hw : 1 ≤ omega) (hA : 0 ≤ A)
    (hFlo : omega/2 ≤ |F|) (hFhi : |F| ≤ A*omega) (hg : |gamma| ≤ 8) :
    Real.sqrt omega/2 ≤ ‖Complex.sqrt (spectralWKBSquaredMomentum sign F gamma)‖ ∧
    ‖Complex.sqrt (spectralWKBSquaredMomentum sign F gamma)‖ ≤ (A+9)*Real.sqrt omega := by
  let p := Complex.sqrt (spectralWKBSquaredMomentum sign F gamma)
  have hn := spectralComplexSqrt_norm_sq (spectralWKBSquaredMomentum sign F gamma)
  have hlow := spectralWKBSquaredMomentum_norm_lower sign F gamma hs
  have hhigh := spectralWKBSquaredMomentum_norm_upper sign F gamma hs
  have hw0 : 0 ≤ omega := by linarith
  have hsqrt := Real.sq_sqrt hw0
  have hsqrtn := Real.sqrt_nonneg omega
  have hpn : 0 ≤ ‖p‖ := norm_nonneg _
  change Real.sqrt omega/2 ≤ ‖p‖ ∧ ‖p‖ ≤ (A+9)*Real.sqrt omega
  change ‖p‖^2 = _ at hn
  have hp2 : ‖p‖^2 ≤ (A+8)*omega := by
    have h8 := mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith
  have hscale : A+8 ≤ (A+9)^2 := by nlinarith [sq_nonneg A]
  have hupper := mul_le_mul_of_nonneg_right hscale hw0
  constructor
  · nlinarith
  · by_contra hh
    have hgt : (A+9)*Real.sqrt omega < ‖p‖ := lt_of_not_ge hh
    have hpos : 0 ≤ (A+9)*Real.sqrt omega := by positivity
    nlinarith [(sq_lt_sq₀ hpos hpn).mpr hgt]

theorem spectralCaseII_momentum_bounds (b eta omega gamma C R B r : ℝ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (heta : 0 ≤ eta) (hC : 0 ≤ C)
    (hR : 0 < R) (hRr : R ≤ r) (hrB : r ≤ B)
    (hlarge : 2*(B^2/16+1) ≤ omega) (hL : eta+99/4 ≤ C*omega)
    (hCR : 2*C ≤ R^2) (hg : |gamma| ≤ 8) :
    (Real.sqrt omega/2 ≤ ‖spectralLiouvilleMomentum (-1) 1 b eta omega gamma r‖ ∧
      ‖spectralLiouvilleMomentum (-1) 1 b eta omega gamma r‖ ≤ (C/R^2+11)*Real.sqrt omega) ∧
    (Real.sqrt omega/2 ≤ ‖spectralLiouvilleMomentum 1 (-1) b eta omega (-gamma) r‖ ∧
      ‖spectralLiouvilleMomentum 1 (-1) b eta omega (-gamma) r‖ ≤ (C/R^2+11)*Real.sqrt omega) := by
  obtain ⟨hp,hm,hpa,hma⟩ := spectralCaseII_shell_frequency b eta omega C R B r
    hb hb1 heta hC hR hRr hrB hlarge hL hCR
  have hw : 1 ≤ omega := by nlinarith [sq_nonneg B]
  have hpl : omega/2 ≤ |homogeneousSpectralLocalizationFrequency 1 b eta omega r| := by
    exact le_trans (by linarith) (neg_le_abs _)
  have hml : omega/2 ≤ |homogeneousSpectralLocalizationFrequency (-1) b eta omega r| :=
    hm.trans (le_abs_self _)
  constructor
  · simpa only [spectralLiouvilleMomentum,show C/R^2+2+9 = C/R^2+11 by ring] using
      spectralWKB_momentum_shell_bounds (-1) _ gamma omega (C/R^2+2)
        (by norm_num) hw (by positivity) hpl hpa hg
  · simpa only [spectralLiouvilleMomentum,show C/R^2+2+9 = C/R^2+11 by ring] using
      spectralWKB_momentum_shell_bounds 1 _ (-gamma) omega (C/R^2+2)
        (by norm_num) hw (by positivity) hml hma (by simpa only [abs_neg] using hg)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCaseIIUniformWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual two scalar Green weights have a common frequency scale on
the fixed shell. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralCaseII_uniform_weights
    (ell : ℕ → ℕ) (b omega gamma rp dp E : ℕ → ℝ) (C R B : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (_hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hw : Tendsto omega atTop atTop) (hrp : Tendsto rp atTop atTop)
    (hp : SpectralTurningFamilyData ell 1 b omega gamma rp dp E)
    (hang : ∀ᶠ n in atTop, (ell n : ℝ)*(ell n+10)+99/4 ≤ C*omega n) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc R B,
      (Real.sqrt (omega n)/2 ≤ (spectralTurningRegularizedWeight 1 (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) (dp n) r)^2 ∧
        (spectralTurningRegularizedWeight 1 (b n) ((ell n : ℝ)*(ell n+10))
          (omega n) (gamma n) (dp n) r)^2 ≤ (C/R^2+11)*Real.sqrt (omega n)) ∧
      (Real.sqrt (omega n)/2 ≤ (Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (-gamma n) r‖)^2 ∧
        (Real.sqrt ‖spectralLiouvilleMomentum 1 (-1) (b n) ((ell n : ℝ)*(ell n+10))
          (omega n) (-gamma n) r‖)^2 ≤ (C/R^2+11)*Real.sqrt (omega n)) := by
  have hddata : ∀ᶠ n in atTop, 0 < rp n ∧ 0 ≤ dp n ∧
      0 ≤ (ell n : ℝ)*(ell n+10) ∧ |gamma n| ≤ 8 ∧
      homogeneousSpectralLocalizationFrequency 1 (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (rp n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (rp n)*(dp n)^3 = 1 := by
    filter_upwards [hp] with n hn
    exact ⟨hn.1,hn.2.1,by positivity,hn.2.2.2.2.1,hn.2.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.2⟩
  have hd := spectralTurningScale_tendsto (fun n => (ell n : ℝ)*(ell n+10)) rp dp hrp
    (hddata.mono (fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.2⟩))
  have hout := spectralTurning_regularized_outer_weights 1 b
    (fun n => (ell n : ℝ)*(ell n+10)) omega gamma rp dp 2 8 (by norm_num) hrp hddata
  filter_upwards [hp,hang,hout,hrp.eventually (eventually_ge_atTop (B+2)),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hw.eventually (eventually_ge_atTop (2*(B^2/16+1)))] with n hn ha ho hr hd hw
  intro r hrr
  have hwr := ho.1 r (hR.trans_le hrr.1) (by linarith [hrr.2])
  have hb := spectralCaseII_momentum_bounds (b n) ((ell n : ℝ)*(ell n+10)) (omega n)
    (gamma n) C R B r hn.2.2.1 hn.2.2.2.1 (by positivity) hC hR hrr.1 hrr.2 hw ha hCR hn.2.2.2.2.1
  rw [hwr,Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (norm_nonneg _)]
  exact hb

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralInwardMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An inward complex slope gives scalar mass decay even at zeros. -/

namespace DefocusingNLS

theorem spectralComplex_inward_mass (z dz alpha : ℂ) (mu delta : ℝ)
    (hmu : 0 < mu) (_hdelta : 0 ≤ delta) (halpha : alpha.re ≤ -mu)
    (herr : ‖dz-alpha*z‖ ≤ delta) :
    2*(star z*dz).re ≤ -mu*Complex.normSq z+delta^2/mu := by
  have heq : (star z*dz).re = alpha.re*Complex.normSq z+(star z*(dz-alpha*z)).re := by
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
    ring
  have hre := Complex.re_le_norm (star z*(dz-alpha*z))
  rw [norm_mul,norm_star] at hre
  have herr' : (star z*(dz-alpha*z)).re ≤ ‖z‖*delta :=
    hre.trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))
  have hyoung : 2*‖z‖*delta ≤ mu*Complex.normSq z+delta^2/mu := by
    rw [← Complex.sq_norm]
    apply (mul_le_mul_iff_right₀ hmu).mp
    have hsq := sq_nonneg (mu*‖z‖-delta)
    have hd : delta^2/mu*mu = delta^2 := div_mul_cancel₀ _ hmu.ne'
    nlinarith only [hsq,hd]
  have ha := mul_le_mul_of_nonneg_right halpha (Complex.normSq_nonneg z)
  rw [heq]
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoupledInwardMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Absorb the self-coupling part of a small local Robin error. -/

namespace DefocusingNLS

theorem spectralComplex_coupled_inward_mass (z dz w alpha : ℂ) (mu eps : ℝ)
    (hmu : 0 < mu) (heps : 0 ≤ eps) (hsmall : eps ≤ 1/2)
    (halpha : alpha.re ≤ -mu)
    (herr : ‖dz-alpha*z‖ ≤ eps*mu*(‖z‖+‖w‖)) :
    2*(star z*dz).re ≤ -(mu/2)*Complex.normSq z+2*eps^2*mu*Complex.normSq w := by
  have hm := spectralComplex_inward_mass z dz alpha mu (eps*mu*(‖z‖+‖w‖)) hmu
    (by positivity) halpha herr
  have hs : (‖z‖+‖w‖)^2 ≤ 2*(‖z‖^2+‖w‖^2) := by nlinarith [sq_nonneg (‖z‖-‖w‖)]
  have hbound : (eps*mu*(‖z‖+‖w‖))^2/mu ≤ 2*eps^2*mu*(‖z‖^2+‖w‖^2) := by
    apply (div_le_iff₀ hmu).mpr
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ eps^2*mu^2)
    nlinarith only [hh]
  have hes : 2*eps^2 ≤ 1/2 := by nlinarith
  have habs := mul_le_mul_of_nonneg_right hes (mul_nonneg hmu.le (sq_nonneg ‖z‖))
  simp only [← Complex.sq_norm] at hm ⊢
  nlinarith only [hm,hbound,habs]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMassDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrate the scalar mass inequality needed for the coupled shell. -/

open Set
namespace DefocusingNLS

theorem spectralComplex_mass_decay (a b mu C : ℝ) (hab : a ≤ b)
    (_hmu : 0 < mu) (hC : 0 ≤ C) (q dq : ℝ → ℂ)
    (hq : ContinuousOn q (Icc a b))
    (hD : ∀ r ∈ Ioo a b, HasDerivAt q (dq r) r)
    (herror : ∀ r ∈ Ioo a b, 2*(star (q r)*dq r).re ≤ -mu*Complex.normSq (q r)+mu*C) :
    Complex.normSq (q b) ≤ Real.exp (-mu*(b-a))*Complex.normSq (q a)+C := by
  let Z := fun r => Real.exp (mu*(r-a))*(Complex.normSq (q r)-C)
  have hZc : ContinuousOn Z (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_id.sub continuousOn_const).const_mul mu)).mul
        ((Complex.continuous_normSq.comp_continuousOn hq).sub continuousOn_const)
  have hZD (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt Z (Real.exp (mu*(r-a))*
        (mu*(Complex.normSq (q r)-C)+2*(star (q r)*dq r).re)) r := by
    have h := ((((hasDerivAt_id r).sub_const a).const_mul mu).exp).mul
      ((spectralComplex_normSq_hasDerivAt q (dq r) r (hD r hr)).sub_const C)
    apply h.congr_deriv
    dsimp only [id_eq]
    ring
  have hanti : AntitoneOn Z (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hZc
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      exact (hZD r hr').differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      rw [(hZD r hr').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      nlinarith only [herror r hr']
  have hz := hanti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  change Real.exp (mu*(b-a))*(Complex.normSq (q b)-C) ≤
    Real.exp (mu*(a-a))*(Complex.normSq (q a)-C) at hz
  simp only [sub_self,mul_zero,Real.exp_zero,one_mul] at hz
  have hh := mul_le_mul_of_nonneg_left hz (Real.exp_pos (-mu*(b-a))).le
  have hex : Real.exp (-mu*(b-a))*Real.exp (mu*(b-a)) = 1 := by
    rw [← Real.exp_add]
    rw [show -mu*(b-a)+mu*(b-a) = 0 by ring,Real.exp_zero]
  rw [← mul_assoc,hex,one_mul] at hh
  change Complex.normSq (q b) ≤ Real.exp (-mu*(b-a))*Complex.normSq (q a)+C
  nlinarith only [hh,mul_nonneg (Real.exp_pos (-mu*(b-a))).le hC]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoupledInwardDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An inward channel still decays when its Robin error couples to a
uniformly bounded oscillatory channel. -/

open Set
namespace DefocusingNLS

theorem spectralComplex_coupled_inward_decay (a b mu eps M : ℝ)
    (hab : a ≤ b) (hmu : 0 < mu) (heps : 0 ≤ eps) (hsmall : eps ≤ 1/2)
    (_hM : 0 ≤ M) (q dq w alpha : ℝ → ℂ)
    (hq : ContinuousOn q (Icc a b))
    (hD : ∀ r ∈ Ioo a b, HasDerivAt q (dq r) r)
    (hslope : ∀ r ∈ Ioo a b, (alpha r).re ≤ -mu)
    (herror : ∀ r ∈ Ioo a b, ‖dq r-alpha r*q r‖ ≤ eps*mu*(‖q r‖+‖w r‖))
    (hw : ∀ r ∈ Ioo a b, ‖w r‖ ≤ M) :
    Complex.normSq (q b) ≤ Real.exp (-(mu/2)*(b-a))*Complex.normSq (q a)+4*eps^2*M^2 := by
  apply spectralComplex_mass_decay a b (mu/2) (4*eps^2*M^2) hab (by positivity)
    (by positivity) q dq hq hD
  intro r hr
  have hm := spectralComplex_coupled_inward_mass (q r) (dq r) (w r) (alpha r)
    mu eps hmu heps hsmall (hslope r hr) (herror r hr)
  have hw2 : Complex.normSq (w r) ≤ M^2 := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw r hr) 2
  have hc := mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ 2*eps^2*mu)
  nlinarith only [hm,hc]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoupledInwardLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniformly bounded scaled data give a vanishing inward channel across
a shell of positive width as the spectral scale escapes. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralComplex_coupled_inward_limit (a mu eps : ℕ → ℝ) (B gap M : ℝ)
    (hgap : 0 < gap) (hM : 0 ≤ M) (hmu : Tendsto mu atTop atTop)
    (heps : Tendsto eps atTop (𝓝 0))
    (q dq w alpha : ℕ → ℝ → ℂ)
    (hdata : ∀ᶠ n in atTop, gap ≤ B-a n ∧ 0 ≤ eps n ∧
      ContinuousOn (q n) (Icc (a n) B) ∧ ‖q n (a n)‖ ≤ M ∧
      (∀ r ∈ Ioo (a n) B, HasDerivAt (q n) (dq n r) r) ∧
      (∀ r ∈ Ioo (a n) B, (alpha n r).re ≤ -mu n) ∧
      (∀ r ∈ Ioo (a n) B,
        ‖dq n r-alpha n r*q n r‖ ≤ eps n*mu n*(‖q n r‖+‖w n r‖)) ∧
      ∀ r ∈ Ioo (a n) B, ‖w n r‖ ≤ M) :
    Tendsto (fun n => q n B) atTop (𝓝 0) := by
  have hexp : Tendsto (fun n => Real.exp (-(mu n*gap/2))) atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp (hmu.atTop_mul_const (half_pos hgap)) using 1
    all_goals try with_reducible_and_instances rfl
    funext n
    congr 1
    ring
  have hrhs : Tendsto (fun n => Real.exp (-(mu n*gap/2))*M^2+4*(eps n)^2*M^2) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_pow (by norm_num : 2 ≠ 0),mul_zero,add_zero] using
      (hexp.mul_const (M^2)).add (((heps.pow 2).const_mul 4).mul_const (M^2))
  have hb : ∀ᶠ n in atTop, ‖q n B‖^2 ≤ Real.exp (-(mu n*gap/2))*M^2+4*(eps n)^2*M^2 := by
    filter_upwards [hdata,hmu.eventually (eventually_gt_atTop 0),
      heps.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hmn hen
    have hab : a n ≤ B := by linarith [hn.1]
    have hd := spectralComplex_coupled_inward_decay (a n) B (mu n) (eps n) M hab hmn
      hn.2.1 hen.le hM (q n) (dq n) (w n) (alpha n) hn.2.2.1 hn.2.2.2.2.1
      hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2
    have hi : Complex.normSq (q n (a n)) ≤ M^2 := by
      rw [← Complex.sq_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) hn.2.2.2.1 2
    have he : Real.exp (-(mu n/2)*(B-a n)) ≤ Real.exp (-(mu n*gap/2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hn.1]
    rw [← Complex.sq_norm] at hd
    exact hd.trans (add_le_add
      ((mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right he (sq_nonneg M))) le_rfl)
  have hs : Tendsto (fun n => ‖q n B‖^2) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun n => sq_nonneg _)) hb hrhs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleInverseEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-radius Liouville transformation also controls the physical
Cauchy energy from its transformed value and derivative. -/

namespace DefocusingNLS

private theorem inverse_scalar_energy (S u v : ℂ) (L : ℝ) (_hL : 0 ≤ L) (hS : ‖S‖ ≤ L) :
    ‖u‖^2+‖v‖^2 ≤ (3+2*L^2)*(‖u‖^2+‖v+S*u‖^2) := by
  have htri : ‖v‖ ≤ ‖v+S*u‖+L*‖u‖ := by
    have he : v=(v+S*u)-S*u := by ring
    calc
      ‖v‖ = ‖(v+S*u)-S*u‖ := congrArg norm he
      _ ≤ ‖v+S*u‖+‖S*u‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul]; gcongr
  have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb : ‖v‖^2 ≤ 2*‖v+S*u‖^2+2*L^2*‖u‖^2 := by
    nlinarith [sq_nonneg (‖v+S*u‖-L*‖u‖)]
  nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg ‖v+S*u‖),sq_nonneg ‖u‖,sq_nonneg ‖v+S*u‖]

theorem spectralLiouvilleState_inverse_energy (h r : ℝ) (hh : |h| ≤ 1) (hr : 0 < r)
    (u v : ℂ) :
    r^11*(‖u‖^2+‖v‖^2) ≤ (3+2*(11/(2*r)+r/4)^2)*
      (‖homogeneousSpectralLocalizationFactor h r*u‖^2+
        ‖homogeneousSpectralLocalizationFactor h r*(v+homogeneousSpectralLocalizationSlope h r*u)‖^2) := by
  have hb := inverse_scalar_energy (homogeneousSpectralLocalizationSlope h r) u v
    (11/(2*r)+r/4) (by positivity) (spectralLiouvilleSlope_shell_bound h r r r hh hr le_rfl le_rfl)
  have he := mul_le_mul_of_nonneg_left hb (pow_nonneg hr.le 11)
  simp only [norm_mul,mul_pow,spectralLiouvilleFactor_norm_sq h r hr]
  nlinarith only [he]

theorem spectralPhysicalLiouvillePair_inverse_energy (r : ℝ) (hr : 0 < r) (f g : ℝ → ℂ) :
    spectralPhysicalShellDensity f g r ≤ (3+2*(11/(2*r)+r/4)^2)*
      (‖(spectralPhysicalLiouvillePair f g r).1.1‖^2+
        ‖(spectralPhysicalLiouvillePair f g r).1.2‖^2+
        ‖(spectralPhysicalLiouvillePair f g r).2.1‖^2+
        ‖(spectralPhysicalLiouvillePair f g r).2.2‖^2) := by
  have hp := spectralLiouvilleState_inverse_energy 1 r (by norm_num) hr (f r) (deriv f r)
  have hm := spectralLiouvilleState_inverse_energy (-1) r (by norm_num) hr (g r) (deriv g r)
  dsimp only [spectralPhysicalShellDensity,spectralPhysicalLiouvillePair,homogeneousSpectralLocalizationState]
  nlinarith only [hp,hm]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleEnergyLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded transformed Cauchy data give bounded physical boundary energy. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralPhysicalLiouvillePair_eventual_energy_bound
    (B M : ℝ) (hB : 0 < B) (_hM : 0 ≤ M)
    (omega : ℕ → ℝ) (hw : Tendsto omega atTop atTop) (f g : ℕ → ℝ → ℂ)
    (hp : Tendsto (fun n => (Real.sqrt (omega n) : ℂ)*
      (spectralPhysicalLiouvillePair (f n) (g n) B).1.1) atTop (𝓝 0))
    (hdp : Tendsto (fun n => (spectralPhysicalLiouvillePair (f n) (g n) B).1.2) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop,
      ‖(spectralPhysicalLiouvillePair (f n) (g n) B).2.2‖^2+
        omega n*‖(spectralPhysicalLiouvillePair (f n) (g n) B).2.1‖^2 ≤ M) :
    ∀ᶠ n in atTop, spectralPhysicalShellDensity (f n) (g n) B ≤
      (3+2*(11/(2*B)+B/4)^2)*(2+M) := by
  have hp' : Tendsto (fun n => ‖(Real.sqrt (omega n) : ℂ)*
      (spectralPhysicalLiouvillePair (f n) (g n) B).1.1‖^2) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using hp.norm.pow 2
  have hdp' : Tendsto (fun n => ‖(spectralPhysicalLiouvillePair (f n) (g n) B).1.2‖^2)
      atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using hdp.norm.pow 2
  filter_upwards [hm,hw.eventually (eventually_ge_atTop 1),
    hp'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    hdp'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))] with n hmn hwn hpn hdn
  have hw0 : 0 ≤ omega n := by linarith
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hw0] at hpn
  have hvalp : ‖(spectralPhysicalLiouvillePair (f n) (g n) B).1.1‖^2 ≤ 1 := by
    nlinarith [sq_nonneg ‖(spectralPhysicalLiouvillePair (f n) (g n) B).1.1‖]
  have hvalm : ‖(spectralPhysicalLiouvillePair (f n) (g n) B).2.1‖^2+
      ‖(spectralPhysicalLiouvillePair (f n) (g n) B).2.2‖^2 ≤ M := by
    nlinarith [sq_nonneg ‖(spectralPhysicalLiouvillePair (f n) (g n) B).2.1‖]
  exact (spectralPhysicalLiouvillePair_inverse_energy B hB (f n) (g n)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleValueDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second Liouville coordinate is the actual derivative of the first. -/

namespace DefocusingNLS

theorem spectralLiouville_value_hasDerivAt (h r : ℝ) (hr : 0 < r)
    (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) :
    HasDerivAt (fun t => (homogeneousSpectralLocalizationState h (fun x => (f x,deriv f x)) t).1)
      (homogeneousSpectralLocalizationState h (fun x => (f x,deriv f x)) r).2 r := by
  have hA := homogeneousSpectralLocalizationFactor_hasDerivAt h r hr
  have hd := (hf.differentiable (by norm_num) r).hasDerivAt
  apply (hA.mul hd).congr_deriv
  dsimp only [homogeneousSpectralLocalizationState]
  ring

theorem spectralPhysicalLiouvillePair_value_hasDerivAt (r : ℝ) (hr : 0 < r)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    HasDerivAt (fun t => (spectralPhysicalLiouvillePair f g t).1.1)
      (spectralPhysicalLiouvillePair f g r).1.2 r ∧
    HasDerivAt (fun t => (spectralPhysicalLiouvillePair f g t).2.1)
      (spectralPhysicalLiouvillePair f g r).2.2 r :=
  ⟨spectralLiouville_value_hasDerivAt 1 r hr f hf,
    spectralLiouville_value_hasDerivAt (-1) r hr g hg⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinNormBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Norm bounds and coercivity of the local diagonal Robin relation. -/

open Set
namespace DefocusingNLS

theorem SpectralScalarBoundarySystem.inner_slope_norm {R E A : ℝ}
    (S : SpectralScalarBoundarySystem R E A) (hRE : R ≤ E) (J : ℝ)
    (hext : ∀ z : ℂ, ∀ r ∈ Icc R E,
      spectralShellNorm (S.k r) (S.extension z r) ≤ J*S.k R*‖z‖) :
    ‖(S.U R).2/(S.U R).1‖ ≤ J*(S.k R)^2 := by
  have hk := S.positive_k R ⟨le_rfl,hRE⟩
  have hs := spectralShellNorm_slope (S.k R) hk (S.extension 1 R)
  have he := hext 1 R ⟨le_rfl,hRE⟩
  have hid : (S.extension 1 R).2 = (S.U R).2/(S.U R).1 := by
    simp only [SpectralScalarBoundarySystem.extension,Prod.smul_snd,smul_eq_mul]
    ring
  rw [hid] at hs
  simp only [norm_one,mul_one] at he
  exact (hs.trans (mul_le_mul_of_nonneg_left he hk.le)).trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellInnerRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coupled Green error gives both local Robin errors, including when
one of the channel values is zero. -/

open Set
namespace DefocusingNLS

theorem spectralCoupled_inner_robin_bound {R E A : ℝ}
    (Sp Sm : SpectralScalarBoundarySystem R E A) (hRE : R ≤ E)
    (q : (ℂ × ℂ) × (ℂ × ℂ)) (eps : ℝ)
    (herr : spectralShellPairNorm (Sp.k R) (Sm.k R)
      (q-(Sp.extension q.1.1 R,Sm.extension q.2.1 R)) ≤
      eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖)) :
    ‖q.1.2-((Sp.U R).2/(Sp.U R).1)*q.1.1‖ ≤
      Sp.k R*(eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖)) ∧
    ‖q.2.2-((Sm.U R).2/(Sm.U R).1)*q.2.1‖ ≤
      Sm.k R*(eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖)) := by
  constructor
  · apply Sp.inner_slope_bound hRE q.1
    exact (le_max_left _ _).trans herr
  · apply Sm.inner_slope_bound hRE q.2
    exact (le_max_right _ _).trans herr

theorem spectralCoupled_inner_robin_scaled {R E A : ℝ}
    (Sp Sm : SpectralScalarBoundarySystem R E A) (hRE : R ≤ E)
    (q : (ℂ × ℂ) × (ℂ × ℂ)) (eps C : ℝ) (heps : 0 ≤ eps)
    (hp : (Sp.k R)^2 ≤ C) (hm : (Sm.k R)^2 ≤ C)
    (herr : spectralShellPairNorm (Sp.k R) (Sm.k R)
      (q-(Sp.extension q.1.1 R,Sm.extension q.2.1 R)) ≤
      eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖)) :
    ‖q.1.2-((Sp.U R).2/(Sp.U R).1)*q.1.1‖ ≤ eps*C*(‖q.1.1‖+‖q.2.1‖) ∧
    ‖q.2.2-((Sm.U R).2/(Sm.U R).1)*q.2.1‖ ≤ eps*C*(‖q.1.1‖+‖q.2.1‖) := by
  have hkp := (Sp.positive_k R ⟨le_rfl,hRE⟩).le
  have hkm := (Sm.positive_k R ⟨le_rfl,hRE⟩).le
  have hc : Sp.k R*Sm.k R ≤ C := by nlinarith [sq_nonneg (Sp.k R-Sm.k R)]
  have hmax : max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖) ≤
      Sp.k R*‖q.1.1‖+Sm.k R*‖q.2.1‖ :=
    max_le (le_add_of_nonneg_right (mul_nonneg hkm (norm_nonneg _)))
      (le_add_of_nonneg_left (mul_nonneg hkp (norm_nonneg _)))
  have hb := spectralCoupled_inner_robin_bound Sp Sm hRE q eps herr
  constructor
  · apply hb.1.trans
    calc
      _ ≤ Sp.k R*(eps*(Sp.k R*‖q.1.1‖+Sm.k R*‖q.2.1‖)) := by gcongr
      _ = eps*((Sp.k R)^2*‖q.1.1‖+(Sp.k R*Sm.k R)*‖q.2.1‖) := by ring
      _ ≤ eps*(C*‖q.1.1‖+C*‖q.2.1‖) := by gcongr
      _ = _ := by ring
  · apply hb.2.trans
    calc
      _ ≤ Sm.k R*(eps*(Sp.k R*‖q.1.1‖+Sm.k R*‖q.2.1‖)) := by gcongr
      _ = eps*((Sp.k R*Sm.k R)*‖q.1.1‖+(Sm.k R)^2*‖q.2.1‖) := by ring
      _ ≤ eps*(C*‖q.1.1‖+C*‖q.2.1‖) := by gcongr
      _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNaturalRadius
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the natural remote radius; its escape follows from the
angular-dominated hypothesis rather than an additional radius assumption. -/

open Filter
namespace DefocusingNLS

theorem spectralNaturalRadius_data (ell : ℕ) (omega : ℝ) :
    0 < spectralNaturalRadius ell omega ∧
    (spectralNaturalRadius ell omega)^2 = 256*max ((ell : ℝ)+1) omega := by
  have hs : 0 < max ((ell : ℝ)+1) omega :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨by dsimp only [spectralNaturalRadius] <;> positivity,?_⟩
  dsimp only [spectralNaturalRadius]
  rw [mul_pow,Real.sq_sqrt hs.le]
  norm_num

theorem spectralNaturalRadius_frequency_tendsto (ell : ℕ → ℕ) (omega : ℕ → ℝ)
    (hw : Tendsto omega atTop atTop) :
    Tendsto (fun n => spectralNaturalRadius (ell n) (omega n)) atTop atTop := by
  apply tendsto_atTop_mono _ (Real.tendsto_sqrt_atTop.comp hw)
  intro n
  have hm := Real.sqrt_le_sqrt (le_max_right ((ell n : ℝ)+1) (omega n))
  dsimp only [spectralNaturalRadius,Function.comp_def]
  nlinarith [Real.sqrt_nonneg (max ((ell n : ℝ)+1) (omega n))]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIIUniformShell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual mixed Case II eigenpair has uniformly vanishing shell
correction and a no-turn comparison with the precise outgoing slope. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_uniform_shell
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (C R B : ℝ) (hC : 0 ≤ C) (hR : innerBoundaryRadius < R) (hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hangular : ∀ᶠ i in atTop, (ell i : ℝ)*(ell i+10)+99/4 ≤ C*(lam i).im)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0)) :
    let b := fun i => radialShootingB (profileMatchingParameter (z i))
    let gamma := fun i => radialShootingA (s i)+(lam i).re-3
    let E := fun i => spectralNaturalRadius (ell i) (lam i).im
    let dp := fun i => spectralTurningRootScale ((ell i : ℝ)*(ell i+10))
      (spectralTurningRoot 1 (b i) ((ell i : ℝ)*(ell i+10)) (lam i).im)
    ∃ (φ : ℕ → ℕ) (K J : ℝ) (kap eps : ℕ → ℝ),
      StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧ Tendsto kap atTop atTop ∧
      (∀ n, 0 ≤ eps n) ∧ Tendsto eps atTop (𝓝 0) ∧
      ∀ delta : ℝ, 0 < delta → ∀ᶠ n in atTop, ∀ L ∈ Icc R B,
      ∃ Sp Sm : SpectralScalarBoundarySystem L (E (φ n)) K,
        SpectralTurningComparison Sp J 1 (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (lam (φ n)).im (gamma (φ n)) (dp (φ n)) ∧
        SpectralNoTurnComparison Sm J (eps n) (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (lam (φ n)).im (-gamma (φ n)) ∧
        let q := spectralPhysicalLiouvillePair (f (φ n)) (g (φ n))
        ∀ r ∈ Icc L (E (φ n)),
          spectralShellPairNorm (Sp.k r) (Sm.k r) (q r) ≤
            2*(J*max (Sp.k L*‖(q L).1.1‖) (Sm.k L*‖(q L).2.1‖)) ∧
          spectralShellPairNorm (Sp.k r) (Sm.k r)
            (q r-(Sp.extension (q L).1.1 r,Sm.extension (q L).2.1 r)) ≤
              delta*max (Sp.k L*‖(q L).1.1‖) (Sm.k L*‖(q L).2.1‖) := by
  dsimp only
  let b := fun i => radialShootingB (profileMatchingParameter (z i))
  let gamma := fun i => radialShootingA (s i)+(lam i).re-3
  let E := fun i => spectralNaturalRadius (ell i) (lam i).im
  have hE : Tendsto E atTop atTop := spectralNaturalRadius_frequency_tendsto ell _ hw
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  have hscale : ∀ᶠ i in atTop, (E i)^2 = 256*max ((ell i : ℝ)+1) |(lam i).im| := by
    filter_upwards [hw.eventually (eventually_ge_atTop 0)] with i hi
    rw [abs_of_nonneg hi]
    exact (spectralNaturalRadius_data (ell i) (lam i).im).2
  have hdata : ∀ᶠ i in atTop, 0 ≤ b i ∧ b i ≤ 1 ∧ |gamma i| ≤ 8 ∧ 0 < E i ∧
      (ell i : ℝ)*(ell i+10)+99/4 ≤ C*(lam i).im ∧
      (E i)^2 = 256*max ((ell i : ℝ)+1) (lam i).im := by
    filter_upwards [hangular] with i hi
    have hb := (radialShooting_geometry (profileMatchingParameter (z i))).1
    have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
    refine ⟨by dsimp only [b] <;> linarith [hb.1],by dsimp only [b] <;> linarith [hb.2],?_,
      (spectralNaturalRadius_data (ell i) (lam i).im).1,hi,(spectralNaturalRadius_data (ell i) (lam i).im).2⟩
    dsimp only [gamma]
    exact abs_le.mpr ⟨by linarith [hhalf i],by linarith [hupper i]⟩
  obtain ⟨φ,K,J,kap,eps,hφ,hK,hJ,hkap,heps,heps0,hcomp⟩ :=
    spectralCaseII_uniform_comparisons ell b (fun i => (lam i).im) gamma E C R B hC hR0 hRB hCR hw hdata
  refine ⟨φ,K,J,kap,eps,hφ,hK,hJ,hkap,heps,heps0,?_⟩
  intro delta hdelta
  have herr := spectralMatched_uniform_shell_vanishing (s ∘ φ) (hs.comp hφ) (z ∘ φ) z0
    (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i)) N hN
    (lam ∘ φ) (ell ∘ φ) (fun i => hhalf (φ i)) (fun i => hupper (φ i)) (E ∘ φ)
    (hE.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hscale) (f ∘ φ) (g ∘ φ)
    (fun i => hf (φ i)) (fun i => hg (φ i)) (fun i => he (φ i))
    (fun i => hbounded (φ i)) (fun i => hL2f (φ i)) (fun i => hL2g (φ i))
    1 R (by norm_num) hR K J hK hJ kap hkap delta hdelta
  filter_upwards [hcomp,herr,(hE.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop B)] with i hci hei hBE
  intro L hL
  obtain ⟨Sp,Sm,hsp,hsm,hkp,hkm⟩ := hci L hL
  refine ⟨Sp,Sm,hsp,hsm,?_⟩
  apply hei L ⟨hL.1,hL.2.trans hBE⟩ Sp Sm hsp.2.1
    (by simpa only [Complex.ofReal_neg,gamma,b,Function.comp_def] using hsm.2.1)
  · simpa only [Complex.ofReal_one,one_mul,b,Function.comp_def] using hsp.2.2.1
  · exact hsm.2.2.1
  · exact hkp
  · exact hkm
  · exact hsp.2.2.2.1
  · exact hsm.2.2.2.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIIRobinData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local inward Robin data for the actual mixed high-frequency eigenpair. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_robin_data
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (C R B : ℝ) (hC : 0 ≤ C) (hR : innerBoundaryRadius < R) (hRB : R ≤ B) (hCR : 2*C ≤ R^2)
    (hangular : ∀ᶠ i in atTop, (ell i : ℝ)*(ell i+10)+99/4 ≤ C*(lam i).im)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0)) :
    ∃ (φ : ℕ → ℕ) (A : ℝ), StrictMono φ ∧ 0 ≤ A ∧
      ∀ delta : ℝ, 0 < delta → ∀ᶠ n in atTop, ∀ r ∈ Icc R B,
        ∃ alpha : ℂ, alpha.re ≤ -Real.sqrt (lam (φ n)).im/48 ∧
          ‖alpha‖ ≤ A*Real.sqrt (lam (φ n)).im ∧
          let q := spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) r
          ‖q.1.2-alpha*q.1.1‖ ≤ delta*(C/R^2+11)*Real.sqrt (lam (φ n)).im*
            (‖q.1.1‖+‖q.2.1‖) := by
  let b := fun i => radialShootingB (profileMatchingParameter (z i))
  let gamma := fun i => radialShootingA (s i)+(lam i).re-3
  let E := fun i => spectralNaturalRadius (ell i) (lam i).im
  have hE : Tendsto E atTop atTop := spectralNaturalRadius_frequency_tendsto ell _ hw
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  have hdata : ∀ᶠ i in atTop, 0 ≤ b i ∧ b i ≤ 1 ∧ |gamma i| ≤ 8 ∧ 0 < E i ∧
      (ell i : ℝ)*(ell i+10)+99/4 ≤ C*(lam i).im ∧
      (E i)^2 = 256*max ((ell i : ℝ)+1) (lam i).im := by
    filter_upwards [hangular] with i hi
    have hb := (radialShooting_geometry (profileMatchingParameter (z i))).1
    have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
    refine ⟨by dsimp only [b] <;> linarith [hb.1],by dsimp only [b] <;> linarith [hb.2],?_,
      (spectralNaturalRadius_data (ell i) (lam i).im).1,hi,(spectralNaturalRadius_data (ell i) (lam i).im).2⟩
    dsimp only [gamma]
    exact abs_le.mpr ⟨by linarith [hhalf i],by linarith [hupper i]⟩
  obtain ⟨hrp,hdp,hdpp,hp⟩ := spectralTurningRoot_caseII_data ell b (fun i => (lam i).im) gamma E hw (by
    filter_upwards [hdata,hw.eventually (eventually_ge_atTop 0)] with i hi hwi
    exact ⟨hi.1,hi.2.1,hwi,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.2⟩)
  have hweights := spectralCaseII_uniform_weights ell b (fun i => (lam i).im) gamma _ _ E C R B
    hC hR0 hRB hCR hw hrp hp hangular
  obtain ⟨φ,K,J,kap,eps,hφ,hK,hJ,hkap,heps,heps0,hshell⟩ :=
    spectralMatched_caseII_uniform_shell s hs z z0 hz hX hmatch N hN lam ell hhalf hupper
      hw C R B hC hR hRB hCR hangular f g hf hg he hbounded hL2f hL2g
  let D := C/R^2+11
  have hD : 0 < D := by dsimp only [D] <;> positivity
  refine ⟨φ,J*D,hφ,mul_nonneg hJ hD.le,?_⟩
  intro delta hdelta
  filter_upwards [hshell delta hdelta,hφ.tendsto_atTop.eventually hweights,
    (hE.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop B)] with n hsn hwn hBE
  intro r hr
  obtain ⟨Sp,Sm,hsp,hsm,herr⟩ := hsn r hr
  have hws := hwn r hr
  have hEr : r ≤ E (φ n) := hr.2.trans hBE
  have hkp' : (Sp.k r)^2 ≤ D*Real.sqrt (lam (φ n)).im := by
    rw [hsp.1]
    exact hws.1.2
  have hkm' : (Sm.k r)^2 ≤ D*Real.sqrt (lam (φ n)).im := by
    rw [hsm.1]
    exact hws.2.2
  refine ⟨(Sp.U r).2/(Sp.U r).1,?_,?_,?_⟩
  · have hslope := hsp.2.2.2.2.1
    have hlo : Real.sqrt (lam (φ n)).im/2 ≤ (Sp.k r)^2 := by rw [hsp.1]; exact hws.1.1
    linarith
  · exact (Sp.inner_slope_norm hEr J hsp.2.2.2.1).trans (by
      calc J*(Sp.k r)^2 ≤ J*(D*Real.sqrt (lam (φ n)).im) := mul_le_mul_of_nonneg_left hkp' hJ
           _ = _ := by ring)
  · have he := (spectralCoupled_inner_robin_scaled Sp Sm hEr
        (spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) r) delta
        (D*Real.sqrt (lam (φ n)).im) hdelta.le hkp' hkm' (herr r ⟨le_rfl,hEr⟩).2).1
    convert he using 1
    all_goals try with_reducible_and_instances rfl
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellInwardLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniformly small local Robin error and bounded oscillatory channel
force the rescaled inward channel to vanish at the far end of a shell. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralShell_inward_limit
    (omega : ℕ → ℝ) (R B D A M : ℝ) (hRB : R < B)
    (hD : 0 ≤ D) (_hA : 0 ≤ A) (hM : 0 ≤ M)
    (hw : Tendsto omega atTop atTop)
    (q dq w : ℕ → ℝ → ℂ)
    (hc : ∀ n, ContinuousOn (q n) (Icc R B))
    (hd : ∀ n r, r ∈ Ioo R B → HasDerivAt (q n) (dq n r) r)
    (hg : ∀ᶠ n in atTop, ∃ a ∈ Icc R ((R+B)/2),
      omega n*‖q n a‖^2 ≤ M ∧ ∀ r ∈ Icc a B, omega n*‖w n r‖^2 ≤ M)
    (hs : ∀ delta : ℝ, 0 < delta → ∀ᶠ n in atTop, ∀ r ∈ Icc R B,
      ∃ alpha : ℂ, alpha.re ≤ -Real.sqrt (omega n)/48 ∧
        ‖alpha‖ ≤ A*Real.sqrt (omega n) ∧
        ‖dq n r-alpha*q n r‖ ≤ delta*D*Real.sqrt (omega n)*(‖q n r‖+‖w n r‖)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (Real.sqrt (omega (φ n)) : ℂ)*q (φ n) B) atTop (𝓝 0) ∧
      Tendsto (fun n => dq (φ n) B) atTop (𝓝 0) := by
  classical
  let delta := fun n : ℕ => 1/((n : ℝ)+1)
  have hdelta : ∀ n, 0 < delta n := by intro n; dsimp only [delta] <;> positivity
  have hdelta0 : Tendsto delta atTop (𝓝 0) := by
    simpa only [delta] using tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,hφ,hall⟩ := extraction_forall_of_eventually (fun n =>
    (hw.eventually (eventually_gt_atTop 0)).and (hg.and (hs (delta n) (hdelta n))))
  choose a ha hqa hwa using fun n => (hall n).2.1
  let nu := fun n => Real.sqrt (omega (φ n))
  have hnu : ∀ n, 0 < nu n := fun n => Real.sqrt_pos.mpr (hall n).1
  have hnu2 : ∀ n, (nu n)^2 = omega (φ n) := fun n => Real.sq_sqrt (hall n).1.le
  have hnulim : Tendsto nu atTop atTop := Real.tendsto_sqrt_atTop.comp (hw.comp hφ.tendsto_atTop)
  have hals : ∀ n r, r ∈ Icc R B → ∃ alpha : ℂ,
      alpha.re ≤ -nu n/48 ∧ ‖alpha‖ ≤ A*nu n ∧
      ‖dq (φ n) r-alpha*q (φ n) r‖ ≤ delta n*D*nu n*(‖q (φ n) r‖+‖w (φ n) r‖) :=
    fun n => (hall n).2.2
  let alpha := fun n r => if hr : r ∈ Icc R B then (hals n r hr).choose else 0
  have halpha n r (hr : r ∈ Icc R B) :
      (alpha n r).re ≤ -nu n/48 ∧ ‖alpha n r‖ ≤ A*nu n ∧
      ‖dq (φ n) r-alpha n r*q (φ n) r‖ ≤ delta n*D*nu n*(‖q (φ n) r‖+‖w (φ n) r‖) := by
    simpa only [alpha,dite_eq_left hr] using (hals n r hr).choose_spec
  let Q := fun n r => (nu n : ℂ)*q (φ n) r
  let dQ := fun n r => (nu n : ℂ)*dq (φ n) r
  let W := fun n r => (nu n : ℂ)*w (φ n) r
  have hQnorm n r : ‖Q n r‖ = nu n*‖q (φ n) r‖ := by
    simp only [Q,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hnu n)]
  have hWnorm n r : ‖W n r‖ = nu n*‖w (φ n) r‖ := by
    simp only [W,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hnu n)]
  have hinit n : ‖Q n (a n)‖ ≤ Real.sqrt M := by
    apply (Real.le_sqrt (norm_nonneg _) hM).mpr
    rw [hQnorm,mul_pow,hnu2]
    exact hqa n
  have hbound n r (hr : r ∈ Icc (a n) B) : ‖W n r‖ ≤ Real.sqrt M := by
    apply (Real.le_sqrt (norm_nonneg _) hM).mpr
    rw [hWnorm,mul_pow,hnu2]
    exact hwa n r hr
  have hscaled n r (hr : r ∈ Icc R B) :
      ‖dQ n r-alpha n r*Q n r‖ ≤ (48*D*delta n)*(nu n/48)*(‖Q n r‖+‖W n r‖) := by
    have heq : dQ n r-alpha n r*Q n r =
        (nu n : ℂ)*(dq (φ n) r-alpha n r*q (φ n) r) := by dsimp only [dQ,Q] <;> ring
    rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hnu n)]
    calc
      _ ≤ nu n*(delta n*D*nu n*(‖q (φ n) r‖+‖w (φ n) r‖)) :=
        mul_le_mul_of_nonneg_left (halpha n r hr).2.2 (hnu n).le
      _ = _ := by rw [hQnorm,hWnorm]; ring
  have hlimit : Tendsto (fun n => Q n B) atTop (𝓝 0) := by
    apply spectralComplex_coupled_inward_limit a (fun n => nu n/48) (fun n => 48*D*delta n)
      B ((B-R)/2) (Real.sqrt M) (by linarith) (Real.sqrt_nonneg _)
      (hnulim.atTop_div_const (by norm_num)) (by simpa using hdelta0.const_mul (48*D)) Q dQ W alpha
    apply Eventually.of_forall
    intro n
    refine ⟨by linarith [(ha n).2],by positivity,?_,hinit n,?_,?_,?_,?_⟩
    · exact continuousOn_const.mul ((hc (φ n)).mono (by intro r hr; exact ⟨(ha n).1.trans hr.1,hr.2⟩))
    · intro r hr
      exact (hd (φ n) r ⟨lt_of_le_of_lt (ha n).1 hr.1,hr.2⟩).const_mul _
    · intro r hr
      simpa only [neg_div] using (halpha n r ⟨(ha n).1.trans hr.1.le,hr.2.le⟩).1
    · intro r hr
      exact hscaled n r ⟨(ha n).1.trans hr.1.le,hr.2.le⟩
    · intro r hr
      exact hbound n r ⟨hr.1.le,hr.2.le⟩
  refine ⟨φ,hφ,hlimit,?_⟩
  have hBn : B ∈ Icc R B := ⟨hRB.le,le_rfl⟩
  have hBbound n : ‖W n B‖ ≤ Real.sqrt M := hbound n B ⟨by linarith [(ha n).2],le_rfl⟩
  have hnormlim := tendsto_zero_iff_norm_tendsto_zero.mp hlimit
  have hrhs : Tendsto (fun n => A*‖Q n B‖+delta n*D*(‖Q n B‖+Real.sqrt M)) atTop (𝓝 0) := by
    convert (hnormlim.const_mul A).add ((hdelta0.mul_const D).mul (hnormlim.add_const (Real.sqrt M))) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ hrhs
  apply Eventually.of_forall
  intro n
  calc
    ‖dq (φ n) B‖ ≤ ‖alpha n B*q (φ n) B‖+‖dq (φ n) B-alpha n B*q (φ n) B‖ := norm_le_insert' _ _
    _ ≤ (A*nu n)*‖q (φ n) B‖+delta n*D*nu n*(‖q (φ n) B‖+‖w (φ n) B‖) :=
      add_le_add (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (halpha n B hBn).2.1 (norm_nonneg _))
        (halpha n B hBn).2.2
    _ = A*‖Q n B‖+delta n*D*(‖Q n B‖+‖W n B‖) := by rw [hQnorm,hWnorm]; ring
    _ ≤ _ := by gcongr; exact hBbound n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIIPositiveBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive channel of an actual normalized Case II eigenpair
vanishes at the far boundary of the fixed shell. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_positive_boundary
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (Real.sqrt (lam (φ n)).im : ℂ)*
        (spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) B).1.1) atTop (𝓝 0) ∧
      Tendsto (fun n => (spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) B).1.2) atTop (𝓝 0) := by
  obtain ⟨φ,M,hφ,hM,henergy⟩ := spectralMatched_caseII_oscillatory_bound s hs z z0 hz hX hmatch
    N hN lam ell hhalf hupper hw C R B hC hR hRB hCR hangular f g hf hg he hbounded hL2f hL2g hnorm
  obtain ⟨ψ,A,hψ,hA,hrobin⟩ := spectralMatched_caseII_robin_data (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i)) N hN
    (lam ∘ φ) (ell ∘ φ) (fun i => hhalf (φ i)) (fun i => hupper (φ i))
    (hw.comp hφ.tendsto_atTop) C R B hC hR hRB.le hCR
    (hφ.tendsto_atTop.eventually hangular) (f ∘ φ) (g ∘ φ)
    (fun i => hf (φ i)) (fun i => hg (φ i)) (fun i => he (φ i))
    (fun i => hbounded (φ i)) (fun i => hL2f (φ i)) (fun i => hL2g (φ i))
  let p := fun n r => spectralPhysicalLiouvillePair (f (φ (ψ n))) (g (φ (ψ n))) r
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  have hpc n : ContinuousOn (p n) (Icc R B) :=
    spectralPhysicalLiouvillePair_continuous_shell R B hR0 _ _ (hf _) (hg _)
  have hgood : ∀ᶠ n in atTop, ∃ a ∈ Icc R ((R+B)/2),
      (lam (φ (ψ n))).im*‖(p n a).1.1‖^2 ≤ M ∧
      ∀ r ∈ Icc a B, (lam (φ (ψ n))).im*‖(p n r).2.1‖^2 ≤ M := by
    filter_upwards [hψ.tendsto_atTop.eventually henergy] with n hn
    obtain ⟨a,ha,hqa,hwa⟩ := hn
    refine ⟨a,ha,hqa,?_⟩
    intro r hr
    have hi := hwa r hr
    dsimp only at hi
    nlinarith only [hi,sq_nonneg ‖(p n r).2.2‖]
  obtain ⟨χ,hχ,hvalue,hderiv⟩ := spectralShell_inward_limit
    (fun n => (lam (φ (ψ n))).im) R B (C/R^2+11) A M hRB (by positivity) hA hM
    (hw.comp (hφ.comp hψ).tendsto_atTop) (fun n r => (p n r).1.1)
    (fun n r => (p n r).1.2) (fun n r => (p n r).2.1) (fun n => (hpc n).fst.fst)
    (fun n r hr => (spectralPhysicalLiouvillePair_value_hasDerivAt r
      (hR0.trans hr.1) _ _ (hf _) (hg _)).1) hgood hrobin
  exact ⟨φ ∘ ψ ∘ χ,hφ.comp (hψ.comp hχ),hvalue,hderiv⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIIBoundaryEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized Case II shell gives a uniformly bounded physical Cauchy
trace on a subsequence, with no boundary-data assumption. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_boundary_energy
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
      spectralPhysicalShellDensity (f (φ n)) (g (φ n)) B ≤ M := by
  obtain ⟨φ,M,hφ,hM,henergy⟩ := spectralMatched_caseII_oscillatory_bound s hs z z0 hz hX hmatch
    N hN lam ell hhalf hupper hw C R B hC hR hRB hCR hangular f g hf hg he hbounded hL2f hL2g hnorm
  obtain ⟨ψ,hψ,hp,hdp⟩ := spectralMatched_caseII_positive_boundary (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i)) N hN
    (lam ∘ φ) (ell ∘ φ) (fun i => hhalf (φ i)) (fun i => hupper (φ i))
    (hw.comp hφ.tendsto_atTop) C R B hC hR hRB hCR
    (hφ.tendsto_atTop.eventually hangular) (f ∘ φ) (g ∘ φ)
    (fun i => hf (φ i)) (fun i => hg (φ i)) (fun i => he (φ i))
    (fun i => hbounded (φ i)) (fun i => hL2f (φ i)) (fun i => hL2g (φ i)) (fun i => hnorm (φ i))
  have hB : 0 < B := by linarith [innerBoundaryRadius_bounds.1]
  refine ⟨φ ∘ ψ,(3+2*(11/(2*B)+B/4)^2)*(2+M),hφ.comp hψ,by positivity,?_⟩
  apply spectralPhysicalLiouvillePair_eventual_energy_bound B M hB hM
    (fun n => (lam (φ (ψ n))).im) (hw.comp (hφ.comp hψ).tendsto_atTop)
    (f ∘ φ ∘ ψ) (g ∘ φ ∘ ψ) hp hdp
  filter_upwards [hψ.tendsto_atTop.eventually henergy] with n hn
  obtain ⟨a,ha,_,hneg⟩ := hn
  exact hneg B ⟨by linarith [ha.2],le_rfl⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialShellNormalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A unit full radial energy bounds every interior shell used for the
high-frequency boundary argument. -/

open Set MeasureTheory Filter
namespace DefocusingNLS

theorem spectralRadialEnergy_shell_le (eta R B : ℝ) (heta : 0 ≤ eta)
    (hR : 0 ≤ R) (hRB : R ≤ B) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ r in R..B, spectralPhysicalShellDensity f g r) ≤
      ∫ r in (0 : ℝ)..B, spectralRadialEnergyDensity eta f g r := by
  have hc := spectralPhysicalShellDensity_continuous f g hf hg
  have hd := spectralRadialEnergyDensity_continuous eta f g hf hg
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) B)] spectralPhysicalShellDensity f g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    dsimp only [spectralPhysicalShellDensity]
    have hr0 := hr.1.le
    positivity
  have hs := intervalIntegral.integral_mono_interval hR hRB le_rfl hpos (hc.intervalIntegrable 0 B)
  apply hs.trans
  apply intervalIntegral.integral_mono_on (hR.trans hRB) (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
  intro r hr
  rw [spectralRadialEnergyDensity_eq]
  have hp : 0 ≤ eta*r^9*(‖f r‖^2+‖g r‖^2) := by have hr0 := hr.1; positivity
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIINormalizedBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! All four Case II boundary limits follow from the single full physical
energy normalization. Gauge energy, boundary pairing and total flux are derived. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_normalized_boundary_oai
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
    (hnorm : ∀ i, (∫ r in (0 : ℝ)..B,
      spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (f i) (g i) r) ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (Real.sqrt (lam (φ n)).im : ℂ)*
        (spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) B).1.1) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.sqrt (lam (φ n)).im : ℂ)*
        (spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) B).2.1) atTop (𝓝 0) ∧
      Tendsto (fun n => (spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) B).1.2) atTop (𝓝 0) ∧
      Tendsto (fun n => (spectralPhysicalLiouvillePair (f (φ n)) (g (φ n)) B).2.2) atTop (𝓝 0) := by
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  have hB : 0 < B := hR0.trans hRB
  have hshell i : (∫ r in R..B, spectralPhysicalShellDensity (f i) (g i) r) ≤ 1 :=
    (spectralRadialEnergy_shell_le _ R B (by positivity) hR0.le hRB.le (f i) (g i) (hf i) (hg i)).trans (hnorm i)
  obtain ⟨φ,M,hφ,hM,htrace⟩ := spectralMatched_caseII_boundary_energy s hs z z0 hz hX hmatch
    N hN lam ell hhalf hupper hw C R B hC hR hRB hCR hangular f g hf hg he hbounded hL2f hL2g hshell
  have hjet : ∀ i, ∃ f₀ g₀ : ℝ → ℂ, ContDiff ℝ 2 f₀ ∧ ContDiff ℝ 2 g₀ ∧
      ∀ r, (radialMatchedEvenProfile (s (φ i)) (z (φ i)) r*(f₀ r+Complex.I*g₀ r),
        star (radialMatchedEvenProfile (s (φ i)) (z (φ i)) r)*(f₀ r-Complex.I*g₀ r)) = (f (φ i) r,g (φ i) r) := by
    intro i
    obtain ⟨f₀,g₀,hf₀,hg₀,_,_,_,_,_,hp,_⟩ := radialMatchedGaugeJet 2 (by norm_num)
      (s (φ i)) (ell (φ i)) (z (φ i)) (hX (φ i)) (hmatch (φ i)) B hB
      (f (φ i)) (g (φ i)) (hf (φ i)) (hg (φ i))
    exact ⟨f₀,g₀,hf₀,hg₀,hp⟩
  choose f₀ g₀ hf₀ hg₀ hpair using hjet
  obtain ⟨E,_,henergy⟩ := radialMatched_uniform_cross_energy (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B hB (ell ∘ φ) (f ∘ φ) (g ∘ φ) f₀ g₀ (fun i => hf (φ i)) (fun i => hg (φ i))
    hf₀ hg₀ hpair (fun i => hnorm (φ i))
  obtain ⟨L,_,hboundary⟩ := radialMatched_uniform_gauge_boundary (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B M hB hM (f ∘ φ) (g ∘ φ) f₀ g₀ hf₀ hg₀ hpair htrace
  have hflux := radialMatched_sqrt_flux_limit (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B E L hB (lam ∘ φ) (ell ∘ φ) (fun i => hhalf (φ i)) (fun i => hupper (φ i))
    (hw.comp hφ.tendsto_atTop) (f ∘ φ) (g ∘ φ) f₀ g₀ (fun i => hf (φ i)) (fun i => hg (φ i))
    hf₀ hg₀ (fun i => he (φ i)) hpair henergy hboundary
  obtain ⟨ψ,hψ,hpv,hmv,hpd,hmd⟩ := spectralMatched_caseII_boundary_from_flux
    (s ∘ φ) (hs.comp hφ) (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop)
    (fun i => hX (φ i)) (fun i => hmatch (φ i)) N hN (lam ∘ φ) (ell ∘ φ)
    (fun i => hhalf (φ i)) (fun i => hupper (φ i)) (hw.comp hφ.tendsto_atTop)
    C R B hC hR hRB hCR (hφ.tendsto_atTop.eventually hangular) (f ∘ φ) (g ∘ φ)
    (fun i => hf (φ i)) (fun i => hg (φ i)) (fun i => he (φ i))
    (fun i => hbounded (φ i)) (fun i => hL2f (φ i)) (fun i => hL2g (φ i))
    (fun i => hshell (φ i)) hflux
  exact ⟨φ ∘ ψ,hφ.comp hψ,hpv,hmv,hpd,hmd⟩

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralMatched_caseII_normalized_boundary_oai := @OAI.DefocusingNLS.spectralMatched_caseII_normalized_boundary_oai
