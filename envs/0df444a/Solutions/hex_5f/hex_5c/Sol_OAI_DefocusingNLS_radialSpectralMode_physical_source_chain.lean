-- Prove2me | solution 1 for OAI.DefocusingNLS.radialSpectralMode_physical_source_chain
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:07.729151+00:00
-- url     : https://prove2.me/submissions/685e911b-b539-4194-bd40-284edc47df00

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
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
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
import Definitions.hex_53.hex_0d.Def_OAIQ533NLSB007
import Theorems.hex_b6.hex_ab.Thm_OAI_DefocusingNLS_radialMatchedPhysical_source_pencil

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralPhysicalSourceChain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regular radial mode supplies a nonzero leading vector for the physical chain lift. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

noncomputable local instance physicalModeSourceChainNormed_ra30565_1 (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup
theorem radialSpectralMode_physical_source_chain_oai (n ell i N : ℕ) (_hN : 7 ≤ N)
    (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R l : ℝ) (hR : innerBoundaryRadius < R)
    (F : SpectralPenaltyFamily R l)
    (hw : (F.weight i).density=radialMatchedMassFunction n z)
    (hp : F.pressure i=fun r => ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)))
    (ha : F.scale i=radialShootingA n) (lam : ℂ) (_hhalf : -(1/32 : ℝ) ≤ lam.re)
    (u : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam)
    (v w : ℝ → ℂ) (hv : ContDiff ℝ 2 v) (hw₂ : ContDiff ℝ 2 w)
    (he : IsHarmonicRadialSourcePair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam v w u.first u.second)
    (M : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hM : HasDerivAt M M' lam)
    (hb₀ : (deriv u.first R,deriv u.second R)=M lam (u.first R,u.second R))
    (hb : (deriv v R,deriv w R)=M lam (v R,w R)+M' (u.first R,u.second R)) :
    let hR₀ : 0 < R := (by linarith [innerBoundaryRadius_bounds.1])
    let B := fun t => spectralFluxBoundary R (radialMatchedMassFunction n z R)
      (radialMatchedTransportFunction n z R)
      (spectralGaugeRobin (radialMatchedProfile n z R) (deriv (radialMatchedProfile n z) R) (M t))
    let P := fun t => F.compactPencil ell hR₀ i (radialMatchedWeakOperator n ell z hX hz R hR₀ t (B t))
    ∃ v₀ v₁ : SpectralRadialObservationSpace R, v₀ ≠ 0 ∧ P lam v₀=v₀ ∧
      v₁-P lam v₁=deriv P lam v₀ := by
  intro hR₀ B P
  have hη : (((ell : ℝ)*(ell+10) : ℝ) : ℂ)=(ell : ℂ)*(ell+10) := by push_cast; rfl
  have he₀ : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam u.first u.second := by
    rw [hη]
    exact u.equation
  have he₁ : IsHarmonicRadialSourcePair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam v w u.first u.second := by
    rw [hη]
    exact he
  have hne := harmonicRadialEigenpair_nonzero_on_ball _ _ _ _ u.first u.second _ _
    (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
    u.first_c2 u.second_c2 u.equation u.nonzero R hR₀
  have hresult := radialMatchedPhysical_source_pencil n ell i z hX hz R l hR₀ F hw hp ha lam
    v w u.first u.second hv hw₂ u.first_c2 u.second_c2 he₀ he₁ hne
    M M' hM hb₀ hb
  exact hresult

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialSpectralMode_physical_source_chain_oai := @OAI.DefocusingNLS.radialSpectralMode_physical_source_chain_oai
