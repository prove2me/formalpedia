-- Prove2me | solution 1 for OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T13:59:50.238487+00:00
-- url     : https://prove2.me/submissions/c8dde228-c7fe-4327-a8a6-6bad1bb8378b

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_3c.hex_9b.Def_EuclideanLocalSmoothing
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Theorems.hex_b3.hex_6d.Thm_OAI_Analysis_Fourier_LocalSmoothing_logarithmic_refinement

section
-- module Solutions.OAIQ538LS.Fourier_Wave_AngularTransform
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Wave

/-- Conversion of the manuscript's angular-frequency transform to the
cycles-per-unit convention used by Mathlib. -/
theorem angularFourier_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ((2 * Real.pi) • ξ) = 𝓕 f ξ := by
  rw [OAI.Analysis.Fourier.LocalSmoothing.angularFourier, Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg, smul_eq_mul]
    congr 2
    push_cast
    ring

/-- Exact Jacobian cancellation in the angular-frequency inverse transform. -/
theorem angularInverse_eq_fourierInv_scaled {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ)
    (2 * Real.pi) (hR := hπ)
  calc
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x =
      ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ((2 * Real.pi) • ξ) : ℝ) : ℂ)) *
        g ((2 * Real.pi) • ξ) := by
      simpa [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Space] using hchange.symm
    _ = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦ by
        simp only [inner_smul_right, real_inner_comm x ξ, Complex.ofReal_mul, smul_eq_mul]
        congr 2
        push_cast
        ring

/-- The pointwise oscillatory integral and the L² flow use the same symbol. -/
theorem halfWaveIntegral_eq_fourierInv {n : ℕ} (t : ℝ) (f : Space n → ℂ) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f = 𝓕⁻ (fun ξ ↦ wavePhase t ξ * 𝓕 f ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, angularInverse_eq_fourierInv_scaled]
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    have hphase : Complex.exp (-Complex.I * (t * ‖(2 * Real.pi) • ξ‖ : ℝ)) =
        wavePhase t ξ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      unfold wavePhase
      congr 1
      push_cast
      ring
    dsimp only
    rw [hphase, angularFourier_scaled]

end OAI.Analysis.Fourier.Wave
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BesselPotential_SchwartzMultiplier
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal

namespace OAI.Analysis.Fourier.BesselPotential

theorem angularSchwartzMultiplier_temperate {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) :
    (fun ξ => m ((2*Real.pi) • ξ)).HasTemperateGrowth :=
  hm.comp (by fun_prop)

theorem angularSchwartzMultiplier_eq_integral {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    angularSchwartzMultiplier m f x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => m ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ) x := by
  rw [angularSchwartzMultiplier,SchwartzMap.fourierMultiplierCLM_apply,
    SchwartzMap.fourierInv_coe,OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    rw [SchwartzMap.smulLeftCLM_apply_apply (angularSchwartzMultiplier_temperate hm)]
    dsimp only
    rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled,SchwartzMap.fourier_coe]

theorem angularFourier_angularSchwartzMultiplier {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (angularSchwartzMultiplier m f) ξ = m ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have he : (2*Real.pi) • ((2*Real.pi)⁻¹ • ξ) = ξ := by
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
  conv_lhs => rw [← he]
  rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  change (𝓕 (angularSchwartzMultiplier m f) : SchwartzMap (Space n) ℂ)
    ((2*Real.pi)⁻¹ • ξ) = _
  rw [angularSchwartzMultiplier,SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (angularSchwartzMultiplier_temperate hm),he]
  congr 1
  rw [SchwartzMap.fourier_coe,← OAI.Analysis.Fourier.Wave.angularFourier_scaled,he]

theorem besselPotentialSchwartz_eq {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (besselPotentialSchwartz s f : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f := by
  funext x
  exact angularSchwartzMultiplier_eq_integral
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (s/2)) f x

theorem angularFourier_besselPotential {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f) ξ =
      ((1+‖ξ‖^2)^(s/2) : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [← besselPotentialSchwartz_eq]
  exact angularFourier_angularSchwartzMultiplier
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (s/2)) f ξ

theorem memLp_besselPotential {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    MemLp (OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f) p volume := by
  rw [← besselPotentialSchwartz_eq]
  exact (besselPotentialSchwartz s f).memLp p

end OAI.Analysis.Fourier.BesselPotential
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Dilation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem angularInverse_dilate {n : ℕ} (g : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ g (r • ξ)) x = (r ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (r⁻¹ • x) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ (r⁻¹ • x) ξ : ℝ) : ℂ)) * g ξ)
    r (hR := hr.le)
  have hid (ξ : Space n) : inner ℝ (r⁻¹ • x) (r • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  simp only [hid, Space, finrank_euclideanSpace_fin] at hchange
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse]
  rw [hchange]
  exact smul_comm _ _ _

theorem angularInverse_smul_real {n : ℕ} (c : ℝ) (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ c • g ξ) x = c • OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, mul_smul_comm, integral_smul]
  exact smul_comm _ _ _

theorem eLpNorm_dilate {n : ℕ} (f : Space n → ℂ) (hf : Measurable f) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ f (r • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) := by
  have hcont : Continuous (fun x : Space n ↦ r • x) := by fun_prop
  have hm : AEMeasurable (fun x : Space n ↦ r • x) (volume : Measure (Space n)) :=
    hcont.measurable.aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := f) hf.aestronglyMeasurable hm).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne'] at h
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at h
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Oscillatory
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Integration by parts for the oscillatory kernels in `sections/transfer.tex`.
The derivative and integrability hypotheses below are the explicit analytic
conditions to be checked for each amplitude; the identities themselves are proved.
-/

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

theorem continuous_oscillation {E : Type*} [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (h : ℝ) : Continuous (oscillation φ h) := by
  unfold oscillation
  fun_prop

theorem norm_oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) :
    ‖oscillation φ h x‖ = 1 := by
  simp [oscillation, Complex.norm_exp]

theorem hasLineDerivAt_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {d h : ℝ} {x v : E}
    (hφ : HasLineDerivAt ℝ φ d x v) :
    HasLineDerivAt ℝ (oscillation φ h)
      ((Complex.I / (h : ℂ)) * (d : ℂ) * oscillation φ h x) x v := by
  change HasDerivAt (fun t : ℝ => oscillation φ h (x + t • v)) _ 0
  change HasDerivAt (fun t : ℝ => φ (x + t • v)) d 0 at hφ
  convert ((hφ.div_const h).ofReal_comp.mul_const Complex.I).cexp using 1
  · ext t
    rfl
  · simp [oscillation, Complex.ofReal_div]
    ring

/-- One integration by parts in a fixed direction, with the amplitude written
as the directional phase derivative times `b`. This is the division by the
nonstationary phase gradient used in the off-cone argument. -/
theorem oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {b b' : E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E)
    (hφ : ∀ x ∈ tsupport b, HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ x, HasLineDerivAt ℝ b (b' x) x v)
    (hint : Integrable (fun x => oscillation φ h x * ((d x : ℂ) * b x)) μ)
    (hint' : Integrable (fun x => oscillation φ h x * b' x) μ)
    (hintb : Integrable (fun x => oscillation φ h x * b x) μ) :
    (∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) =
      Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * b' x ∂μ := by
  have hleft : Integrable
      (fun x => ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x) μ := by
    convert hint.const_mul (Complex.I / (h : ℂ)) using 1
    all_goals try with_reducible_and_instances rfl
    ext x
    ring
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hleft hint' hintb
    (fun x hx => hasLineDerivAt_oscillation (hφ x hx)) (fun x _ => hb x)
  change (∫ x, oscillation φ h x * b' x ∂μ) =
    -(∫ x, ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x ∂μ) at hi
  have hi' : (∫ x, oscillation φ h x * b' x ∂μ) =
      -(Complex.I / (h : ℂ) * ∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) := by
    rw [← integral_const_mul]
    convert hi using 2
    all_goals try with_reducible_and_instances rfl
    congr 1
    ext x
    ring
  rw [hi']
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp
  simp [Complex.I_sq]

/-- Repeated integration by parts with explicit amplitude recursion. At each
stage `a k = d * b k` and `a (k+1)` is the derivative of `b k`. -/
theorem iterated_oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    (∫ x, oscillation φ h x * a 0 x ∂μ) =
      (Complex.I * (h : ℂ)) ^ N * ∫ x, oscillation φ h x * a N x ∂μ := by
  have step (k : ℕ) (hk : k < N) :
      (∫ x, oscillation φ h x * a k x ∂μ) =
        Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * a (k + 1) x ∂μ := by
    have hi := oscillatory_integration_by_parts hh v (hφ k hk) (hb k hk)
      (by simpa only [← ha k hk] using hinta k hk.le)
      (hinta (k + 1) hk) (hintb k hk)
    simpa only [← ha k hk] using hi
  have induction_step : ∀ k, k ≤ N →
      (∫ x, oscillation φ h x * a 0 x ∂μ) =
        (Complex.I * (h : ℂ)) ^ k * ∫ x, oscillation φ h x * a k x ∂μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), step k hk, pow_succ]
      ring
  exact induction_step N le_rfl

/-- The explicit decay bound obtained after `N` integrations by parts. -/
theorem norm_integral_oscillation_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    ‖∫ x, oscillation φ h x * a 0 x ∂μ‖ ≤ h ^ N * ∫ x, ‖a N x‖ ∂μ := by
  rw [iterated_oscillatory_integration_by_parts hh.ne' v N hφ hb ha hinta hintb]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le _)
  simpa only [norm_mul, norm_oscillation, one_mul] using
    norm_integral_le_integral_norm (fun x => oscillation φ h x * a N x)

theorem tsupport_quotientAmplitude_subset {E : Type*} [TopologicalSpace E]
    (d a : E → ℂ) : tsupport (quotientAmplitude d a) ⊆ tsupport a := by
  unfold quotientAmplitude
  simp_rw [div_eq_mul_inv]
  exact tsupport_mul_subset_left

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Uniform
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

section JointAmplitudes

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tsupport_jointAmplitudeStep_subset (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : tsupport (jointAmplitudeStep d v a) ⊆ tsupport a := by
  apply (show tsupport (jointAmplitudeStep d v a) ⊆ tsupport (quotientAmplitude d a) from ?_).trans
    (tsupport_quotientAmplitude_subset d a)
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro q hq
  by_contra h
  have hz := fderiv_of_notMem_tsupport ℝ h
  exact hq (by simp [jointAmplitudeStep, hz])

theorem joint_quotient_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (quotientAmplitude d a) (U ×ˢ Set.univ) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hqs : q.2 ∈ S
  · have haq : ContDiffAt ℝ ∞ a q := ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
    unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact haq.mul ((hd q ⟨hq.1, hqs⟩).inv (hd₀ q ⟨hq.1, hqs⟩))
  · have hqz : q ∉ tsupport (quotientAmplitude d a) := by
      intro h
      exact hqs (hs (tsupport_quotientAmplitude_subset d a h)).2
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hqz)

theorem jointAmplitudeStep_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (jointAmplitudeStep d v a) (U ×ˢ Set.univ) := by
  have hq := joint_quotient_contDiffOn hU ha hs hd hd₀
  apply (hq.fderiv_of_isOpen (hU.prod isOpen_univ) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).clm_apply
  exact (contDiff_const.prodMk (hv.comp contDiff_fst)).contDiffOn

theorem jointAmplitude_regular {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (jointAmplitude d v a k) (U ×ˢ Set.univ) ∧
      tsupport (jointAmplitude d v a k) ⊆ Set.univ ×ˢ S := by
  induction k with
  | zero => exact ⟨ha, hs⟩
  | succ k ih =>
    exact ⟨jointAmplitudeStep_contDiffOn hU ih.1 hv ih.2 hd hd₀,
      (tsupport_jointAmplitudeStep_subset d v _).trans ih.2⟩

theorem contDiff_slice {U : Set P} (hU : IsOpen U) {a : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) {p : P} (hp : p ∈ U) :
    ContDiff ℝ ∞ (fun ξ => a (p, ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp ξ
    (contDiffAt_const.prodMk contDiffAt_id)

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem tsupport_slice_subset {S : Set E} (hS : IsClosed S) {a : P × E → ℂ}
    (ha : tsupport a ⊆ Set.univ ×ˢ S) (p : P) :
    tsupport (fun ξ => a (p, ξ)) ⊆ S := by
  apply closure_minimal ?_ hS
  intro ξ hξ
  exact (ha (subset_tsupport _ hξ)).2

end JointAmplitudes

theorem integral_norm_le_of_compact_support_bound
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℂ} (hf : Function.support f ⊆ S) {C : ℝ}
    (hC : ∀ ξ ∈ S, ‖f ξ‖ ≤ C) : (∫ ξ, ‖f ξ‖ ∂μ) ≤ C * μ.real S := by
  have heq : (∫ ξ, ‖f ξ‖ ∂μ) = ∫ ξ in S, ‖f ξ‖ ∂μ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [hξ]
    · have hz : f ξ = 0 := by
        by_contra hn
        exact hξ (hf hn)
      simp [hξ, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := μ) (s := S) (f := fun ξ => ‖f ξ‖)
    hS.measure_lt_top (Filter.Eventually.of_forall fun ξ hξ => by simpa using hC ξ hξ)
  have hn : 0 ≤ ∫ ξ in S, ‖f ξ‖ ∂μ := integral_nonneg (fun ξ => norm_nonneg (f ξ))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Kernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

open OAI.Analysis.Fourier.WavePackets

/-- Uniform nonstationary phase with a smoothly varying amplitude.
This form applies to compact families of annular Sobolev multipliers. -/
theorem uniform_rapid_decay_joint_amplitude
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {U K : Set P} {S : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hS : IsCompact S) {φ : P → E → ℝ} {d : P × E → ℝ} {v : P → E} {a : P × E → ℂ}
    (hφc : ∀ p ∈ U, Continuous (φ p)) (hv : ContDiff ℝ ∞ v)
    (hφ : ∀ p ∈ U, ∀ ξ ∈ S, HasLineDerivAt ℝ (φ p) (d (p, ξ)) ξ (v p))
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ (fun q => (d q : ℂ)) q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h : ℝ, 0 < h →
      ‖∫ ξ, OAI.Analysis.Fourier.WavePackets.oscillation (φ p) h ξ * a (p, ξ) ∂μ‖ ≤ h ^ N * C := by
  let A := OAI.Analysis.Fourier.WavePackets.jointAmplitude (fun q => (d q : ℂ)) v a
  let B := fun k => OAI.Analysis.Fourier.WavePackets.quotientAmplitude (fun q => (d q : ℂ)) (A k)
  have hdn : ∀ q ∈ U ×ˢ S, (d q : ℂ) ≠ 0 := by
    intro q hq
    exact_mod_cast hd₀ q hq
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (U ×ˢ Set.univ) ∧
      tsupport (A k) ⊆ Set.univ ×ˢ S := OAI.Analysis.Fourier.WavePackets.jointAmplitude_regular hU ha hv hs hd hdn k
  have hB (k : ℕ) : ContDiffOn ℝ ∞ (B k) (U ×ˢ Set.univ) ∧
      tsupport (B k) ⊆ Set.univ ×ˢ S :=
    ⟨OAI.Analysis.Fourier.WavePackets.joint_quotient_contDiffOn hU (hA k).1 (hA k).2 hd hdn,
      (OAI.Analysis.Fourier.WavePackets.tsupport_quotientAmplitude_subset _ _).trans (hA k).2⟩
  have hcont : ContinuousOn (A N) (K ×ˢ S) :=
    (hA N).1.continuousOn.mono (fun q hq => ⟨hKU hq.1, trivial⟩)
  obtain ⟨C, hCp, hC⟩ := ((hK.prod hS).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C * μ.real S, mul_nonneg hCp.le ENNReal.toReal_nonneg, ?_⟩
  intro p hp h hh
  have hpU := hKU hp
  have hslice (k : ℕ) : tsupport (fun ξ => A k (p, ξ)) ⊆ S :=
    OAI.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed (hA k).2 p
  have hbslice (k : ℕ) : tsupport (fun ξ => B k (p, ξ)) ⊆ S :=
    OAI.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed (hB k).2 p
  have hdecay : ‖∫ ξ, OAI.Analysis.Fourier.WavePackets.oscillation (φ p) h ξ * a (p, ξ) ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖A N (p, ξ)‖ ∂μ := by
    apply OAI.Analysis.Fourier.WavePackets.norm_integral_oscillation_mul_le (a := fun k ξ => A k (p, ξ))
      (b := fun k ξ => B k (p, ξ)) (d := fun ξ => d (p, ξ)) hh (v p) N
    · intro k _ ξ hξ
      exact hφ p hpU ξ (hbslice k hξ)
    · intro k _ ξ
      have hdiff := ((hB k).1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ Set.univ from ⟨hpU, trivial⟩))).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      simpa [HasLineDerivAt, A, OAI.Analysis.Fourier.WavePackets.jointAmplitude, OAI.Analysis.Fourier.WavePackets.jointAmplitudeStep] using
        hdiff.hasFDerivAt.hasLineDerivAt (0, v p)
    · intro k _ ξ
      dsimp [B, OAI.Analysis.Fourier.WavePackets.quotientAmplitude]
      by_cases hξ : ξ ∈ S
      · field_simp [hdn (p, ξ) ⟨hpU, hξ⟩]
      · have hz : A k (p, ξ) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem => hξ ((hA k).2 hmem).2)
        simp [hz]
    · intro k _
      have hsa : HasCompactSupport (fun ξ => A k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hslice k)
      exact ((OAI.Analysis.Fourier.WavePackets.continuous_oscillation (hφc p hpU) h).mul
        (OAI.Analysis.Fourier.WavePackets.contDiff_slice hU (hA k).1 hpU).continuous).integrable_of_hasCompactSupport hsa.mul_left
    · intro k _
      have hsb : HasCompactSupport (fun ξ => B k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hbslice k)
      exact ((OAI.Analysis.Fourier.WavePackets.continuous_oscillation (hφc p hpU) h).mul
        (OAI.Analysis.Fourier.WavePackets.contDiff_slice hU (hB k).1 hpU).continuous).integrable_of_hasCompactSupport hsb.mul_left
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le N)
  apply OAI.Analysis.Fourier.WavePackets.integral_norm_le_of_compact_support_bound hS
    (subset_trans (subset_tsupport _) (hslice N))
  intro ξ hξ
  exact hC _ ⟨(p, ξ), ⟨hp, hξ⟩, rfl⟩

/-- Compact smooth families with a common compact support have uniform
Fourier decay. The direction of the Fourier variable is another compact
parameter; integration by parts differentiates in that direction. -/
theorem uniform_fourier_integral_decay
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E, x ≠ 0 →
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤
        (‖x‖⁻¹) ^ N * C := by
  let U : Set (E × Q) := {p | 0 < ‖p.1‖}
  let K' : Set (E × Q) := Metric.sphere (0 : E) 1 ×ˢ K
  let a' : (E × Q) × E → ℂ := fun z ↦ a (z.1.2, z.2)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst.norm
  have hK' : IsCompact K' := (isCompact_sphere (0 : E) 1).prod hK
  have hKU : K' ⊆ U := by
    intro p hp
    have hu : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.1
    change 0 < ‖p.1‖
    rw [hu]
    norm_num
  have ha' : ContDiff ℝ ∞ a' := ha.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hs' : tsupport a' ⊆ Set.univ ×ˢ S := by
    intro z hz
    refine ⟨trivial, ?_⟩
    exact (hs (tsupport_comp_subset_preimage a (continuous_fst.snd.prodMk continuous_snd) hz)).2
  obtain ⟨C, hC, hb⟩ := uniform_rapid_decay_joint_amplitude (μ := μ) hU hK' hKU hS
    (φ := fun p ξ ↦ inner ℝ p.1 ξ) (d := fun z ↦ inner ℝ z.1.1 z.1.1)
    (v := fun p ↦ p.1) (a := a')
    (fun _ _ ↦ continuous_const.inner continuous_id) contDiff_fst
    (fun p _ ξ _ ↦ (innerSL ℝ p.1).hasFDerivAt.hasLineDerivAt p.1)
    (by
      intro z _
      have hdreal : ContDiff ℝ ∞ (fun z : (E × Q) × E ↦ inner ℝ z.1.1 z.1.1) :=
        ContDiff.inner (𝕜 := ℝ) contDiff_fst.fst contDiff_fst.fst
      exact (Complex.ofRealCLM.contDiff.comp hdreal).contDiffAt)
    (by
      intro z hz
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (ne_of_gt hz.1))
    ha'.contDiffOn hs' N
  refine ⟨C, hC, ?_⟩
  intro q hq x hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnorm.ne']
  have hp : (u, q) ∈ K' := ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hu, hq⟩
  have hbound := hb (u, q) hp (‖x‖⁻¹) (inv_pos.mpr hnorm)
  have heq (ξ : E) : OAI.Analysis.Fourier.WavePackets.oscillation (fun ξ ↦ inner ℝ u ξ) (‖x‖⁻¹) ξ =
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) := by
    have hreal : inner ℝ u ξ / ‖x‖⁻¹ = inner ℝ x ξ := by
      dsimp only [u]
      rw [real_inner_smul_left]
      field_simp
    unfold OAI.Analysis.Fourier.WavePackets.oscillation
    rw [hreal]
    congr 1
    ring
  simpa only [heq, a'] using hbound

theorem bounded_and_power_decay {a F B D : ℝ} (ha : 0 ≤ a) (_ : 0 ≤ F)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (N : ℕ) (hsmall : F ≤ B)
    (hlarge : 0 < a → F ≤ (a⁻¹) ^ N * D) :
    F ≤ (2 ^ N * (B + D)) * (1 + a) ^ (-(N : ℝ)) := by
  have htwo : 0 ≤ (2 : ℝ) ^ N := by positivity
  have hmul : F * (1 + a) ^ N ≤ 2 ^ N * (B + D) := by
    by_cases haone : a ≤ 1
    · calc
        F * (1 + a) ^ N ≤ B * 2 ^ N :=
          mul_le_mul hsmall (pow_le_pow_left₀ (by linarith) (by linarith) N) (by positivity) hB
        _ ≤ 2 ^ N * (B + D) := by nlinarith
    · have hapos : 0 < a := by linarith
      calc
        F * (1 + a) ^ N ≤ ((a⁻¹) ^ N * D) * (2 * a) ^ N :=
          mul_le_mul (hlarge hapos) (pow_le_pow_left₀ (by linarith) (by linarith) N)
            (by positivity) (by positivity)
        _ = 2 ^ N * D := by rw [mul_pow, inv_pow]; field_simp
        _ ≤ 2 ^ N * (B + D) := by nlinarith
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + a), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (by linarith) N)).mpr hmul

theorem uniform_fourier_integral_bound
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : Continuous a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E,
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := ((hK.prod hS).image ha).isBounded.exists_pos_norm_le
  refine ⟨B * μ.real S, mul_nonneg hB.le ENNReal.toReal_nonneg, ?_⟩
  intro q hq x
  calc
    _ ≤ ∫ ξ, ‖Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖a (q, ξ)‖ ∂μ := by
      congr 1
      ext ξ
      simp [Complex.norm_exp]
    _ ≤ B * μ.real S := by
      apply OAI.Analysis.Fourier.WavePackets.integral_norm_le_of_compact_support_bound hS
        ((subset_tsupport _).trans (OAI.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed hs q))
      intro ξ hξ
      exact hb _ ⟨(q, ξ), ⟨hq, hξ⟩, rfl⟩

theorem uniform_fourier_integral_polynomial_decay
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E,
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤
        C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_bound (μ := μ) hK hS ha.continuous hs
  obtain ⟨D, hD, hd⟩ := uniform_fourier_integral_decay (μ := μ) hK hS ha hs N
  refine ⟨2 ^ N * (B + D), by positivity, ?_⟩
  intro q hq x
  exact bounded_and_power_decay (norm_nonneg _) (norm_nonneg _) hB hD N (hb q hq x)
    (fun hx ↦ hd q hq x (norm_pos_iff.mp hx))

theorem continuous_positive_fourier_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {g : E → ℂ}
    (hg : Integrable g μ) :
    Continuous (fun x : E ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ ∂μ) := by
  have hnorm (x ξ : E) : ‖Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ‖ = ‖g ξ‖ := by
    simp [Complex.norm_exp]
  have hi (x : E) : Integrable (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ) μ := by
    have hc : Continuous (fun ξ : E ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ))) := by fun_prop
    exact hg.mono (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ (hnorm x ξ).le)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖)
  · exact Filter.Eventually.of_forall fun z ↦ (hi z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun ξ ↦ (hnorm z ξ).le
  · exact hg.norm
  · exact Filter.Eventually.of_forall fun ξ ↦ Continuous.tendsto (by fun_prop) x

/-- A compact smooth family of compactly supported symbols has inverse
Fourier kernels with uniformly bounded L¹ norms. -/
theorem uniform_fourier_integral_L1
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)) ∧
      (∫ x : Space n, ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)‖) ≤ C := by
  obtain ⟨D, hD, hb⟩ := uniform_fourier_integral_polynomial_decay (μ := (volume : Measure (Space n)))
    hK hS ha hs (n + 1)
  let w : Space n → ℝ := fun x ↦ D * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hw : Integrable w := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    simp [Space]
  refine ⟨∫ x, w x, integral_nonneg (fun x ↦ mul_nonneg hD (Real.rpow_nonneg (by positivity) _)), ?_⟩
  intro q hq
  have hslice : HasCompactSupport (fun ξ ↦ a (q, ξ)) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (OAI.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed hs q)
  have hqa : Integrable (fun ξ ↦ a (q, ξ)) :=
    (ha.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hslice
  have hi : Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)) :=
    hw.mono' (continuous_positive_fourier_integral hqa).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hb q hq x)
  exact ⟨hi, integral_mono_ae hi.norm hw (Filter.Eventually.of_forall fun x ↦ hb q hq x)⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Young
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal NNReal

/-- Hölder's inequality against the constant function, with no finiteness
assumption on the measure or integral. -/
theorem lintegral_rpow_le_mass_mul {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ν Set.univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi : 0 ≤ 1 / p := by positivity
  have hi₁ : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp₀).mpr hp
    linarith
  have hhold := ENNReal.lintegral_mul_norm_pow_le
    (μ := ν) (f := fun x => f x ^ p) (g := fun _ => 1)
    (hf.pow_const p).aemeasurable measurable_const.aemeasurable
    hi hi₁ (by ring)
  simp only [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
    ENNReal.one_rpow, mul_one, lintegral_const] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold hp₀.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hpow
  have hi_id : 1 / p * p = 1 := by field_simp
  have hi_id' : (1 - 1 / p) * p = p - 1 := by field_simp
  simpa only [hi_id, hi_id', ENNReal.rpow_one, one_mul, mul_comm] using hpow

/-- Weighted Hölder in a form suited to convolution. -/
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, k x * f x ∂ν) ^ p ≤
      (∫⁻ x, k x ∂ν) ^ (p - 1) * ∫⁻ x, k x * f x ^ p ∂ν := by
  have hb := lintegral_rpow_le_mass_mul (ν := ν.withDensity k) hf hp
  simpa only [lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const p),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Pi.mul_apply] using hb

section Convolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]

/-- Young's inequality for the nonnegative convolution, before taking the
`p`-th root. It allows infinite integrals. -/
theorem lintegral_convolution_rpow_le {k f : G → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, k y * f (x - y) ∂μ) ^ p ∂μ) ≤
      (∫⁻ y, k y ∂μ) ^ p * ∫⁻ x, f x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, k y * f (x - y) ^ p ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      exact lintegral_weighted_rpow_le hk (hf.comp (measurable_const.sub measurable_id)) hp
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ x, ∫⁻ y, k y * f (x - y) ^ p ∂μ ∂μ) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, ∫⁻ x, k y * f (x - y) ^ p ∂μ ∂μ) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        ((∫⁻ y, k y ∂μ) * ∫⁻ x, f x ^ p ∂μ) := by
      congr 1
      have hid (y : G) : (∫⁻ x, k y * f (x - y) ^ p ∂μ) =
          k y * ∫⁻ x, f x ^ p ∂μ := by
        have hm : AEMeasurable (fun x : G => f (x - y) ^ p) μ := by fun_prop
        rw [lintegral_const_mul'' (k y) hm,
          lintegral_sub_right_eq_self (fun x => f x ^ p) y]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.aemeasurable
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1) * (∫⁻ y, k y ∂μ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
        _ = _ := by congr 1; ring

theorem complexConvolution_rpow_integral_le {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, ‖complexConvolution k f μ x‖ₑ ^ p ∂μ) ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  apply le_trans ?_ (lintegral_convolution_rpow_le hk.enorm hf.enorm hp)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow ?_ (by linarith)
  simpa only [complexConvolution, enorm_mul] using
    enorm_integral_le_lintegral_enorm (fun y => k y * f (x - y))

/-- The finite-exponent `L¹ × Lᵖ → Lᵖ` Young inequality. -/
theorem eLpNorm_complexConvolution_le_of_measurable {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr₀ : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top,
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top]
  have hb := ENNReal.rpow_le_rpow (complexConvolution_rpow_integral_le (μ := μ) hk hf hpr)
    (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr₀.ne', ENNReal.rpow_one] using hb

/-- Young's inequality for a.e.-strongly-measurable inputs. -/
theorem eLpNorm_complexConvolution_le {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have heq : complexConvolution k f μ = complexConvolution (hk.mk k) (hf.mk f) μ :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) hk.ae_eq_mk hf.ae_eq_mk
  rw [heq, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  exact eLpNorm_complexConvolution_le_of_measurable hk.stronglyMeasurable_mk.measurable
    hf.stronglyMeasurable_mk.measurable hp hp_top

end Convolution

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Spacetime
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

section WaveTail

open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] in
theorem continuous_semiclassicalWaveKernel_spacetime {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Continuous (fun q : ℝ × E => semiclassicalWaveKernel μ a h q.1 q.2) := by
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun ξ => ‖a ξ‖)
  · intro q
    apply Continuous.aestronglyMeasurable
    exact (continuous_oscillation (by unfold euclideanWavePhase; fun_prop) h).mul ha
  · intro q
    exact Filter.Eventually.of_forall fun ξ => by simp [norm_oscillation]
  · exact (ha.integrable_of_hasCompactSupport hs).norm
  · apply Filter.Eventually.of_forall
    intro ξ
    unfold oscillation euclideanWavePhase
    fun_prop

end WaveTail

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_ConvolutionIdentity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

theorem scaled_wave_integral {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, oscillation (euclideanWavePhase X T) 1 ξ * φ (h • ξ)) =
      semiclassicalWaveKernel volume φ h T X := by
  have hp (ξ : EuclideanSpace ℝ (Fin n)) :
      oscillation (euclideanWavePhase X T) 1 ξ =
        oscillation (euclideanWavePhase X T) h (h • ξ) := by
    unfold oscillation euclideanWavePhase
    congr 2
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  simp_rw [hp]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ) h (hR := hh.le)]
  simp only [semiclassicalWaveKernel, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

theorem wave_phase_factorization {n : ℕ} (X Y ξ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    Complex.exp (Complex.I * (⟪X, ξ⟫ : ℂ)) *
        (Complex.exp (-Complex.I * ((T * ‖ξ‖ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (⟪Y, ξ⟫ : ℂ))) =
      oscillation (euclideanWavePhase (X - Y) T) 1 ξ := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 1
  simp only [inner_sub_left, div_one]
  push_cast
  ring

/-- Frequency localization makes the Fourier/convolution interchange absolutely
integrable for every `L¹` input, not just for Schwartz data. -/
theorem frequencyHalfWave_eq_integral_kernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) ∧
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun q =>
    oscillation (euclideanWavePhase (X - q.2) T) 1 q.1 * φ (h • q.1) * f q.2
  have hcut : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hs.comp_smul hh.ne')
  have hosc : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      oscillation (euclideanWavePhase (X - q.2) T) 1 q.1) := by
    unfold oscillation euclideanWavePhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hcut.norm.mul_prod hf.norm).mono
      ((hosc.aestronglyMeasurable.mul hcut.aestronglyMeasurable.comp_fst).mul
        hf.aestronglyMeasurable.comp_snd)
    filter_upwards [] with q
    simp [norm_mul, norm_oscillation]
  have hinner (Y : EuclideanSpace ℝ (Fin n)) :
      (∫ ξ, G (ξ, Y)) = semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
    dsimp [G]
    rw [integral_mul_const, scaled_wave_integral φ hh]
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.angularInverse OAI.Analysis.Fourier.LocalSmoothing.angularFourier
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    congr 1
    trans ∫ ξ, ∫ Y, G (ξ, Y)
    · apply integral_congr_ae
      filter_upwards [] with ξ
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with Y
      dsimp [G]
      rw [← wave_phase_factorization X Y ξ T]
      ring
    · rw [integral_integral_swap hG]
      apply integral_congr_ae
      filter_upwards [] with Y
      exact hinner Y

theorem frequencyHalfWave_eq_complexConvolution {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X = (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      complexConvolution (semiclassicalWaveKernel volume φ h T) f volume X := by
  rw [(frequencyHalfWave_eq_integral_kernel hφ hs hh T hf X).2]
  congr 1
  simpa only [complexConvolution, sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) volume X).symm

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Multiplier
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem eLpNorm_normalized_dilate_one {n : ℕ} (K : Space n → ℂ) (hK : Measurable K)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (fun x ↦ (h ^ n)⁻¹ • K (h⁻¹ • x)) 1 volume = eLpNorm K 1 volume := by
  change eLpNorm ((h ^ n)⁻¹ • (fun x ↦ K (h⁻¹ • x))) 1 volume = _
  rw [eLpNorm_const_smul, eLpNorm_dilate K hK 1 (inv_pos.mpr hh)]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, inv_pow, inv_inv]
  rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (pow_nonneg hh.le n)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hh.le n))]
  simp [hh.ne']

theorem continuous_angularInverse {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g) := by
  change Continuous ((((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ))
  exact (continuous_positive_fourier_integral hg).const_smul _

theorem angularInverse_scaled_eq_waveKernel {n : ℕ} (φ : Space n → ℂ)
    {h : ℝ} (hh : 0 < h) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ)) x =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h 0 x := by
  rw [← OAI.Analysis.Fourier.WavePackets.scaled_wave_integral φ hh 0 x]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [OAI.Analysis.Fourier.WavePackets.oscillation, OAI.Analysis.Fourier.WavePackets.euclideanWavePhase, zero_mul, sub_zero, div_one]
  rw [mul_comm (inner ℝ x ξ : ℂ) Complex.I]

theorem frequencyHalfWave_zero_eq_convolution {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f x = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) f volume x := by
  rw [OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_complexConvolution hφ hc hh 0 hf]
  simp only [OAI.Analysis.Fourier.WavePackets.complexConvolution, angularInverse_scaled_eq_waveKernel φ hh,
    mul_assoc, integral_const_mul]

theorem eLpNorm_angularInverse_dilate_one {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) {h : ℝ} (hh : 0 < h) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) 1 volume =
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  have heq : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ)) =
      fun x ↦ (h ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) :=
    funext (angularInverse_dilate φ hh)
  rw [heq]
  exact eLpNorm_normalized_dilate_one _ (continuous_angularInverse hφ).measurable hh

theorem eLpNorm_frequencyHalfWave_zero_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f p volume := by
  have hφint : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hscaled : Integrable (fun ξ ↦ φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have heq : OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) f volume := by
    funext x
    exact frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [heq, ← eLpNorm_angularInverse_dilate_one hφint hh]
  exact OAI.Analysis.Fourier.WavePackets.eLpNorm_complexConvolution_le
    (continuous_angularInverse hscaled).aestronglyMeasurable hf.aestronglyMeasurable hp hp_top

theorem uniform_angularInverse_L1 {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) ∧
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_L1 hK hS ha hs
  let κ : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ] <;> positivity
  refine ⟨κ * B, mul_nonneg hκ hB, ?_⟩
  intro q hq
  obtain ⟨hi, hn⟩ := hb q hq
  refine ⟨hi.smul κ, ?_⟩
  change eLpNorm (κ • (fun x : Space n ↦ ∫ ξ,
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ))) 1 volume ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hκ,
    eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, ENNReal.ofReal_mul hκ]
  gcongr

theorem uniform_frequencyHalfWave_zero_bound {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {n : ℕ} {K : Set Q} {S : Set (Space n)}
    (hK : IsCompact K) (hS : IsCompact S) {a : Q × Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ h : ℝ, 0 < h → ∀ f : Space n → ℂ,
      Integrable f → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ a (q, ξ)) h 0 f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hc⟩ := uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq h hh f hf p hp hptop
  have hcont : Continuous (fun ξ ↦ a (q, ξ)) :=
    ha.continuous.comp (continuous_const.prodMk continuous_id)
  have hcompact : HasCompactSupport (fun ξ ↦ a (q, ξ)) := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a
      (continuous_const.prodMk continuous_id) hξ)).2
  exact (eLpNorm_frequencyHalfWave_zero_le hcont hcompact hh hf hp hptop).trans
    (mul_le_mul' (hc q hq).2 le_rfl)

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Annular
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem tsupport_annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) :
    tsupport (annularSobolevSymbol χ σ) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial, ?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : ℝ × Space n ↦
      (((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) hz)

theorem contDiff_annularSobolevSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) (σ : ℝ) :
    ContDiff ℝ ∞ (annularSobolevSymbol χ σ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hx : z.2 ≠ 0 := by intro h; exact hzero (h ▸ hz)
    have hpos : 0 < z.1 ^ 2 + ‖z.2‖ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    have hb : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦ z.1 ^ 2 + ‖z.2‖ ^ 2) z :=
      (contDiffAt_fst.pow 2).add (ContDiffAt.norm_sq (𝕜 := ℝ) contDiffAt_snd)
    have hp := hb.rpow_const_of_ne (p := σ / 2) hpos.ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hp).mul (hχ.contDiffAt.comp z contDiffAt_snd)
  · have hnear := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto (continuous_snd.tendsto z)
    have heq : annularSobolevSymbol χ σ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [hnear] with q hq
      change χ q.2 = 0 at hq
      simp [annularSobolevSymbol, hq]
    exact contDiffAt_const.congr_of_eventuallyEq heq

theorem annularSobolevSymbol_scaling {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    annularSobolevSymbol χ σ (h, h • ξ) =
      (h ^ σ : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) * χ (h • ξ) := by
  have hs : h ^ 2 + ‖h • ξ‖ ^ 2 = h ^ 2 * (1 + ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    ring
  have hp : (h ^ 2 : ℝ) ^ (σ / 2) = h ^ σ := by
    rw [← Real.rpow_natCast_mul hh.le]
    congr 1
    ring
  simp only [annularSobolevSymbol, hs,
    Real.mul_rpow (sq_nonneg h) (show 0 ≤ 1 + ‖ξ‖ ^ 2 by positivity), hp,
    Complex.ofReal_mul]

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Wave_Compatibility
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Wave

/-- Duality of the inverse Fourier integral against a Schwartz test function. -/
theorem inverseFourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕⁻ φ) ξ * g ξ) = ∫ x, φ x * (𝓕⁻ g) x := by
  have hL : (-(innerₗ (Space n))).flip = -(innerₗ (Space n)) := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -(innerₗ (Space n)))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar
    (by
      change Continuous (fun z : Space n × Space n ↦ -(inner ℝ z.1 z.2))
      exact continuous_inner.neg)
    φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕⁻ φ) ξ = (𝓕⁻ (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourierInv_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (-(innerₗ (Space n))) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (-(innerₗ (Space n))) g x
  simpa only [smul_eq_mul] using h

/-- Distributional duality identifies the inverse L² transform on test functions. -/
theorem inverseFourierL2_integral_pairing {n : ℕ} (g : WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =
      ∫ ξ, (𝓕⁻ φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourierInv_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  change (∫ ξ, (𝓕⁻ φ) ξ * g ξ) =
    ∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x at h
  exact h.symm

/-- For L¹ ∩ L² data, the classical inverse Fourier integral represents
the inverse unitary L² Fourier transform. -/
theorem inverseFourierL2_coe {n : ℕ} (g : WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =ᵐ[volume]
      𝓕⁻ (g : Space n → ℂ) := by
  have hc : Continuous (𝓕⁻ (g : Space n → ℂ)) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (inverseFourierL2_integral_pairing g φ).trans
    (inverseFourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h

end OAI.Analysis.Fourier.Wave
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Wave_Continuity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Wave

theorem waveL2_norm_sq_integral {n : ℕ} (f : WaveL2 n) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  calc
    ‖f‖ ^ 2 = inner ℝ f f := (real_inner_self_eq_norm_sq f).symm
    _ = ∫ ξ, inner ℝ (f ξ) (f ξ) := rfl
    _ = _ := by simp_rw [real_inner_self_eq_norm_sq]

end OAI.Analysis.Fourier.Wave
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Wave_Schwartz
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Wave

theorem integrable_wavePhase_mul {n : ℕ} (t : ℝ) (g : Space n → ℂ)
    (hg : Integrable g) : Integrable (fun ξ ↦ wavePhase t ξ * g ξ) := by
  have hm : AEStronglyMeasurable (fun ξ : Space n ↦ wavePhase t ξ * g ξ)
      (volume : Measure (Space n)) :=
    (continuous_wavePhase t).aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [← integrable_norm_iff hm]
  simpa only [norm_mul, norm_wavePhase, one_mul] using hg.norm

/-- The classical half-wave integral on Schwartz data agrees with the unitary
L² propagator, with the exact angular-frequency normalization of the source. -/
theorem halfWaveL2_schwartz_coe {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (fun x ↦ halfWaveL2 t (f.toLp 2) x) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f := by
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2) = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  let g : WaveL2 n := phaseMultiply t ((𝓕 f).toLp 2)
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      fun ξ ↦ wavePhase t ξ * (𝓕 f) ξ := by
    filter_upwards [phaseMultiply_coe t ((𝓕 f).toLp 2),
      (𝓕 f).coeFn_toLp 2 volume] with ξ h₁ h₂
    dsimp only [g]
    rw [h₁, h₂]
  have hg : Integrable (g : Space n → ℂ) :=
    (integrable_wavePhase_mul t (⇑(𝓕 f : SchwartzMap (Space n) ℂ))
      (𝓕 f).integrable).congr hcoe.symm
  have hInv := inverseFourierL2_coe g hg
  have heq : halfWaveL2 t (f.toLp 2) =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm g := by
    simp only [halfWaveL2, hF, g]
  rw [heq, halfWaveIntegral_eq_fourierInv]
  filter_upwards [hInv] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  simp only [SchwartzMap.fourier_coe]

theorem memLp_halfWaveIntegral_two {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    MemLp (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f) 2 := by
  let u : WaveL2 n := halfWaveL2 t (f.toLp 2 volume)
  have hcoe : (u : Space n → ℂ) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f :=
    halfWaveL2_schwartz_coe t f
  exact (memLp_congr_ae (p := (2 : ENNReal)) hcoe).mp (Lp.memLp u)

theorem halfWaveIntegral_energy {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (∫ x, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let f₂ : WaveL2 n := f.toLp 2 volume
  let u₂ : WaveL2 n := halfWaveL2 t f₂
  have hcoe : (fun x : Space n ↦ u₂ x) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f :=
    halfWaveL2_schwartz_coe t f
  calc
    (∫ x, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ^ 2) =
        ∫ x, ‖u₂ x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hcoe] with x hx
      rw [hx]
    _ = ‖u₂‖ ^ 2 := (waveL2_norm_sq_integral u₂).symm
    _ = ‖f₂‖ ^ 2 := by simp only [u₂, norm_halfWaveL2]
    _ = ∫ x, ‖f₂ x‖ ^ 2 := waveL2_norm_sq_integral f₂
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx]

end OAI.Analysis.Fourier.Wave
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_L2
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate_apply _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

@[simp] theorem besselPotential_zero {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    besselPotential 0 f = f := by
  have hF : Integrable (𝓕 (f : Space n → ℂ)) := by
    simpa only [← SchwartzMap.fourier_coe] using (𝓕 f).integrable
  funext x
  simp only [besselPotential, zero_div, Real.rpow_zero, one_smul]
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp_rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  exact f.integrable.fourierInv_fourier_eq hF f.continuous.continuousAt

/-- Joint continuity of the classical half-wave solution for Schwartz data. -/
theorem continuous_halfWaveIntegral {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) := by
  let F : (Space n × ℝ) → Space n → ℂ := fun z ξ ↦
    Complex.exp (((2 * Real.pi * inner ℝ ξ z.1 : ℝ) : ℂ) * Complex.I) *
      OAI.Analysis.Fourier.Wave.wavePhase z.2 ξ * (𝓕 f) ξ
  have hrep : (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) =
      fun z ↦ ∫ ξ, F z ξ := by
    funext z
    rw [OAI.Analysis.Fourier.Wave.halfWaveIntegral_eq_fourierInv, Real.fourierInv_eq']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ ↦ by
      simp only [F, smul_eq_mul, mul_assoc, SchwartzMap.fourier_coe]
  rw [hrep]
  apply continuous_of_dominated (bound := fun ξ ↦ ‖(𝓕 f) ξ‖)
  · intro z
    have hleft : Continuous (fun ξ : Space n ↦
        Complex.exp (((2 * Real.pi * inner ℝ ξ z.1 : ℝ) : ℂ) * Complex.I) *
          OAI.Analysis.Fourier.Wave.wavePhase z.2 ξ) := by
      unfold OAI.Analysis.Fourier.Wave.wavePhase
      fun_prop
    exact (hleft.mul (𝓕 f).continuous).aestronglyMeasurable
  · intro z
    exact Filter.Eventually.of_forall fun ξ ↦ by
      simp [F, Complex.norm_exp]
  · exact (𝓕 f).integrable.norm
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      unfold F OAI.Analysis.Fourier.Wave.wavePhase
      fun_prop

/-- Square-integrability in physical space and time, without derivative loss. -/
theorem memLp_halfWaveIntegral_spacetime_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2
      (observationMeasure n) := by
  have hm : AEStronglyMeasurable
      (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) (observationMeasure n) :=
    (continuous_halfWaveIntegral f).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hsq : AEStronglyMeasurable
      (fun z : Space n × ℝ ↦ ‖halfWaveIntegral z.2 f z.1‖ ^ 2) (observationMeasure n) :=
    ((continuous_halfWaveIntegral f).norm.pow 2).aestronglyMeasurable
  apply (integrable_prod_iff' hsq).mpr
  constructor
  · exact Filter.Eventually.of_forall fun t ↦
      (memLp_two_iff_integrable_sq_norm
        ((continuous_halfWaveIntegral f).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mp
        (OAI.Analysis.Fourier.Wave.memLp_halfWaveIntegral_two t f)
  · simp only [norm_pow, norm_norm, OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy]
    exact integrable_const _

/-- Exact conservation of energy on the unit-length observation interval. -/
theorem halfWaveIntegral_spacetime_energy {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    (∫ z : Space n × ℝ, ‖halfWaveIntegral z.2 f z.1‖ ^ 2 ∂observationMeasure n) =
      ∫ x, ‖f x‖ ^ 2 := by
  have hsq := (memLp_two_iff_integrable_sq_norm
    ((continuous_halfWaveIntegral f).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (observationMeasure n))).mp (memLp_halfWaveIntegral_spacetime_two f)
  rw [observationMeasure, integral_prod_symm _ hsq]
  simp only [OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy, integral_const]
  norm_num [Measure.real, Real.volume_Icc]

/-- The zero-loss p=2 local-smoothing identity for the source's actual
oscillatory integral and product-space norm. -/
theorem halfWaveIntegral_spacetime_eLpNorm_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) =
      eLpNorm f 2 volume := by
  rw [(memLp_halfWaveIntegral_spacetime_two f).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num),
    (f.memLp 2 volume).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [halfWaveIntegral_spacetime_energy]

/-- The p=2, ε=0 branch of the main theorem, with constant exactly one. -/
theorem localSmoothing_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    MemLp (besselPotential (smoothingOrder n 2) f) 2 volume ∧
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) ≤
      eLpNorm (besselPotential (smoothingOrder n 2) f) 2 volume := by
  simp only [smoothingOrder_two, besselPotential_zero]
  exact ⟨f.memLp 2 volume, memLp_halfWaveIntegral_spacetime_two f,
    (halfWaveIntegral_spacetime_eLpNorm_two f).le⟩

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_SquareFunction_Shell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

theorem continuous_spatialPhase {n : ℕ} (x : Space n) : Continuous (spatialPhase x) := by
  unfold spatialPhase
  fun_prop

end OAI.Analysis.Fourier.SquareFunction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Projection
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem annularProject_symbol_temperate {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h) :
    Function.HasTemperateGrowth (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ))) := by
  have hs : HasCompactSupport (fun ξ ↦ χ ((h * (2 * Real.pi)) • ξ)) :=
    hc.comp_smul (mul_ne_zero hh.ne' (by positivity))
  have hd : ContDiff ℝ ∞ (fun ξ ↦ χ ((h * (2 * Real.pi)) • ξ)) :=
    hχ.comp (by fun_prop)
  simpa only [smul_smul] using hs.hasTemperateGrowth hd

theorem fourier_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    (𝓕 (annularProject χ h f) : SchwartzMap (Space n) ℂ) ξ =
      χ (h • ((2 * Real.pi) • ξ)) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ := by
  rw [annularProject, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (annularProject_symbol_temperate hχ hc hh)]
  rfl

theorem angularFourier_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (annularProject χ h f) ξ = χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have he : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  conv_lhs => rw [← he]
  rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  change (𝓕 (annularProject χ h f) : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
  rw [fourier_annularProject hχ hc hh f, he]
  congr 1
  rw [SchwartzMap.fourier_coe, ← OAI.Analysis.Fourier.Wave.angularFourier_scaled, he]

theorem annularProject_eq_frequencyHalfWave {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    annularProject χ h f x = OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f x := by
  rw [annularProject, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe]
  rw [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply (annularProject_symbol_temperate hχ hc hh)]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      OAI.Analysis.Fourier.Wave.angularFourier_scaled, smul_eq_mul, SchwartzMap.fourier_coe]

theorem eLpNorm_annularProject_le {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    eLpNorm (annularProject χ h f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume * eLpNorm f p volume := by
  have he : (annularProject χ h f : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f :=
    funext (annularProject_eq_frequencyHalfWave hχ hc hh f)
  rw [he]
  exact eLpNorm_frequencyHalfWave_zero_le hχ.continuous hc hh f.integrable hp hptop

theorem integrable_angularInverse_cutoff {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) : Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ = (𝓕⁻ g : SchwartzMap (Space n) ℂ) := by
    funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
    rfl
  rw [he]
  exact (𝓕⁻ g : SchwartzMap (Space n) ℂ).integrable

theorem annularProject_uniform_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → ∀ f : SchwartzMap (Space n) ℂ,
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (annularProject χ h f) p volume ≤ ENNReal.ofReal A * eLpNorm f p volume := by
  let D := eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume
  have hD : D ≠ ⊤ := (memLp_one_iff_integrable.mpr (integrable_angularInverse_cutoff hχ hc)).eLpNorm_ne_top
  have hd : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro h hh f p hp hptop
  exact (eLpNorm_annularProject_le hχ hc hh f hp hptop).trans (mul_le_mul' hd le_rfl)

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BesselPotential_Annular
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory
open scoped ContDiff ENNReal

namespace OAI.Analysis.Fourier.BesselPotential

/-- Exact cancellation of the normalized inverse Bessel symbol on an annulus. -/
theorem inverse_annular_bessel_symbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    (h^σ : ℝ) • (OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,h • ξ) *
      (((1+‖ξ‖^2)^(σ/2) : ℝ) • (1 : ℂ))) = χ (h • ξ) := by
  have hbase : 0 < 1+‖ξ‖^2 := by positivity
  have h₁ : (h^σ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh σ).ne'
  have h₂ : ((1+‖ξ‖^2)^(σ/2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hbase _).ne'
  rw [OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol_scaling χ (-σ) hh]
  rw [Real.rpow_neg hh.le,show -σ/2 = -(σ/2) by ring,Real.rpow_neg hbase.le]
  simp only [Complex.real_smul,Complex.ofReal_inv,mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr h₁,Complex.ofReal_ne_zero.mpr h₂]

/-- Applying an annular cutoff to the input is the normalized inverse
Bessel multiplier applied to its actual Bessel potential. -/
theorem frequencyHalfWave_eq_inverse_bessel {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f x = h^σ •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,ξ))
        h 0 (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave,zero_mul,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul]
  rw [← OAI.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real]
  congr 1
  funext ξ
  rw [angularFourier_besselPotential]
  have hc := inverse_annular_bessel_symbol χ σ hh ξ
  simp only [Complex.real_smul,mul_one] at hc ⊢
  calc
    χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ =
      ((h^σ : ℝ) : ℂ) * (OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,h • ξ) *
        (((1+‖ξ‖^2)^(σ/2) : ℝ) : ℂ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by rw [hc]
    _ = _ := by ring

/-- The annular inverse estimate, uniform in the scale and in the finite
Lp exponent. The cutoff need not equal one anywhere. -/
theorem annularProject_inverse_bessel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hzero : (0 : Space n) ∉ tsupport χ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume ≤
        ENNReal.ofReal (C*h^σ) * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.Fourier.BochnerRiesz.uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (OAI.Analysis.Fourier.BochnerRiesz.contDiff_annularSobolevSymbol hχ hzero (-σ))
    (OAI.Analysis.Fourier.BochnerRiesz.tsupport_annularSobolevSymbol χ (-σ))
  refine ⟨C,hC,?_⟩
  intro h hh hone f p hp hptop
  have hint : Integrable (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) := by
    rw [← besselPotentialSchwartz_eq]
    exact (besselPotentialSchwartz σ f).integrable
  have heq : (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f : Space n → ℂ) = h^σ •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,ξ))
        h 0 (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) := by
    funext x
    rw [OAI.Analysis.Fourier.BochnerRiesz.annularProject_eq_frequencyHalfWave hχ hc hh]
    exact frequencyHalfWave_eq_inverse_bessel χ σ hh f x
  rw [heq,eLpNorm_const_smul,Real.enorm_eq_ofReal (Real.rpow_nonneg hh.le _)]
  calc
    _ ≤ ENNReal.ofReal (h^σ) * (ENNReal.ofReal C *
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume) :=
      mul_le_mul' le_rfl (hbound h ⟨hh.le,hone⟩ h hh _ hint p hp hptop)
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ac_rfl

end OAI.Analysis.Fourier.BesselPotential
end
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_Cutoff
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- A smooth compact annular cutoff, with explicitly separated inner
and outer plateaux. -/
theorem exists_annular_cutoff {n : ℕ} {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ χ : Space n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (0 : Space n) ∉ tsupport χ ∧
      (∀ ξ, b ≤ ‖ξ‖ → ‖ξ‖ ≤ c → χ ξ = 1) ∧
      (∀ ξ, χ ξ ≠ 0 → a < ‖ξ‖ ∧ ‖ξ‖ < d) := by
  let inner : ContDiffBump (0 : Space n) := ⟨a, b, ha, hab⟩
  let outer : ContDiffBump (0 : Space n) := ⟨c, d, lt_of_lt_of_le (ha.trans hab) hbc, hcd⟩
  let χ : Space n → ℂ := fun ξ ↦ ((1 - inner ξ) * outer ξ : ℝ)
  have hsm : ContDiff ℝ ∞ χ := by
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub inner.contDiff).mul outer.contDiff)
  have hband (ξ : Space n) (hξ : χ ξ ≠ 0) : a < ‖ξ‖ ∧ ‖ξ‖ < d := by
    constructor
    · by_contra! hsmall
      have hi : inner ξ = 1 := inner.one_of_mem_closedBall (by
        simpa only [mem_closedBall, dist_zero_right] using hsmall)
      exact hξ (by simp [χ, hi])
    · have ho : outer ξ ≠ 0 := by
        intro hz
        exact hξ (by simp [χ, hz])
      have hm : ξ ∈ Function.support outer := ho
      rw [outer.support_eq] at hm
      simpa only [mem_ball, dist_zero_right] using hm
  have hs : tsupport χ ⊆ closedBall (0 : Space n) d := by
    apply closure_minimal _ isClosed_closedBall
    intro ξ hξ
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using (hband ξ hξ).2.le)
  have hlow : tsupport χ ⊆ {ξ : Space n | a ≤ ‖ξ‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro ξ hξ
    exact (hband ξ hξ).1.le
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space n) d).of_isClosed_subset isClosed_closure hs
  refine ⟨χ, hsm, hc, ?_, ?_, hband⟩
  · intro hz
    have h := hlow hz
    simp only [Set.mem_ofPred_eq, norm_zero, not_le.mpr ha] at h
  · intro ξ hb' hc'
    have hi : inner ξ = 0 := inner.zero_of_le_dist (by
      simpa only [dist_zero_right] using hb')
    have ho : outer ξ = 1 := outer.one_of_mem_closedBall (by
      simpa only [mem_closedBall, dist_zero_right] using hc')
    simp [χ, hi, ho]

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_SquareFunction_Maximal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
The strong-type step in the maximal-function argument in `stein_square.tex`.
The estimates below are for actual superlevel sets and Lebesgue integrals.
-/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set intervalIntegral
open scoped ENNReal

private theorem primitive_power {p : ℝ} (hp : 0 < p) (b : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..b, p * t ^ (p - 1)) = b ^ p := by
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  simp only [sub_add_cancel, Real.zero_rpow (ne_of_gt hp), sub_zero]
  field_simp

/-- The `p`th moment is the weighted integral of the superlevel-set measures. -/
theorem lintegral_power_layercake {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} *
        ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
  have h := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hfn) hf.aemeasurable
    (g := fun t : ℝ => p * t ^ (p - 1))
    (fun t ht => (intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hp.le (Real.rpow_nonneg ht.le _))
  simp_rw [primitive_power hp] at h
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
      apply lintegral_congr; intro x
      exact ENNReal.ofReal_rpow_of_nonneg (hfn x) hp.le
    _ = _ := h.trans (lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_rpow_of_pos ht]
      exact (mul_assoc _ _ _).symm))

/-- A finite power integral in the form used after interchanging tail integrals. -/
theorem lintegral_power_Ioo {b q : ℝ} (hb : 0 ≤ b) (hq : -1 < q) :
    (∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (q + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ q) (Ioo 0 b) :=
    (intervalIntegrable_rpow' hq (a := 0) (b := b)).1.mono_set Ioo_subset_Ioc_self
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 b), 0 ≤ t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  calc
    _ = ∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ENNReal.ofReal_rpow_of_pos ht.1
    _ = ENNReal.ofReal (∫ t : ℝ in Ioo 0 b, t ^ q) := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
        integral_rpow (Or.inl hq)]
      simp [Real.zero_rpow (by linarith : q + 1 ≠ 0)]

end OAI.Analysis.Fourier.SquareFunction
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_MaximalSummation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem eLpNorm_rpow_eq_lintegral {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure X} {f : X → E}
    {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul]
  have h : (1 / p) * p = 1 := by field_simp
  rw [h, ENNReal.rpow_one]

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_SquareFunction_KernelHilbert
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

/-! Compact frequency symbols with continuous radius dependence define
genuine differentiable Hilbert-valued inverse Fourier kernels. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform

theorem integrable_spatialPhase_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Space n)
    {a : Space n → E} (ha : Integrable a) :
    Integrable (fun ξ => spatialPhase x ξ • a ξ) := by
  have hmeas : AEStronglyMeasurable (fun ξ => spatialPhase x ξ • a ξ) volume :=
    (continuous_spatialPhase x).aestronglyMeasurable.smul ha.aestronglyMeasurable
  have hn (ξ : Space n) : ‖spatialPhase x ξ • a ξ‖ ≤ ‖a ξ‖ := by
    rw [norm_smul, norm_spatialPhase, one_mul]
  exact ha.mono hmeas (Filter.Eventually.of_forall hn)

theorem fourierInv_eq_spatialPhase_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (a : Space n → E) (x : Space n) :
    𝓕⁻ a x = ∫ ξ, spatialPhase x ξ • a ξ := by
  rw [Real.fourierInv_eq']
  rfl

end OAI.Analysis.Fourier.SquareFunction
end

section
-- module Solutions.OAIQ538LS.Fourier_BochnerRiesz_FiniteFourier
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem fourierInv_finset_sum {n : ℕ} {I : Type*} (s : Finset I) (a : I → Space n → ℂ)
    (ha : ∀ i ∈ s, Integrable (a i)) :
    𝓕⁻ (fun ξ ↦ ∑ i ∈ s, a i ξ) = fun x ↦ ∑ i ∈ s, 𝓕⁻ (a i) x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, Finset.smul_sum]
  exact integral_finsetSum s (fun i hi ↦ OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x (ha i hi))

theorem aesm_fourierInv_ff {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    AEStronglyMeasurable (𝓕⁻ g) volume := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have he : 𝓕⁻ g = (fun x : Space n ↦ 𝓕 g (-x)) :=
    funext (Real.fourierInv_eq_fourier_neg g)
  rw [he]
  exact (hc.comp continuous_neg).aestronglyMeasurable

end OAI.Analysis.Fourier.BochnerRiesz
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_DyadicCutoff
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open Set Metric Filter _root_.MeasureTheory
open scoped ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

theorem smoothingDyadicScale_pos (j : ℕ) : 0 < smoothingDyadicScale j := by
  unfold smoothingDyadicScale
  positivity

theorem smoothingDyadicScale_le_one (j : ℕ) : smoothingDyadicScale j ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem smoothingDyadicScale_succ (j : ℕ) :
    smoothingDyadicScale (j + 1) = (1 / 2 : ℝ) * smoothingDyadicScale j := by
  simp only [smoothingDyadicScale, pow_succ]
  ring

theorem contDiff_smoothingLowCutoff (n : ℕ) :
    ContDiff ℝ ∞ (@smoothingLowCutoff n) :=
  Complex.ofRealCLM.contDiff.comp (smoothingLowBump n).contDiff

theorem hasCompactSupport_smoothingLowCutoff (n : ℕ) :
    HasCompactSupport (@smoothingLowCutoff n) := by
  exact (smoothingLowBump n).hasCompactSupport.comp_left rfl

theorem smoothingLowCutoff_eq_one {n : ℕ} {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    smoothingLowCutoff ξ = 1 := by
  have hξ' : ‖ξ‖ ≤ 8 := hξ.trans (by norm_num)
  have h := (smoothingLowBump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, smoothingLowBump] using hξ')
  simp only [smoothingLowCutoff, h, Complex.ofReal_one]

theorem norm_smoothingLowCutoff_le_one {n : ℕ} (ξ : Space n) :
    ‖smoothingLowCutoff ξ‖ ≤ 1 := by
  simpa only [smoothingLowCutoff, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (smoothingLowBump n).nonneg] using
    (smoothingLowBump n).le_one (x := ξ)

theorem contDiff_smoothingAnnularCutoff (n : ℕ) :
    ContDiff ℝ ∞ (@smoothingAnnularCutoff n) := by
  have hd : ContDiff ℝ ∞ (fun ξ : Space n ↦ (1 / 2 : ℝ) • ξ) :=
    contDiff_id.const_smul _
  exact ((contDiff_smoothingLowCutoff n).comp hd).sub (contDiff_smoothingLowCutoff n)

theorem hasCompactSupport_smoothingAnnularCutoff (n : ℕ) :
    HasCompactSupport (@smoothingAnnularCutoff n) :=
  ((hasCompactSupport_smoothingLowCutoff n).comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)).sub
    (hasCompactSupport_smoothingLowCutoff n)

theorem smoothingAnnularCutoff_eq_zero {n : ℕ} {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    smoothingAnnularCutoff ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg ξ]
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_one hh,
    smoothingLowCutoff_eq_one hξ, sub_self]

theorem zero_notMem_tsupport_smoothingAnnularCutoff (n : ℕ) :
    (0 : Space n) ∉ tsupport smoothingAnnularCutoff := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0 : ℝ) < 1)] with ξ hξ
  exact smoothingAnnularCutoff_eq_zero (le_of_lt (by
    simpa only [mem_ball, dist_zero_right] using hξ))

theorem eventually_smoothingLowCutoff_dyadic_eq_one {n : ℕ} (ξ : Space n) :
    ∀ᶠ N : ℕ in atTop, smoothingLowCutoff (smoothingDyadicScale N • ξ) = 1 := by
  have hscale : Tendsto smoothingDyadicScale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto (fun N ↦ smoothingDyadicScale N • ξ) atTop (𝓝 (0 : Space n)) := by
    simpa only [zero_smul] using hscale.smul_const ξ
  filter_upwards [hz.eventually (Metric.ball_mem_nhds (0 : Space n)
    (by norm_num : (0 : ℝ) < 1))] with N hN
  exact smoothingLowCutoff_eq_one (le_of_lt (by
    simpa only [mem_ball, dist_zero_right] using hN))

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_SquareFunction_VectorYoung
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

/-! Young's inequality for the Banach-valued kernels used in the
square-function argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

theorem convolveKernel_commuted {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) :
    convolveKernel K f x = ∫ y, f (x - y) • K y := by
  unfold convolveKernel
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => f y • K (x - y)) volume x).symm

theorem eLpNorm_convolveKernel_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hK : Continuous K)
    (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (convolveKernel K f) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hconv : AEStronglyMeasurable (convolveKernel K f) volume :=
    by
      have h : AEStronglyMeasurable (fun q : Space n × Space n => f q.2 • K (q.1 - q.2))
          (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_snd.smul (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume))
      exact h.integral_prod_right'
  have he : (∫⁻ x, ‖convolveKernel K f x‖ₑ ^ p.toReal) ≤
      (∫⁻ y, ‖K y‖ₑ) ^ p.toReal * ∫⁻ x, ‖f x‖ₑ ^ p.toReal := by
    apply le_trans ?_ (OAI.Analysis.Fourier.WavePackets.lintegral_convolution_rpow_le
      hK.enorm.measurable hf.enorm hpr)
    apply lintegral_mono
    intro x
    apply ENNReal.rpow_le_rpow ?_ hpr0.le
    rw [convolveKernel_commuted]
    simpa only [enorm_smul, mul_comm] using
      enorm_integral_le_lintegral_enorm (fun y => f (x - y) • K y)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  have hb := ENNReal.rpow_le_rpow he (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one] using hb

end OAI.Analysis.Fourier.SquareFunction
end

section
-- module Solutions.OAIQ538LS.Fourier_SquareFunction_ConvolutionDensity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

/-! Transfer an `Lᵖ` convolution estimate from Schwartz functions to the
integrable inputs appearing in the local square-function decomposition. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal NNReal

theorem exists_schwartz_eLpNorm_sub_le {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ} (hf : MemLp f p volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hc, hd, hbound⟩ := MemLp.exist_eLpNorm_sub_le hpt hp hf hε
  exact ⟨hc.toSchwartzMap hd, hbound⟩

theorem exists_pos_mul_ofReal_le {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ C * ENNReal.ofReal η ≤ ε := by
  have he : 0 < (ε : ℝ) := hε
  refine ⟨(ε : ℝ) / (C.toReal + 1), by positivity, ?_⟩
  have hb : C.toReal * ((ε : ℝ) / (C.toReal + 1)) ≤ ε := by
    calc
      _ ≤ (C.toReal + 1) * ((ε : ℝ) / (C.toReal + 1)) := by
        gcongr
        linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    using ENNReal.ofReal_le_ofReal hb

end OAI.Analysis.Fourier.SquareFunction
end

section
-- module Solutions.OAIQ538LS.Fourier_Restriction_Truncation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem amplitudeHigh_add_low {X : Type*} (f : X → ℂ) (t : ℝ) :
    (fun x ↦ amplitudeHigh f t x + amplitudeLow f t x) = f := by
  funext x
  by_cases hx : ‖f x‖ ≤ t
  · simp [amplitudeHigh, amplitudeLow, hx, not_lt.mpr hx]
  · simp [amplitudeHigh, amplitudeLow, hx, lt_of_not_ge hx]

theorem integrable_amplitudeLow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ) (t : ℝ) :
    Integrable (amplitudeLow f t) μ :=
  hf1.indicator (measurableSet_le hf.norm measurable_const)

theorem integrable_amplitudeHigh {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ) (t : ℝ) :
    Integrable (amplitudeHigh f t) μ :=
  hf1.indicator (measurableSet_lt measurable_const hf.norm)

end OAI.Analysis.Fourier.Restriction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Restriction_FourierAmplitude
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem angularFourier_eq_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hπ, one_smul] using
    OAI.Analysis.Fourier.Wave.angularFourier_scaled f ((2 * Real.pi)⁻¹ • ξ)

end OAI.Analysis.Fourier.Restriction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Restriction_FourierProduct
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem integrable_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ) :
    Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFu : Integrable (⇑(𝓕 u : SchwartzMap (Space n) ℂ)) volume := (𝓕 u).integrable
  have H := hFu.comp_smul (inv_ne_zero hπ)
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularFourier u = fun ξ ↦ (𝓕 u : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    funext ξ
    exact angularFourier_eq_scaled u ξ
  rwa [he]

end OAI.Analysis.Fourier.Restriction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_DyadicReconstruction
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

theorem integrable_angularKernel_mul {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g) (x : Space n) :
    Integrable (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ) := by
  apply hg.norm.mono'
  · exact (by fun_prop : Continuous (fun ξ : Space n ↦
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards [] with ξ
    simp [Complex.norm_exp]

theorem angularInverse_sub_of_integrable {n : ℕ} {g k : Space n → ℂ}
    (hg : Integrable g) (hk : Integrable k) (x : Space n) :
    angularInverse (fun ξ ↦ g ξ - k ξ) x = angularInverse g x - angularInverse k x := by
  simp only [angularInverse, mul_sub,
    integral_sub (integrable_angularKernel_mul hg x) (integrable_angularKernel_mul hk x), smul_sub]

theorem integrable_wave_cutoff_symbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ ξ, ‖χ ξ‖ ≤ C)
    (h t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      χ (h • ξ) * angularFourier f ξ) := by
  have hF := OAI.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f
  apply (hF.norm.const_mul C).mono'
  · exact (by fun_prop : Continuous (fun ξ : Space n ↦
      Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * χ (h • ξ))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · filter_upwards [] with ξ
    simpa only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul] using
      mul_le_mul_of_nonneg_right (hC (h • ξ)) (norm_nonneg (angularFourier f ξ))

theorem halfWaveIntegral_projected {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) (x : Space n) :
    halfWaveIntegral t (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) x =
      frequencyHalfWave χ h t f x := by
  simp only [halfWaveIntegral, frequencyHalfWave,
    OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hχ hc hh f, mul_assoc]

theorem continuous_frequencyHalfWave_schwartz {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ ↦ frequencyHalfWave χ h z.2 f z.1) := by
  simpa only [halfWaveIntegral_projected hχ hc hh f] using
    continuous_halfWaveIntegral (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f)

theorem smoothing_annular_wave_eq_sub {n : ℕ} (j : ℕ) (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x =
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale (j + 1)) t f x -
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale j) t f x := by
  have hI (h : ℝ) := integrable_wave_cutoff_symbol (contDiff_smoothingLowCutoff n).continuous
    norm_smoothingLowCutoff_le_one h t f
  unfold frequencyHalfWave
  rw [← angularInverse_sub_of_integrable (hI _) (hI _) x]
  congr 1
  funext ξ
  simp only [smoothingAnnularCutoff, smoothingDyadicScale_succ, smul_smul]
  ring

/-- The actual half-wave integrals obey the finite telescoping decomposition. -/
theorem smoothing_wave_dyadic_partition {n : ℕ} (N : ℕ) (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    frequencyHalfWave smoothingLowCutoff 1 t f x +
      ∑ j ∈ Finset.range N,
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x =
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale N) t f x := by
  induction N with
  | zero => simp [smoothingDyadicScale]
  | succ N hN =>
    rw [Finset.sum_range_succ, ← add_assoc, hN, smoothing_annular_wave_eq_sub]
    ring

/-- Dominated convergence removes the low-pass truncation for the literal
Fourier-integral propagator, pointwise in both space and time. -/
theorem tendsto_smoothing_low_wave {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale N) t f x)
      atTop (𝓝 (halfWaveIntegral t f x)) := by
  unfold frequencyHalfWave halfWaveIntegral angularInverse
  apply Tendsto.const_smul
  apply tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖angularFourier f ξ‖)
  · intro N
    exact (integrable_angularKernel_mul
      (integrable_wave_cutoff_symbol (contDiff_smoothingLowCutoff n).continuous
        norm_smoothingLowCutoff_le_one _ t f) x).aestronglyMeasurable
  · exact (OAI.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f).norm
  · intro N
    filter_upwards [] with ξ
    have H := mul_le_mul_of_nonneg_right
      (norm_smoothingLowCutoff_le_one (smoothingDyadicScale N • ξ))
      (norm_nonneg (angularFourier f ξ))
    simpa [norm_mul, Complex.norm_exp] using H
  · filter_upwards [] with ξ
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothingLowCutoff_dyadic_eq_one ξ] with N hN
    simp only [hN, mul_one]

theorem tendsto_smoothing_wave_dyadic_partition {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦ frequencyHalfWave smoothingLowCutoff 1 t f x +
      ∑ j ∈ Finset.range N,
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x)
      atTop (𝓝 (halfWaveIntegral t f x)) := by
  simpa only [smoothing_wave_dyadic_partition] using tendsto_smoothing_low_wave t f x

theorem eLpNorm_le_base_add_tsum_of_tendsto {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {u₀ v : X → E} {u : ℕ → X → E}
    (h₀ : AEStronglyMeasurable u₀ μ) (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hv : AEStronglyMeasurable v μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlim : ∀ x, Tendsto (fun N ↦ u₀ x + ∑ j ∈ Finset.range N, u j x)
      atTop (𝓝 (v x))) :
    eLpNorm v p μ ≤ eLpNorm u₀ p μ + ∑' j, eLpNorm (u j) p μ := by
  apply Lp.eLpNorm_le_of_ae_tendsto
    (f := fun N x ↦ u₀ x + ∑ j ∈ Finset.range N, u j x)
    (Eventually.of_forall fun N ↦ ?_)
    (fun N ↦ h₀.add (Finset.aestronglyMeasurable_fun_sum _ (fun j _ ↦ hu j)))
    (Eventually.of_forall hlim)
  have he : (fun x ↦ u₀ x + ∑ j ∈ Finset.range N, u j x) =
      u₀ + ∑ j ∈ Finset.range N, u j := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [he]
  calc
    eLpNorm (u₀ + ∑ j ∈ Finset.range N, u j) p μ ≤
        eLpNorm u₀ p μ + eLpNorm (∑ j ∈ Finset.range N, u j) p μ :=
      eLpNorm_add_le (hf := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (hg := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (μ := μ) (p := p) (f := u₀)
        (g := ∑ j ∈ Finset.range N, u j) hp
    _ ≤ eLpNorm u₀ p μ + ∑ j ∈ Finset.range N, eLpNorm (u j) p μ :=
      add_le_add le_rfl (eLpNorm_sum_le (hfs := fun _ _ => by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (μ := μ) (p := p) (f := u)
        (s := Finset.range N) hp)
    _ ≤ eLpNorm u₀ p μ + ∑' j, eLpNorm (u j) p μ :=
      add_le_add le_rfl (ENNReal.sum_le_tsum (s := Finset.range N)
        (f := fun j ↦ eLpNorm (u j) p μ))

theorem aestronglyMeasurable_smoothing_low {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) {h : ℝ} (hh : 0 < h) :
    AEStronglyMeasurable (fun z : Space n × ℝ ↦
      frequencyHalfWave smoothingLowCutoff h z.2 f z.1) (observationMeasure n) :=
  (continuous_frequencyHalfWave_schwartz (n := n) (χ := @smoothingLowCutoff n)
    (h := h) (contDiff_smoothingLowCutoff n) (hasCompactSupport_smoothingLowCutoff n)
    hh f).aestronglyMeasurable

theorem aestronglyMeasurable_smoothing_annular {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (j : ℕ) :
    AEStronglyMeasurable (fun z : Space n × ℝ ↦
      frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
      (observationMeasure n) :=
  (continuous_frequencyHalfWave_schwartz (n := n) (χ := @smoothingAnnularCutoff n)
    (h := smoothingDyadicScale j) (contDiff_smoothingAnnularCutoff n)
    (hasCompactSupport_smoothingAnnularCutoff n) (smoothingDyadicScale_pos j) f).aestronglyMeasurable

/-- The dyadic triangle inequality for the actual solution. No summability
assumption is hidden here: the right side is an extended nonnegative sum. -/
theorem eLpNorm_halfWave_le_dyadic {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) +
      ∑' j, eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) := by
  exact eLpNorm_le_base_add_tsum_of_tendsto
    (aestronglyMeasurable_smoothing_low f (by norm_num))
    (aestronglyMeasurable_smoothing_annular f)
    (continuous_halfWaveIntegral f).aestronglyMeasurable hp
    (fun z ↦ tendsto_smoothing_wave_dyadic_partition z.2 f z.1)

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_DyadicWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

theorem smoothingDyadicLog_eq (j : ℕ) :
    smoothingDyadicLog j = 1 + (j : ℝ) * Real.log 2 := by
  simp [smoothingDyadicLog, smoothingDyadicScale, Real.log_pow]

theorem smoothingDyadicLog_pos (j : ℕ) : 0 < smoothingDyadicLog j := by
  rw [smoothingDyadicLog_eq]
  positivity

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h

theorem smoothingDyadicLog_le (j : ℕ) : smoothingDyadicLog j ≤ (j : ℝ) + 1 := by
  rw [smoothingDyadicLog_eq]
  nlinarith [log_two_le_one, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem smoothingDyadicScale_rpow (j : ℕ) (ε : ℝ) :
    smoothingDyadicScale j ^ ε = ((2 : ℝ)⁻¹ ^ ε) ^ j := by
  rw [smoothingDyadicScale, ← Real.rpow_natCast_mul (by norm_num)]
  rw [mul_comm (j : ℝ) ε, Real.rpow_mul_natCast (by norm_num)]

theorem summable_shifted_pow_mul_geometric (A : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ A * r ^ j) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one A
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left r⁻¹
  convert ht using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem summable_smoothing_sobolev_weights (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun j : ℕ ↦ smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A) := by
  let r : ℝ := (2 : ℝ)⁻¹ ^ ε
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hs := summable_shifted_pow_mul_geometric A hr hr1
  apply Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (smoothingDyadicScale_pos j).le ε)
      (pow_nonneg (smoothingDyadicLog_pos j).le A)) (fun j ↦ ?_) hs
  rw [smoothingDyadicScale_rpow]
  change r ^ j * smoothingDyadicLog j ^ A ≤ ((j : ℝ) + 1) ^ A * r ^ j
  rw [mul_comm (r ^ j)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (smoothingDyadicLog_pos j).le (smoothingDyadicLog_le j) A)
    (pow_nonneg hr.le j)

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_DyadicAssembly
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

/-- Summable bounds for the actual annular half-wave pieces, together with
the low-frequency bound, give both membership and the full spacetime bound. -/
theorem smoothing_bound_of_dyadic_bounds {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Space n → ℂ} (hg : MemLp g p volume)
    {w : ℕ → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw : Summable w)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hlow : eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal C₀ * eLpNorm g p volume)
    (hann : ∀ j, eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume) :
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C₀ + C₁ * ∑' j, w j) * eLpNorm g p volume := by
  have hsum : (∑' j, ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume) =
      ENNReal.ofReal (C₁ * ∑' j, w j) * eLpNorm g p volume := by
    simp_rw [ENNReal.ofReal_mul hC₁]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg hw₀ hw, ← ENNReal.ofReal_mul hC₁]
  have hb : eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
      p (observationMeasure n) ≤
      ENNReal.ofReal (C₀ + C₁ * ∑' j, w j) * eLpNorm g p volume := by
    calc
      _ ≤ eLpNorm (fun z : Space n × ℝ ↦
          frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1) p (observationMeasure n) +
          ∑' j, eLpNorm (fun z : Space n × ℝ ↦
            frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
            p (observationMeasure n) := eLpNorm_halfWave_le_dyadic f hp
      _ ≤ ENNReal.ofReal C₀ * eLpNorm g p volume +
          ∑' j, ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume :=
        add_le_add hlow (ENNReal.tsum_le_tsum hann)
      _ = _ := by
        rw [hsum, ← add_mul, ← ENNReal.ofReal_add hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))]
  refine ⟨⟨(continuous_halfWaveIntegral f).aestronglyMeasurable, ?_⟩, hb⟩
  exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_DyadicSupport
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open Set Metric
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

theorem smoothingLowCutoff_eq_one_of_norm_le_eight {n : ℕ} {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 8) : smoothingLowCutoff ξ = 1 := by
  have h := (smoothingLowBump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, smoothingLowBump] using hξ)
  simp only [smoothingLowCutoff, h, Complex.ofReal_one]

theorem smoothingLowCutoff_eq_zero_of_sixteen_le_norm {n : ℕ} {ξ : Space n}
    (hξ : 16 ≤ ‖ξ‖) : smoothingLowCutoff ξ = 0 := by
  have h := (smoothingLowBump n).zero_of_le_dist (by
    simpa only [dist_zero_right, smoothingLowBump] using hξ)
  simp only [smoothingLowCutoff, h, Complex.ofReal_zero]

theorem smoothingAnnularCutoff_eq_zero_of_norm_le_eight {n : ℕ} {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 8) : smoothingAnnularCutoff ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg ξ]
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_one_of_norm_le_eight hh,
    smoothingLowCutoff_eq_one_of_norm_le_eight hξ, sub_self]

theorem smoothingAnnularCutoff_eq_zero_of_thirtyTwo_le_norm {n : ℕ} {ξ : Space n}
    (hξ : 32 ≤ ‖ξ‖) : smoothingAnnularCutoff ξ = 0 := by
  have hh : 16 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_zero_of_sixteen_le_norm hh,
    smoothingLowCutoff_eq_zero_of_sixteen_le_norm (by linarith : 16 ≤ ‖ξ‖), sub_self]

theorem tsupport_smoothingAnnularCutoff_subset (n : ℕ) :
    tsupport (@smoothingAnnularCutoff n) ⊆ {ξ : Space n | 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32} := by
  apply closure_minimal _
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  intro ξ hξ
  change 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32
  constructor
  · by_contra! hsmall
    exact hξ (smoothingAnnularCutoff_eq_zero_of_norm_le_eight hsmall.le)
  · by_contra! hlarge
    exact hξ (smoothingAnnularCutoff_eq_zero_of_thirtyTwo_le_norm hlarge.le)

/-- An enlarged annular cutoff, separated far enough from zero for the
logarithmic normalizing family used in Sobolev summation. -/
theorem exists_smoothing_enlarged_cutoff (n : ℕ) :
    ∃ χ : Space n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (0 : Space n) ∉ tsupport χ ∧
      (∀ ξ, smoothingAnnularCutoff ξ ≠ 0 → χ ξ = 1) ∧
      (∀ ξ, ‖ξ‖ ≤ 4 → χ ξ = 0) := by
  obtain ⟨χ, hχ, hc, hz, hone, hband⟩ := OAI.Analysis.Fourier.BochnerRiesz.exists_annular_cutoff
    (n := n) (a := 4) (b := 8) (c := 32) (d := 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨χ, hχ, hc, hz, ?_, ?_⟩
  · intro ξ hξ
    have h := tsupport_smoothingAnnularCutoff_subset n (subset_closure hξ)
    exact hone ξ h.1 h.2
  · intro ξ hξ
    by_contra hn
    exact (not_lt_of_ge hξ) (hband ξ hn).1

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_DyadicEstimates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

theorem frequencyHalfWave_annularProject {n : ℕ} {φ χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (heq : ∀ ξ, φ ξ ≠ 0 → χ ξ = 1) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) (x : Space n) :
    frequencyHalfWave φ h t (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) x =
      frequencyHalfWave φ h t f x := by
  unfold frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hχ hc hh f]
  by_cases hz : φ (h • ξ) = 0
  · simp only [hz, mul_zero, zero_mul]
  · rw [heq (h • ξ) hz, one_mul]

/-- Sobolev input weights turn an all-p annular bound into a geometrically
summable bound, with exactly the positive loss requested by the source. -/
theorem smoothing_dyadic_sobolev_estimate {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    (ε : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (D * (smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A)) *
        eLpNorm (besselPotential (s+ε) f) p volume := by
  obtain ⟨χ,hχ,hc,hzero,heq,hsmall⟩ := exists_smoothing_enlarged_cutoff n
  obtain ⟨B,hB,hb⟩ := OAI.Analysis.Fourier.BesselPotential.annularProject_inverse_bessel_bound hχ hc hzero (s+ε)
  refine ⟨C*B, mul_nonneg hC hB, ?_⟩
  intro j f
  let h := smoothingDyadicScale j
  have hh : 0 < h := smoothingDyadicScale_pos j
  have hone : h ≤ 1 := smoothingDyadicScale_le_one j
  have hL : 0 < 1+Real.log (1/h) := smoothingDyadicLog_pos j
  have hF := hfreq h hh hone (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f)
  simp only [frequencyHalfWave_annularProject hχ hc heq hh f] at hF
  have hI := hb h hh hone f p hp hpt
  have hnon : 0 ≤ C * h^(-s) * (1+Real.log (1/h))^A := by positivity
  have hpow : h^(-s) * h^(s+ε) = h^ε := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  calc
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) * eLpNorm
        (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume := hF
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) *
        (ENNReal.ofReal (B*h^(s+ε)) * eLpNorm (besselPotential (s+ε) f) p volume) :=
      mul_le_mul' le_rfl hI
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hnon]
      congr 2
      change C*h^(-s)*(1+Real.log (1/h))^A*(B*h^(s+ε)) =
        C*B*(h^ε*(1+Real.log (1/h))^A)
      calc
        _ = C*B*(h^(-s)*h^(s+ε))*(1+Real.log (1/h))^A := by ring
        _ = _ := by rw [hpow]; ring

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Globalization
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

/-- The source's positive-loss summation step, retaining the exact Bessel
potential on the right and proving both integrability statements. -/
theorem localSmoothing_sobolev_of_frequency_bounds {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    {ε : ℝ} (hε : 0 < ε) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hlow : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) ≤ ENNReal.ofReal C₀ * eLpNorm (besselPotential (s+ε) f) p volume) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (s+ε) f) p volume ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
        ENNReal.ofReal D * eLpNorm (besselPotential (s+ε) f) p volume := by
  obtain ⟨C₁,hC₁,hann⟩ := smoothing_dyadic_sobolev_estimate hp hpt s A hC hfreq ε
  let w : ℕ → ℝ := fun j ↦ smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A
  have hw₀ (j : ℕ) : 0 ≤ w j := mul_nonneg
    (Real.rpow_nonneg (smoothingDyadicScale_pos j).le _)
    (pow_nonneg (smoothingDyadicLog_pos j).le _)
  have hw : Summable w := summable_smoothing_sobolev_weights A hε
  let D : ℝ := C₀ + C₁ * ∑' j, w j
  have hD : 0 ≤ D := add_nonneg hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))
  refine ⟨D+1, by linarith, ?_⟩
  intro f
  have hmem := OAI.Analysis.Fourier.BesselPotential.memLp_besselPotential (s+ε) f p
  obtain ⟨hsol,hbound⟩ := smoothing_bound_of_dyadic_bounds f hp hmem hw₀ hw hC₀ hC₁
    (hlow f) (fun j ↦ hann j f)
  refine ⟨hmem,hsol,hbound.trans ?_⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (show D ≤ D+1 by linarith)) le_rfl

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Density
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate_apply _root_.OAI.Analysis.Fourier.LocalSmoothing.besselPotential_zero _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

/-- A finite (not necessarily uniform) rough operator bound permits the
sharp Schwartz bound to pass to integrable Lp inputs. -/
theorem bound_of_schwartz_dense {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (T : (Space n → ℂ) → Y → ℂ)
    (hadd : ∀ g h, Integrable g → Integrable h → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    (hT : ∀ g : Space n → ℂ, Measurable g → Integrable g → AEStronglyMeasurable (T g) ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A B : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hsharp : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (T g) p ν ≤ A * eLpNorm g p volume)
    (hrough : ∀ g, Measurable g → Integrable g → MemLp g p volume →
      eLpNorm (T g) p ν ≤ B * eLpNorm g p volume)
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (T f) p ν ≤ A * eLpNorm f p volume := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η,hη,herror⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := A + B) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) hε
  obtain ⟨g,hg⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hp hpt hfp hη
  have hnormg : eLpNorm g p volume ≤ eLpNorm f p volume + ENNReal.ofReal η := by
    have hid : (g : Space n → ℂ) = f - (f - (g : Space n → ℂ)) := by ext x; simp
    rw [hid]
    exact (eLpNorm_sub_le hfm.aestronglyMeasurable
      (hfm.sub g.continuous.measurable).aestronglyMeasurable hp).trans (add_le_add le_rfl hg)
  have hid : (fun x => g x + (f - (g : Space n → ℂ)) x) = f := by ext x; simp
  have hsum : T f = fun y => T g y + T (f - (g : Space n → ℂ)) y := by
    funext y
    simpa only [hid] using hadd g (f - (g : Space n → ℂ)) g.integrable (hfi.sub g.integrable) y
  rw [hsum]
  calc
    _ ≤ eLpNorm (T g) p ν + eLpNorm (T (f - (g : Space n → ℂ))) p ν :=
      eLpNorm_add_le (hT _ g.continuous.measurable g.integrable)
        (hT _ (hfm.sub g.continuous.measurable) (hfi.sub g.integrable)) hp
    _ ≤ A * eLpNorm g p volume + B * eLpNorm (f - (g : Space n → ℂ)) p volume :=
      add_le_add (hsharp g) (hrough _ (hfm.sub g.continuous.measurable)
        (hfi.sub g.integrable) (hfp.sub (g.memLp p volume)))
    _ ≤ A * (eLpNorm f p volume + ENNReal.ofReal η) + B * ENNReal.ofReal η := by gcongr
    _ = A * eLpNorm f p volume + (A + B) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl herror

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Exponents
attribute [-simp] _root_.OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder_two
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem criticalExponent_gt_two {n : ℕ} (hn : 2 ≤ n) : 2 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  apply (lt_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr
  nlinarith

theorem smoothingOrder_of_le_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) (hpq : p ≤ OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hmul := (le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hpq
  have hdiv : ((n:ℝ)-1)/2 ≤ n/p := (le_div_iff₀ hp).mpr (by nlinarith)
  exact max_eq_left (sub_nonpos.mpr hdiv)

theorem smoothingOrder_of_ge_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n ≤ p) : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = ((n:ℝ)-1)/2-n/p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans (by norm_num) ((criticalExponent_gt_two hn).trans_le hqp)
  have hmul := (div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hqp
  have hdiv : (n:ℝ)/p ≤ (n-1)/2 := (div_le_iff₀ hp).mpr (by nlinarith)
  exact max_eq_right (sub_nonneg.mpr hdiv)

theorem high_frequency_exponent {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n ≤ p) :
    (-((n:ℝ)-1)/2) * (1-OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n/p) = -OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans (by norm_num) ((criticalExponent_gt_two hn).trans_le hqp)
  rw [smoothingOrder_of_ge_critical hn hqp]
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  have hn0 : (n:ℝ)-1 ≠ 0 := by linarith
  field_simp [hn0, hp.ne']


theorem interpolation_factor_le {C D L h a θ : ℝ} {k : ℕ}
    (hC : 0 < C) (hD : 0 < D) (hL : 1 ≤ L) (hh : 0 < h)
    (_ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (C * L ^ k) ^ θ * (D * h ^ a) ^ (1-θ) ≤
      (C ^ θ * D ^ (1-θ)) * h ^ (a*(1-θ)) * L ^ k := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  rw [Real.mul_rpow hC.le (pow_nonneg hL0 _),
    Real.mul_rpow hD.le (Real.rpow_nonneg hh.le _),
    ← Real.rpow_natCast L k, ← Real.rpow_mul hL0, ← Real.rpow_mul hh.le]
  have hb : L ^ ((k:ℝ)*θ) ≤ L ^ (k:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (mul_le_of_le_one_right (Nat.cast_nonneg k) hθ1)
  calc
    _ = (C^θ * D^(1-θ)) * h^(a*(1-θ)) * L^((k:ℝ)*θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

theorem logarithm_weight_one_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    1 ≤ 1 + Real.log (1/h) := by
  have hi : 1 ≤ 1/h := (le_div_iff₀ hh).mpr (by simpa using h1)
  linarith [Real.log_nonneg hi]

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Restriction_InterpolationHead
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem lintegral_power_Ici {b q : ℝ} (hb : 0 < b) (hq : q < -1) :
    (∫⁻ t : ℝ in Ici b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (-q - 1)) := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  have hi := integrableOn_Ioi_rpow_of_lt hq hb
  calc
    _ = ∫⁻ t : ℝ in Ioi b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ENNReal.ofReal_rpow_of_pos (hb.trans ht)
    _ = ENNReal.ofReal (∫ t : ℝ in Ioi b, t ^ q) :=
      (ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hb.trans ht).le _)).symm
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hq hb]
      congr 1
      rw [show -q - 1 = -(q + 1) by ring, div_neg, neg_div]

end OAI.Analysis.Fourier.Restriction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Restriction_WeakInterpolation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem measurable_tailMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | z.1 < f z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_lt measurable_fst (hf.comp measurable_snd))
  have h := hF.lintegral_prod_right' (ν := μ)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  change _ = ∫⁻ x, {x | t < f x}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_lt measurable_const hf)]

theorem measurable_headMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | f z.2 ≤ z.1}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_le (hf.comp measurable_snd) measurable_fst)
  have h := hF.lintegral_prod_right' (ν := μ)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  change _ = ∫⁻ x, {x | f x ≤ t}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_le hf measurable_const)]

end OAI.Analysis.Fourier.Restriction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Moments
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

/-- Exact weighted tail integral for arbitrary positive endpoint exponent. -/
theorem weighted_tail_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (p - q)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | z.2 < f z.1}.indicator
    (fun z => ENNReal.ofReal (f z.1) ^ q * ENNReal.ofReal z.2 ^ (p - q - 1))
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const q).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - q - 1))).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x,t) ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1) := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const q)]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x,t)) =
      ENNReal.ofReal (1 / (p - q)) * ENNReal.ofReal (f x) ^ p := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
      (fun t => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
      OAI.Analysis.Fourier.SquareFunction.lintegral_power_Ioo (hfn x) (by linarith)]
    have hd : 0 < p - q := sub_pos.mpr hqp
    simp only [show p - q - 1 + 1 = p - q by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_nonneg (hfn x) hd.le,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ q * ENNReal.ofReal (f x) ^ (p - q) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hq.le hd.le]
      congr 1
      ring
    simp only [div_eq_mul_inv,one_mul]
    rw [← mul_assoc,he,mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x,t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x,t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x,t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)

/-- Exact weighted head integral for arbitrary upper endpoint exponent. -/
theorem weighted_head_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (q - p)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | f z.1 ≤ z.2}.indicator
    (fun z => ENNReal.ofReal (f z.1) ^ q * ENNReal.ofReal z.2 ^ (p - q - 1))
  have hq : 0 < q := hp.trans hpq
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const q).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - q - 1))).indicator
      (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have hleft (t : ℝ) : (∫⁻ x, F (x,t) ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1) := by
    change (∫⁻ x, {x | f x ≤ t}.indicator
      (fun x => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const q)]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x,t)) =
      ENNReal.ofReal (1 / (q - p)) * ENNReal.ofReal (f x) ^ p := by
    by_cases hx0 : f x = 0
    · simp [F,Set.indicator_apply,hx0,hp,hq]
    have hx : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx0)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (f x)).indicator
      (fun t => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (by intro t ht; exact hx.trans_le ht),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
      OAI.Analysis.Fourier.Restriction.lintegral_power_Ici hx (by linarith)]
    have hd : 0 < q - p := sub_pos.mpr hpq
    simp only [show p - q - 1 + 1 = p - q by ring,
      show -(p - q - 1) - 1 = q - p by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_pos hx,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ q * ENNReal.ofReal (f x) ^ (p - q) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top]
      congr 1
      ring
    simp only [div_eq_mul_inv,one_mul]
    rw [← mul_assoc,he,mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x,t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x,t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x,t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Weak
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem power_moment_le_of_tail
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) {A : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t ^ q * ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - q))) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp : 0 < p := hq.trans hqp
  have ht : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_tailMoment μ hf q).mul
      (measurable_id.ennreal_ofReal.pow_const (p - q - 1))
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (A * ENNReal.ofReal p) *
        ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
          ENNReal.ofReal t ^ (p - q - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      have he : ENNReal.ofReal t ^ (p - q - 1) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ q := by
        simpa only [show p - 1 - q = p - q - 1 by ring] using
          ENNReal.rpow_sub (p - 1) q (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t ^ q * ∫⁻ x in {x | t < f x},
            ENNReal.ofReal (f x) ^ q ∂μ) * ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
              gcongr; exact hweak t ht0
        _ = _ := by rw [he]; simp only [div_eq_mul_inv] <;> ring
    _ = _ := by
      rw [lintegral_const_mul _ ht,weighted_tail_power μ hf hfn hq hqp]
      have he : ENNReal.ofReal p * ENNReal.ofReal (1 / (p - q)) =
          ENNReal.ofReal (p / (p - q)) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
      rw [← mul_assoc, mul_assoc A,he]

theorem power_moment_le_of_two_tails
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (h₀p : q₀ < p) (hp₁ : p < q₁)
    {A B : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t ^ q₀ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) +
      B / ENNReal.ofReal t ^ q₁ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - q₀)) + B * ENNReal.ofReal (p / (q₁ - p))) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp : 0 < p := hq₀.trans h₀p
  have ht : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
        ENNReal.ofReal t ^ (p - q₀ - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_tailMoment μ hf q₀).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  have hh : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ) *
        ENNReal.ofReal t ^ (p - q₁ - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_headMoment μ hf q₁).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  have hAt : Measurable (fun t : ℝ => (A * ENNReal.ofReal p) *
      ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
        ENNReal.ofReal t ^ (p - q₀ - 1))) := measurable_const.mul ht
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (A * ENNReal.ofReal p) * ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
          ENNReal.ofReal t ^ (p - q₀ - 1)) +
        (B * ENNReal.ofReal p) * ((∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ) *
          ENNReal.ofReal t ^ (p - q₁ - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      have he (q : ℝ) : ENNReal.ofReal t ^ (p - q - 1) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ q := by
        simpa only [show p - 1 - q = p - q - 1 by ring] using
          ENNReal.rpow_sub (p - 1) q (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t ^ q₀ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) +
            B / ENNReal.ofReal t ^ q₁ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ)) *
              ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
          gcongr; exact hweak t ht0
        _ = _ := by rw [he q₀,he q₁]; simp only [div_eq_mul_inv] <;> ring
    _ = _ := by
      rw [lintegral_add_left hAt,lintegral_const_mul _ ht,lintegral_const_mul _ hh,
        weighted_tail_power μ hf hfn hq₀ h₀p,weighted_head_power μ hf hfn hp hp₁]
      have he (q : ℝ) : ENNReal.ofReal p * ENNReal.ofReal (1 / q) =
          ENNReal.ofReal (p / q) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
      simp only [← mul_assoc,add_mul]
      rw [mul_assoc A (ENNReal.ofReal p),he,mul_assoc B (ENNReal.ofReal p),he]

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Restriction_Markov
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem measure_norm_gt_le_moment {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {g : Y → ℂ} (hg : Measurable g)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    ν {y | t < ‖g y‖} ≤ (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) / ENNReal.ofReal t ^ p := by
  have hsubset : {y | t < ‖g y‖} ⊆ {y | ENNReal.ofReal t ^ p ≤ ‖g y‖ₑ ^ p} := by
    intro y hy
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy.le
  exact (measure_mono hsubset).trans (meas_ge_le_lintegral_div
    (hg.enorm.pow_const p).aemeasurable (by positivity)
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))

end OAI.Analysis.Fourier.Restriction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_Restriction_OperatorInterpolation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem eLpNorm_le_of_half_moment
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    {f : X → ℂ} {u : Y → ℂ} (hf : AEStronglyMeasurable f μ) (hu : Measurable u)
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (h : (∫⁻ y, ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν) ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) :
    eLpNorm u (ENNReal.ofReal p) ν ≤
      2 * C ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (‖u y‖ / 2) ^ p) :=
    (hu.norm.div_const 2).ennreal_ofReal.pow_const p
  have H : eLpNorm u (ENNReal.ofReal p) ν ^ p ≤
      ((2 : ℝ≥0∞) ^ p * C) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
      OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf]
    calc
      _ = ∫⁻ y, (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν := by
        apply lintegral_congr
        intro y
        have hx : ENNReal.ofReal ‖u y‖ = ENNReal.ofReal (2 : ℝ) *
            ENNReal.ofReal (‖u y‖ / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        rw [ofReal_norm, ENNReal.ofReal_ofNat] at hx
        rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ y, ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν :=
        lintegral_const_mul _ hm
      _ ≤ (2 : ℝ≥0∞) ^ p * (C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by gcongr
      _ = _ := by ring
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'

end OAI.Analysis.Fourier.Restriction
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Operator
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation


theorem moment_amplitudeHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q ∂μ) =
      ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  congr 1
  funext x
  by_cases hx : t < ‖f x‖ <;> simp [OAI.Analysis.Fourier.Restriction.amplitudeHigh,hx,hq]

theorem moment_amplitudeLow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeLow f t x‖ₑ ^ q ∂μ) =
      ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  congr 1
  funext x
  by_cases hx : ‖f x‖ ≤ t <;> simp [OAI.Analysis.Fourier.Restriction.amplitudeLow,hx,hq]

/-- Strong interpolation between arbitrary finite endpoints, by actual
amplitude truncations. The endpoint constants here are moment constants. -/
theorem operator_two_moment_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (h₀p : q₀ < p) (hp₁ : p < q₁)
    {A B : ℝ≥0∞}
    (h0 : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ → MemLp g (.ofReal q₁) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q₀ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ^ q₀ ∂μ)
    (h1 : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ → MemLp g (.ofReal q₁) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q₁ ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ q₁ ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf0 : MemLp f (.ofReal q₀) μ) (hf1 : MemLp f (.ofReal q₁) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      2 * (A * .ofReal (p / (p - q₀)) + B * .ofReal (p / (q₁ - p))) ^ (1 / p) *
        eLpNorm f (.ofReal p) μ := by
  have hp : 0 < p := hq₀.trans h₀p
  have hq₁ : 0 < q₁ := hp.trans hp₁
  apply OAI.Analysis.Fourier.Restriction.eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf hfi) hp
  have H := power_moment_le_of_two_tails μ ν hf.norm ((hTm f hf hfi).norm.div_const 2)
    (fun x => norm_nonneg _) (fun y => by positivity) hq₀ h₀p hp₁ (A := A) (B := B)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hsH : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
  have hsL : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hmH : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) := hf.indicator hsH
  have hmL : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) := hf.indicator hsL
  have hiH := OAI.Analysis.Fourier.Restriction.integrable_amplitudeHigh hf hfi t
  have hiL := OAI.Analysis.Fourier.Restriction.integrable_amplitudeLow hf hfi t
  have hH := h0 _ hmH hiH (hf0.indicator hsH) (hf1.indicator hsH)
  have hL := h1 _ hmL hiL (hf0.indicator hsL) (hf1.indicator hsL)
  have high : ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} ≤
      A / .ofReal t ^ q₀ * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ₑ ^ q₀ ∂ν) / .ofReal t ^ q₀ :=
        OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmH hiH) hq₀ ht
      _ ≤ (A * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q₀ ∂μ) / .ofReal t ^ q₀ := by gcongr
      _ = _ := by rw [moment_amplitudeHigh μ hf t hq₀]; simp only [div_eq_mul_inv] <;> ring
  have low : ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖} ≤
      B / .ofReal t ^ q₁ * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖ₑ ^ q₁ ∂ν) / .ofReal t ^ q₁ :=
        OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmL hiL) hq₁ ht
      _ ≤ (B * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeLow f t x‖ₑ ^ q₁ ∂μ) / .ofReal t ^ q₁ := by gcongr
      _ = _ := by rw [moment_amplitudeLow μ hf t hq₁]; simp only [div_eq_mul_inv] <;> ring
  calc
    _ ≤ ν ({y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} ∪ {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖}) := by
      apply measure_mono
      intro y hy
      have he := hadd (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) hiH hiL y
      rw [OAI.Analysis.Fourier.Restriction.amplitudeHigh_add_low] at he
      have hn := norm_add_le (T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y) (T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y)
      rw [← he] at hn
      by_contra hc
      have hc' := not_or.mp hc
      have hh : ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ ≤ t := le_of_not_gt hc'.1
      have hl : ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖ ≤ t := le_of_not_gt hc'.2
      change t < ‖T f y‖ / 2 at hy
      linarith
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add high low)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Infinity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation


/-- Interpolation with a normalized infinity endpoint. Its finite endpoint
constant occurs to the exact power needed for the sharp frequency exponent. -/
theorem operator_infinity_moment_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) {A : ℝ≥0∞}
    (hqbound : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ)
    (hinf : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖T g y‖ ≤ t)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (hfq : MemLp f (.ofReal q) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      2 * (A * .ofReal (p / (p - q))) ^ (1 / p) * eLpNorm f (.ofReal p) μ := by
  have hp : 0 < p := hq.trans hqp
  apply OAI.Analysis.Fourier.Restriction.eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf hfi) hp
  have H := power_moment_le_of_tail μ ν hf.norm ((hTm f hf hfi).norm.div_const 2)
    (fun x => norm_nonneg _) (fun y => by positivity) hq hqp (A := A)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hsH : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
  have hsL : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hmH : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) := hf.indicator hsH
  have hmL : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) := hf.indicator hsL
  have hiH := OAI.Analysis.Fourier.Restriction.integrable_amplitudeHigh hf hfi t
  have hiL := OAI.Analysis.Fourier.Restriction.integrable_amplitudeLow hf hfi t
  have hH := hqbound _ hmH hiH (hfq.indicator hsH)
  have hL := hinf _ hmL hiL t ht (fun x => by
    by_cases hx : ‖f x‖ ≤ t
    · simp [OAI.Analysis.Fourier.Restriction.amplitudeLow, hx]
    · simpa [OAI.Analysis.Fourier.Restriction.amplitudeLow, hx] using ht.le)
  calc
    _ ≤ ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} := by
      apply measure_mono_ae
      filter_upwards [hL] with y hlow
      intro hy
      have he := hadd (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) hiH hiL y
      rw [OAI.Analysis.Fourier.Restriction.amplitudeHigh_add_low] at he
      have hn := norm_add_le (T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y) (T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y)
      rw [← he] at hn
      change t < ‖T f y‖ / 2 at hy
      change t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖
      linarith
    _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ₑ ^ q ∂ν) / .ofReal t ^ q :=
      OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmH hiH) hq ht
    _ ≤ (A * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q ∂μ) / .ofReal t ^ q := by gcongr
    _ = _ := by rw [moment_amplitudeHigh μ hf t hq]; simp only [div_eq_mul_inv] <;> ring

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Scale
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation


theorem moment_le_of_norm_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {f : X → ℂ} {g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g) {q : ℝ} (hq : 0 < q) {A : ℝ≥0∞}
    (hb : eLpNorm g (.ofReal q) ν ≤ A * eLpNorm f (.ofReal q) μ) :
    (∫⁻ y, ‖g y‖ₑ ^ q ∂ν) ≤ A ^ q * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  have H := ENNReal.rpow_le_rpow hb hq.le
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hf.aestronglyMeasurable,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hg.aestronglyMeasurable] using H

theorem norm_real_normalized_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (p : ℝ≥0∞) {M : ℝ} (hM : 0 < M)
    {A N : ℝ≥0∞} (hf : eLpNorm f p μ ≤ A * N) :
    eLpNorm (M⁻¹ • f) p μ ≤ (.ofReal M)⁻¹ * A * N := by
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hM.le),
    ENNReal.ofReal_inv_of_pos hM]
  exact (mul_le_mul' le_rfl hf).trans_eq (mul_assoc _ _ _).symm

theorem norm_restore_real_scale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (p : ℝ≥0∞) {M : ℝ} (hM : 0 < M) :
    eLpNorm f p μ = .ofReal M * eLpNorm (M⁻¹ • f) p μ := by
  have he : f = M • (M⁻¹ • f) := by simp [smul_smul, hM.ne']
  conv_lhs => rw [he]
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM.le]

theorem finiteInterpolationConstant_ne_top {q₀ p q₁ : ℝ} (hp : 0 < p) :
    finiteInterpolationConstant q₀ p q₁ ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩))

/-- Two finite strong endpoints with a common bound retain that bound linearly. -/
theorem operator_common_endpoint_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {q₀ p q₁ M : ℝ} (hq₀ : 0 < q₀) (h0p : q₀ < p) (hp1 : p < q₁) (hM : 0 < M)
    (hbound₀ : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ →
      MemLp g (.ofReal q₁) μ → eLpNorm (T g) (.ofReal q₀) ν ≤ .ofReal M * eLpNorm g (.ofReal q₀) μ)
    (hbound₁ : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ →
      MemLp g (.ofReal q₁) μ → eLpNorm (T g) (.ofReal q₁) ν ≤ .ofReal M * eLpNorm g (.ofReal q₁) μ)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf₀ : MemLp f (.ofReal q₀) μ) (hf₁ : MemLp f (.ofReal q₁) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      finiteInterpolationConstant q₀ p q₁ * .ofReal M * eLpNorm f (.ofReal p) μ := by
  let S : (X → ℂ) → Y → ℂ := fun g => M⁻¹ • T g
  have hSm : ∀ g, Measurable g → Integrable g μ → Measurable (S g) :=
    fun g hg hi => (hTm g hg hi).const_smul _
  have hSa : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      S (fun x => g x + h x) y = S g y + S h y := by
    intro g h hg hh y
    change M⁻¹ • T (fun x => g x + h x) y = M⁻¹ • T g y + M⁻¹ • T h y
    rw [hadd g h hg hh, smul_add]
  have hn {q : ℝ} {g : X → ℂ}
      (hb : eLpNorm (T g) (.ofReal q) ν ≤ .ofReal M * eLpNorm g (.ofReal q) μ) :
      eLpNorm (S g) (.ofReal q) ν ≤ 1 * eLpNorm g (.ofReal q) μ := by
    exact (norm_real_normalized_le ν (T g) (.ofReal q) hM hb).trans_eq (by
      rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top])
  have H := operator_two_moment_bound μ ν S hSm hSa hq₀ h0p hp1
    (A := 1) (B := 1)
    (fun g hg hi h0 h1 => by
      simpa only [ENNReal.one_rpow] using (moment_le_of_norm_le μ ν hg (hSm g hg hi)
        hq₀ (hn (hbound₀ g hg hi h0 h1))))
    (fun g hg hi h0 h1 => by
      simpa only [ENNReal.one_rpow] using (moment_le_of_norm_le μ ν hg (hSm g hg hi)
        (hq₀.trans (h0p.trans hp1)) (hn (hbound₁ g hg hi h0 h1))))
    hf hfi hf₀ hf₁
  rw [norm_restore_real_scale ν (T f) (.ofReal p) hM]
  have H' := mul_le_mul' (le_refl (.ofReal M)) H
  simpa only [S, one_mul, finiteInterpolationConstant] using H'.trans_eq (by ring_nf)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Product
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation


theorem observation_norm_le_of_slices {n : ℕ} {u : Space n × ℝ → ℂ}
    (hu : Measurable u) {p : ℝ} (hp : 0 < p) {A : ℝ≥0∞}
    (hbound : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (fun x => u (x,t)) (.ofReal p) volume ≤ A) :
    eLpNorm u (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A := by
  have H : (∫⁻ z, ‖u z‖ₑ ^ p ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A ^ p := by
    rw [OAI.Analysis.Fourier.LocalSmoothing.observationMeasure, lintegral_prod_symm' _ (hu.enorm.pow_const p)]
    calc
      _ ≤ ∫⁻ t in Icc (1 : ℝ) 2, A ^ p := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have h := ENNReal.rpow_le_rpow (hbound t ht) hp.le
        have hm : Measurable (fun x : Space n => u (x,t)) :=
          hu.comp (measurable_id.prodMk measurable_const)
        rwa [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hm.aestronglyMeasurable] at h
      _ = _ := by norm_num [Real.volume_Icc]
  have H' := ENNReal.rpow_le_rpow H (show 0 ≤ 1 / p by positivity)
  simpa only [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'

theorem observation_ae_time {n : ℕ} :
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, z.2 ∈ Icc (1 : ℝ) 2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
  exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Assembly
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

attribute [local instance] OAI.Analysis.Fourier.WavePackets.instMeasureSpaceUnitAddCircle_solutions_4
local instance instIsAddHaarMeasureUnitAddCircleVolume_solutions_4_rc58036_1 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureUnitAddCircleVolume_solutions_4_rc58036_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem measurable_frequencyHalfWave_spacetime {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hm : Measurable f) (hf : Integrable f) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) := by
  have he : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      (fun q => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h q.1 (q.2 - Y) * f Y) := by
    funext q
    exact (frequencyHalfWave_eq_integral_kernel hφ hs hh q.1 hf q.2).2
  rw [he]
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f := fun q :
    (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      semiclassicalWaveKernel volume φ h q.1.1 (q.1.2 - q.2) * f q.2)
  apply Measurable.stronglyMeasurable
  exact ((continuous_semiclassicalWaveKernel_spacetime hφ hs h).measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
    (hm.comp measurable_snd)

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Wave
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

open OAI.Analysis.Fourier.WavePackets

theorem continuous_waveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (h t : ℝ) :
    Continuous (waveKernel φ h t) := by
  have hc : Continuous (fun z : ℝ × Space n => OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h z.1 z.2) :=
    OAI.Analysis.Fourier.WavePackets.continuous_semiclassicalWaveKernel_spacetime (E := Space n) (μ := volume) hφ hs h
  have ht : Continuous (fun x : Space n => (t,x)) := continuous_const.prodMk continuous_id
  simpa only [waveKernel, Function.comp_def] using!
    (hc.comp ht).const_mul ((((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹)

theorem frequencyHalfWave_eq_convolveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) {f : Space n → ℂ} (hf : Integrable f) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f = OAI.Analysis.Fourier.SquareFunction.convolveKernel (waveKernel φ h t) f := by
  funext x
  rw [(OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).2]
  unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel waveKernel
  simp_rw [smul_eq_mul, ← mul_assoc, mul_comm (f _) (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹,
    mul_assoc, mul_comm (f _) (OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel _ _ _ _ _)]
  rw [integral_const_mul]

theorem frequencyHalfWave_add {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t (fun y => f y + g y) x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f x + OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t g x := by
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t (f + g) x = _
  rw [(OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t (hf.add hg) x).2,
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).2,
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hg x).2]
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).1
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hg x).1, mul_add]

theorem measurable_frequencyWave {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) :
    Measurable (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) := by
  have H : Measurable (fun z : ℝ × Space n => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.1 f z.2) :=
    OAI.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime (n := n) hφ hs hh hf hi
  simpa only [Function.comp_def, Prod.swap] using
    H.comp (show Measurable (Prod.swap : Space n × ℝ → ℝ × Space n) from measurable_swap)

theorem halfWave_annularProject {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (OAI.Analysis.Fourier.BochnerRiesz.annularProject φ h f) = OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hφ hs hh]
  exact (mul_assoc _ _ _).symm

theorem frequencyWave_two {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2
        (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2
        (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal A * eLpNorm f 2 volume := by
  obtain ⟨A,hA,hbound⟩ := OAI.Analysis.Fourier.BochnerRiesz.annularProject_uniform_bound hφ hs
  refine ⟨A,hA,?_⟩
  intro h hh f
  have he : (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) =
      fun z => OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (OAI.Analysis.Fourier.BochnerRiesz.annularProject φ h f) z.1 := by
    funext z
    exact congrFun (halfWave_annularProject hφ hs hh f z.2).symm z.1
  rw [he]
  refine ⟨OAI.Analysis.Fourier.LocalSmoothing.memLp_halfWaveIntegral_spacetime_two _, ?_⟩
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral_spacetime_eLpNorm_two]
  exact hbound h hh f 2 (by norm_num) (by norm_num)

theorem frequencyWave_slice_young {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) (t : ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f) p volume ≤
      eLpNorm (waveKernel φ h t) 1 volume * eLpNorm f p volume := by
  rw [frequencyHalfWave_eq_convolveKernel hφ hs hh t hi]
  exact OAI.Analysis.Fourier.SquareFunction.eLpNorm_convolveKernel_le (continuous_waveKernel hφ hs h t) hf hp hpt

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularGrid
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set
open scoped ContDiff

theorem contDiff_angularGridBump : ContDiff ℝ ∞ angularGridBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

theorem angularGridBump_eq_zero {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) :
    angularGridBump x = 0 := by
  rcases hx with hx | hx
  · simp only [angularGridBump,
      Real.smoothTransition.zero_of_nonpos (show x + 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith), sub_self]
  · simp only [angularGridBump,
      Real.smoothTransition.one_of_one_le (show 1 ≤ x + 1 by linarith),
      Real.smoothTransition.one_of_one_le hx, sub_self]

theorem angularGridBump_ne_zero {x : ℝ} (hx : angularGridBump x ≠ 0) :
    |x| < 1 := by
  by_contra hn
  have hn := le_of_not_gt hn
  exact hx (angularGridBump_eq_zero (by
    rcases le_abs.mp hn with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)))

theorem sum_angularGridBump_range (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range N, angularGridBump (x - j) =
      Real.smoothTransition (x + 1) - Real.smoothTransition (x - N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, angularGridBump]
    have he : x - (↑(N + 1) : ℝ) + 1 = x - N := by push_cast <;> ring
    rw [he]
    ring

/-- The finite interval of translates already sums to one throughout
`[-M,M]`. -/
theorem sum_angularGridBump_fin (M : ℕ) {x : ℝ} (hx : |x| ≤ M) :
    ∑ j : Fin (2 * M + 1), angularGridBump (x - ((j : ℕ) - (M : ℝ))) = 1 := by
  have he (j : ℕ) : x - (j - (M : ℝ)) = (x + M) - j := by ring
  simp_rw [he]
  rw [← Finset.sum_range (fun j : ℕ => angularGridBump (x + M - j)),
    sum_angularGridBump_range]
  have hlo : 1 ≤ x + M + 1 := by have := (abs_le.mp hx).1; linarith
  have hhi : x + M - (↑(2 * M + 1) : ℝ) + 1 ≤ 0 := by
    have := (abs_le.mp hx).2
    push_cast
    linarith
  rw [Real.smoothTransition.one_of_one_le hlo, Real.smoothTransition.zero_of_nonpos hhi]
  norm_num

theorem contDiff_angularGridProduct (d : ℕ) :
    ContDiff ℝ ∞ (angularGridProduct (d := d)) := by
  apply contDiff_prod
  intro i _
  exact contDiff_angularGridBump.comp (contDiff_apply ℝ ℝ i)

theorem angularGridProduct_ne_zero {d : ℕ} {x : Fin d → ℝ}
    (hx : angularGridProduct x ≠ 0) (i : Fin d) : |x i| < 1 := by
  apply angularGridBump_ne_zero
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)

theorem sum_angularGridProduct (d M : ℕ) {x : Fin d → ℝ}
    (hx : ∀ i, |x i| ≤ M) :
    ∑ k : Fin d → Fin (2 * M + 1),
      angularGridProduct (fun i => x i - ((k i : ℕ) - (M : ℝ))) = 1 := by
  unfold angularGridProduct
  dsimp only
  rw [← Fintype.prod_sum (fun i (j : Fin (2 * M + 1)) =>
    angularGridBump (x i - ((j : ℕ) - (M : ℝ))))]
  simp_rw [sum_angularGridBump_fin M (hx _)]
  simp

/-- A grid in a fixed `d`-dimensional chart has the sharp `γ⁻ᵈ`
cardinality, including the endpoint and rounding costs. -/
theorem angularGrid_card_bound (d : ℕ) {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (Fintype.card (Fin d → Fin (2 * angularGridSize R γ + 1)) : ℝ) ≤
      ((2 * R + 3) / γ) ^ d := by
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hb : (2 * angularGridSize R γ + 1 : ℝ) ≤ (2 * R + 3) / γ := by
    apply (le_div_iff₀ hγ).mpr
    have hm := (mul_le_mul_of_nonneg_right hM hγ.le)
    rw [add_mul, div_mul_cancel₀ _ hγ.ne'] at hm
    nlinarith
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) hb d

theorem angularGridCenter_bound {d : ℕ} {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
    |angularGridCenter R γ k i| ≤ R + 1 := by
  have hk : (k i : ℕ) ≤ 2 * angularGridSize R γ := Nat.le_of_lt_succ (k i).isLt
  have hk' : ((k i : ℕ) : ℝ) ≤ 2 * (angularGridSize R γ : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ ((k i : ℕ) : ℝ) := by positivity
  have hd : |((k i : ℕ) : ℝ) - angularGridSize R γ| ≤ angularGridSize R γ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hm := mul_le_mul_of_nonneg_left hM hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at hm
  dsimp [angularGridCenter]
  rw [abs_mul, abs_of_pos hγ]
  exact (mul_le_mul_of_nonneg_left hd hγ.le).trans (by linarith)

theorem sum_scaled_angularGridProduct {d : ℕ} {R γ : ℝ} (hγ : 0 < γ)
    {x : Fin d → ℝ} (hx : ∀ i, |x i| ≤ R) :
    ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularGridProduct (fun i => (x i - angularGridCenter R γ k i) / γ) = 1 := by
  have he (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
      (x i - angularGridCenter R γ k i) / γ =
        x i / γ - ((k i : ℕ) - (angularGridSize R γ : ℝ)) := by
    dsimp [angularGridCenter]
    field_simp
  simp_rw [he]
  apply sum_angularGridProduct
  intro i
  rw [abs_div, abs_of_pos hγ]
  exact (div_le_div_of_nonneg_right (hx i) hγ.le).trans (Nat.le_ceil _)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_LinearKernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

theorem det_adjoint_real {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)) : LinearMap.det A.adjoint = LinearMap.det A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  simp

/-- Exact change of variables for the Fourier kernel under an arbitrary
invertible linear frequency transformation, including anisotropic ones. -/
theorem fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (φ ∘ A) x = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      𝓕⁻ φ (A.symm.toLinearEquiv.toLinearMap.adjoint x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g := fun ξ : EuclideanSpace ℝ (Fin n) =>
    Real.fourierChar ⟪A.symm ξ, x⟫ • φ ξ
  have hchange := A.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  change (∫ ξ, g ξ ∂Measure.map A volume) = ∫ ξ, g (A ξ) at hchange
  have hd : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hchange
  calc
    _ = ∫ ξ, g (A ξ) := by simp [g]
    _ = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • ∫ ξ, g ξ := hchange.symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [g]
      rw [LinearMap.adjoint_inner_right]
      rfl

/-- Jacobian-normalized spatial changes of variables preserve kernel L1
norms. The transpose determinant is what cancels the frequency Jacobian. -/
theorem eLpNorm_normalized_linear_kernel {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K) :
    eLpNorm (fun x => |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      K (A.symm.toLinearEquiv.toLinearMap.adjoint x)) 1 volume = eLpNorm K 1 volume := by
  let B := A.symm.toLinearEquiv.toLinearMap.adjoint
  let d := LinearMap.det A.toLinearEquiv.toLinearMap
  have hd : d ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hB : LinearMap.det B = d⁻¹ := by
    rw [det_adjoint_real]
    exact A.toLinearEquiv.det_coe_symm
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map B volume = ENNReal.ofReal |d| • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hB]; exact inv_ne_zero hd), hB, inv_inv]
  have hKB : Measurable (fun x => K (B x)) := hK.comp hBm
  change eLpNorm (|d⁻¹| • (fun x => K (B x))) 1 volume = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (abs_nonneg _),
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_one_eq_lintegral_enorm]
  rw [← lintegral_map hK.enorm hBm, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [hd]

/-- In particular, rotating and anisotropically rescaling a multiplier
does not change the L1 norm of its inverse-Fourier kernel. -/
theorem eLpNorm_fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Measurable (𝓕⁻ φ)) :
    eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have he := funext (fourierInv_comp_linearEquiv A φ)
  rw [he]
  exact eLpNorm_normalized_linear_kernel A hφ

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_UniformSectorKernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.LocalSmoothing.besselPotential_zero _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_succ _root_.OAI.Analysis.Fourier.WavePackets.angularChartRescale_zero _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff RealInnerProductSpace

theorem fourierInv_eq_normalized_angularInverse {n : ℕ} (φ : Space n → ℂ) (x : Space n) :
    𝓕⁻ φ x = ((2 * Real.pi) ^ n) • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ ((2 * Real.pi) • x) := by
  rw [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, smul_smul, mul_inv_cancel₀ (pow_ne_zero n (by positivity)), one_smul,
    Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul, Complex.ofReal_mul]
  rw [real_inner_comm ξ x]
  congr 2
  ring

/-- The two Fourier conventions have the same inverse-kernel L1 norm. -/
theorem eLpNorm_fourierInv_eq_angularInverse {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) : eLpNorm (𝓕⁻ φ) 1 volume = eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  let h : ℝ := (2 * Real.pi)⁻¹
  have hh : 0 < h := by dsimp [h] <;> positivity
  have he : 𝓕⁻ φ = fun x => (h ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) := by
    funext x
    rw [fourierInv_eq_normalized_angularInverse]
    simp only [h, inv_pow, inv_inv]
  rw [he]
  exact OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_normalized_dilate_one _
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).measurable hh

/-- Compact smooth families of fixed-support rescaled symbols retain a
uniform L1 kernel bound after *arbitrary* invertible linear distortions.
No condition number or Jacobian bound on the distortion is needed. -/
theorem uniform_linearly_rescaled_inverse_kernel_bound {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ A : Space n ≃L[ℝ] Space n,
      eLpNorm (𝓕⁻ (fun ξ => a (q, A ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq A
  let φ : Space n → ℂ := fun ξ => a (q, ξ)
  have hcont : ContDiff ℝ ∞ φ := ha.comp (contDiff_const.prodMk contDiff_id)
  have hcompact : HasCompactSupport φ := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a (continuous_const.prodMk continuous_id) hξ)).2
  have hφint : Integrable φ := hcont.continuous.integrable_of_hasCompactSupport hcompact
  have hmeas : Measurable (𝓕⁻ φ) := by
    have he : ((𝓕⁻ (hcompact.toSchwartzMap hcont) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
        𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
    rw [← he]
    exact (𝓕⁻ (hcompact.toSchwartzMap hcont)).continuous.measurable
  change eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume ≤ ENNReal.ofReal C
  rw [eLpNorm_fourierInv_comp_linearEquiv A φ hmeas, eLpNorm_fourierInv_eq_angularInverse hφint]
  exact (hc q hq).2

end OAI.Analysis.Fourier.WavePackets
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularRescaling
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.LocalSmoothing.besselPotential_zero _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform

theorem contDiff_angularChartRescale (d : ℕ) :
    ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
      angularChartRescale q.1.1 q.1.2 q.2) := by
  have heval (j : Fin (d + 1)) : ContDiff ℝ ∞ (fun ξ : Space (d + 1) => ξ j) := by
    fun_prop
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [angularChartRescale_zero, Function.comp_def] using
      ((heval 0).comp contDiff_snd :
        ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) => q.2 0))
  · simp only [angularChartRescale_succ]
    exact (contDiff_fst.fst.mul ((heval j.succ).comp contDiff_snd)).add
      (((contDiff_apply ℝ ℝ j).comp contDiff_fst.snd).mul
        ((heval 0).comp contDiff_snd))

theorem contDiff_angularChartFamily {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ContDiff ℝ ∞ (angularChartFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.2 0 = 0
  · have hnot : angularChartRescale q.1.1 q.1.2 q.2 ∉ tsupport b := by
      intro hm
      have := hs _ hm
      simp only [angularChartRescale_zero, hq] at this
      linarith
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (Fin d → ℝ)) × Space (d + 1) => (0 : ℂ)) q).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (contDiff_angularChartRescale d).continuous.continuousAt] with p hp
    change b (angularChartRescale p.1.1 p.1.2 p.2) = 0 at hp
    simp only [angularChartFamily, hp, zero_mul]
  · apply (hb.comp (contDiff_angularChartRescale d)).contDiffAt.mul
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    apply (contDiff_angularGridProduct d).contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro i
    have hi : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 i.succ) q := by fun_prop
    have h0 : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 0) q := by fun_prop
    exact hi.div h0 hq

/-- All rescaled chart symbols have one common compact support, even
when the shear and scale parameters range over all real values. -/
theorem angularChartFamily_common_support {d : ℕ} {b : Space (d + 1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (angularChartFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) := by
  have hc : IsClosed (WithLp.toLp 2 ''
      Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) :=
    (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ))).isClosed
  apply closure_minimal _ (isClosed_univ.prod hc)
  rintro ⟨q, ξ⟩ hξ
  have hb : b (angularChartRescale q.1 q.2 ξ) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hg : angularGridProduct (fun i => ξ i.succ / ξ 0) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hslab : ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by simpa using hs _ (subset_tsupport b hb)
  have h0 : |ξ 0| ≤ B := hslab.2
  refine ⟨Set.mem_univ _, ξ.ofLp, ?_, by simp⟩
  have hall (i : Fin (d + 1)) : |ξ i| ≤ B := by
    refine Fin.cases h0 (fun j => ?_) i
    have hratio := (angularGridProduct_ne_zero hg j).le
    rw [abs_div] at hratio
    have habs : 0 < |ξ 0| := abs_pos.mpr hslab.1
    exact ((div_le_iff₀ habs).mp hratio).trans (by simpa using h0)
  exact ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩

theorem angularChartSymbol_eq_rescaled {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    angularChartSymbol b γ c = fun ξ =>
      angularChartFamily b ((γ, c), (angularChartLinearEquiv γ hγ c).symm ξ) := by
  funext ξ
  let A := angularChartLinearEquiv γ hγ c
  have hA : angularChartRescale γ c (A.symm ξ) = ξ := A.apply_symm_apply ξ
  change b ξ * _ = b (angularChartRescale γ c (A.symm ξ)) * _
  rw [hA]
  by_cases hξ : ξ 0 = 0
  · simp [hb0 ξ hξ]
  · congr 2
    congr 1
    funext i
    change (ξ i.succ / ξ 0 - c i) / γ =
      (γ⁻¹ * ξ i.succ + (-γ⁻¹ * c i) * ξ 0) / ξ 0
    field_simp
    ring

/-- Uniform inverse-kernel bounds for the actual translated projective
grid pieces. The centers need only stay in a fixed coordinate box. -/
theorem uniform_angularChartSymbol_kernel {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) →
      MeasureTheory.eLpNorm (𝓕⁻ (angularChartSymbol b γ c)) 1 MeasureTheory.volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    refine ⟨ne_of_gt (ha.trans_le (hs ξ hξ)), ?_⟩
    have hcoord : |ξ 0| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    exact hcoord.trans (hbound ξ hξ)
  let K : Set (ℝ × (Fin d → ℝ)) := Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R)
  let S : Set (Space (d + 1)) :=
    WithLp.toLp 2 '' Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC, hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS
    (contDiff_angularChartFamily hb ha hs) (angularChartFamily_common_support hslab)
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγ1 c hcR
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have hh := hs ξ (subset_tsupport b hn)
    rw [hξ] at hh
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ.ne' c]
  apply hkernel (γ, c)
  exact ⟨⟨hγ.le, hγ1⟩, ⟨fun i => (abs_le.mp (hcR i)).1, fun i => (abs_le.mp (hcR i)).2⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularChart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.LocalSmoothing.besselPotential_zero _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform

theorem tsupport_angularChartSymbol_subset {d : ℕ}
    (b : Space (d + 1) → ℂ) (γ : ℝ) (c : Fin d → ℝ) :
    tsupport (angularChartSymbol b γ c) ⊆ tsupport b := by
  apply closure_minimal _ (isClosed_tsupport b)
  intro ξ hξ
  apply subset_tsupport b
  intro hz
  exact hξ (by simp [angularChartSymbol, hz])

theorem contDiff_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    ContDiff ℝ ∞ (angularChartSymbol b γ c) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have h := hs ξ (subset_tsupport b hn)
    rw [hξ] at h
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ c]
  exact (contDiff_angularChartFamily hb ha hs).comp
    (contDiff_const.prodMk (angularChartLinearEquiv γ hγ c).symm.contDiff)

theorem angularChartSymbol_narrow {d : ℕ} {b : Space (d + 1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : 0 < γ) (c : Fin d → ℝ) {ξ : Space (d + 1)}
    (hξ : ξ ∈ tsupport (angularChartSymbol b γ c)) (i : Fin d) :
    |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0 := by
  have hclosed : IsClosed {η : Space (d + 1) | |η i.succ - c i * η 0| ≤ γ * η 0} := by
    apply isClosed_le <;> fun_prop
  apply closure_minimal ?_ hclosed hξ
  intro η hη
  have hb : b η ≠ 0 := by intro hz; exact hη (by simp [angularChartSymbol, hz])
  have h0 : 0 < η 0 := ha.trans_le (hs η (subset_tsupport b hb))
  have hg : angularGridProduct (fun j => (η j.succ / η 0 - c j) / γ) ≠ 0 := by
    intro hz
    exact hη (by simp [angularChartSymbol, hz])
  have hi := (angularGridProduct_ne_zero hg i).le
  rw [abs_div, abs_of_pos hγ] at hi
  have hi' : |η i.succ / η 0 - c i| ≤ γ := by
    simpa only [one_mul] using (div_le_iff₀ hγ).mp hi
  have he : η i.succ - c i * η 0 = (η i.succ / η 0 - c i) * η 0 := by
    field_simp
  change |η i.succ - c i * η 0| ≤ γ * η 0
  rw [he, abs_mul, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right hi' h0.le

theorem sum_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    {R γ : ℝ} (hγ : 0 < γ)
    (hR : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R) :
    (fun ξ => ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularChartSymbol b γ (angularGridCenter R γ k) ξ) = b := by
  funext ξ
  by_cases hb : b ξ = 0
  · simp [angularChartSymbol, hb]
  · have hp := sum_scaled_angularGridProduct hγ (hR ξ (subset_tsupport b hb))
    simp only [angularChartSymbol, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [hp]
    simp

/-- A fixed positive projective chart admits the sharp finite grid
decomposition, with uniform inverse-kernel norms and explicit sector
width. No family of multiplier bounds is assumed. -/
theorem angular_chart_partition {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      let I := Fin d → Fin (2 * angularGridSize R γ + 1)
      let φ := fun k : I => angularChartSymbol b γ (angularGridCenter R γ k)
      (Fintype.card I : ℝ) ≤ ((2 * R + 3) / γ) ^ d ∧
      (fun ξ => ∑ k : I, φ k ξ) = b ∧
      ∀ k : I, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧
        tsupport (φ k) ⊆ tsupport b ∧
        MeasureTheory.eLpNorm (𝓕⁻ (φ k)) 1 MeasureTheory.volume ≤ ENNReal.ofReal C ∧
        ∀ ξ ∈ tsupport (φ k), ∀ i : Fin d,
          |ξ i.succ - angularGridCenter R γ k i * ξ 0| ≤ γ * ξ 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let R := B / a
  have hR : 0 ≤ R := div_nonneg hB.le ha.le
  have hratio : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R := by
    intro ξ hξ i
    have h0 : 0 < ξ 0 := ha.trans_le (hs ξ hξ)
    have hi : |ξ i.succ| ≤ B := by
      have hh : |ξ i.succ| ≤ ‖ξ‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i.succ
      exact hh.trans (hbound ξ hξ)
    rw [abs_div, abs_of_pos h0]
    exact div_le_div₀ hB.le hi ha (hs ξ hξ)
  obtain ⟨C, hC, hk⟩ := uniform_angularChartSymbol_kernel hb hc ha hs (R + 1)
  refine ⟨R, C, hR, hC, ?_⟩
  intro γ hγ hγ1
  dsimp only
  refine ⟨angularGrid_card_bound d hR hγ hγ1, sum_angularChartSymbol hγ hratio, ?_⟩
  intro k
  refine ⟨contDiff_angularChartSymbol hb ha hs hγ.ne' _, ?_,
    tsupport_angularChartSymbol_subset _ _ _, ?_, ?_⟩
  · exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset _ _ _)
  · exact hk γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k)
  · exact fun ξ hξ i => angularChartSymbol_narrow ha hs hγ _ hξ i

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularAtlas
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.LocalSmoothing.besselPotential_zero _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_succ _root_.OAI.Analysis.Fourier.WavePackets.capTransverse_zero _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set
open scoped ContDiff Manifold

theorem exists_positive_axis_rotation {d : ℕ} {ξ : Space (d + 1)} (hξ : ξ ≠ 0) :
    ∃ R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1), 0 < R ξ 0 := by
  let e : Space (d + 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖ξ‖ = ‖‖ξ‖ • e‖ := by simp [norm_smul, he]
  let R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
    Submodule.reflection (ℝ ∙ (ξ - ‖ξ‖ • e))ᗮ
  have hR : R ξ = ‖ξ‖ • e := Submodule.reflection_sub hn
  refine ⟨R, ?_⟩
  rw [hR]
  simpa [e] using norm_pos_iff.mpr hξ

theorem compact_positive_axis_lower_bound {d : ℕ} {b : Space (d + 1) → ℂ}
    (hc : HasCompactSupport b) (hp : ∀ ξ ∈ tsupport b, 0 < ξ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ ξ ∈ tsupport b, a ≤ ξ 0 := by
  by_cases hne : (tsupport b).Nonempty
  · have he : ContinuousOn (fun ξ : Space (d + 1) => ξ 0) (tsupport b) := by
      fun_prop
    obtain ⟨ξ, hξ, hmin⟩ := hc.exists_isMinOn hne he
    exact ⟨ξ 0, hp ξ hξ, hmin⟩
  · exact ⟨1, by norm_num, fun ξ hξ => False.elim (hne ⟨ξ, hξ⟩)⟩

/-- Any compact annular symbol has a fixed finite smooth atlas of
positive projective charts. Each chart comes with a genuine positive
lower bound for its longitudinal coordinate. -/
theorem finite_angular_atlas {d : ℕ} {φ : Space (d + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ s : Finset (Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)),
      ∃ b : s → Space (d + 1) → ℂ, ∃ a : s → ℝ,
      (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        0 < a i ∧ (∀ ξ ∈ tsupport (b i), a i ≤ ξ 0) ∧
        tsupport (fun ξ => b i (i.val ξ)) ⊆ tsupport φ) ∧
      (fun ξ => ∑ i : s, b i (i.val ξ)) = φ := by
  classical
  let U := fun R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) =>
    {ξ : Space (d + 1) | 0 < R ξ 0}
  have hU : ∀ R, IsOpen (U R) := by
    intro R
    apply isOpen_lt continuous_const
    fun_prop
  have hcover : tsupport φ ⊆ ⋃ R, U R := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by intro he; subst ξ; exact hz hξ
    obtain ⟨R, hR⟩ := exists_positive_axis_rotation hξ0
    exact mem_iUnion.mpr ⟨R, hR⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hU hcover
  have hcover' : tsupport φ ⊆ ⋃ i : s, U i.val := by
    intro ξ hξ
    obtain ⟨R, hR⟩ := mem_iUnion.mp (hs hξ)
    obtain ⟨hRs, hξR⟩ := mem_iUnion.mp hR
    exact mem_iUnion.mpr ⟨⟨R, hRs⟩, hξR⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Space (d + 1))) (isClosed_tsupport φ) (fun i : s => U i.val)
      (fun i => hU i.val) hcover'
  let g : s → Space (d + 1) → ℂ := fun i ξ => (ρ i ξ : ℂ) * φ ξ
  have hg (i : s) : ContDiff ℝ ∞ (g i) := by
    have hr : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact (Complex.ofRealCLM.contDiff.comp hr).mul hφ
  have hgc (i : s) : HasCompactSupport (g i) := hc.mul_left
  have hgφ (i : s) : tsupport (g i) ⊆ tsupport φ := tsupport_mul_subset_right
  have hgU (i : s) : tsupport (g i) ⊆ U i.val := by
    apply Set.Subset.trans ?_ (hρ i)
    apply closure_minimal _ (isClosed_tsupport (ρ i))
    intro ξ hξ
    apply subset_tsupport (ρ i)
    intro he
    exact hξ (by simp [g, he])
  let b : s → Space (d + 1) → ℂ := fun i ξ => g i (i.val.symm ξ)
  have hbc (i : s) : HasCompactSupport (b i) :=
    (hgc i).comp_homeomorph i.val.symm.toHomeomorph
  have hbp (i : s) : ∀ ξ ∈ tsupport (b i), 0 < ξ 0 := by
    intro ξ hξ
    have hgξ : i.val.symm ξ ∈ tsupport (g i) :=
      tsupport_comp_subset_preimage (g i) i.val.symm.continuous hξ
    have ht := hgU i hgξ
    change 0 < i.val (i.val.symm ξ) 0 at ht
    simpa using ht
  choose a ha hamin using fun i => compact_positive_axis_lower_bound (hbc i) (hbp i)
  refine ⟨s, b, a, ?_, ?_⟩
  · intro i
    refine ⟨(hg i).comp i.val.symm.contDiff, hbc i, ha i, hamin i, ?_⟩
    have he : (fun ξ => b i (i.val ξ)) = g i := by
      funext ξ
      simp [b]
    rw [he]
    exact hgφ i
  · funext ξ
    change (∑ i : s, (ρ i (i.val.symm (i.val ξ)) : ℂ) *
      φ (i.val.symm (i.val ξ))) = φ ξ
    simp only [LinearIsometryEquiv.symm_apply_apply, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    · have hsum := ρ.sum_eq_one (subset_tsupport φ hξ)
      rw [finsum_eq_sum_of_fintype] at hsum
      rw [hsum]
      simp

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_AngularCompact
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform

theorem eLpNorm_fourierInv_comp_smooth {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (R : Space n ≃L[ℝ] Space n) :
    eLpNorm (𝓕⁻ (φ ∘ R)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  apply eLpNorm_fourierInv_comp_linearEquiv R φ
  have he : ((𝓕⁻ (hc.toSchwartzMap hφ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  exact (𝓕⁻ (hc.toSchwartzMap hφ)).continuous.measurable

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_CapPhase
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.LocalSmoothing.besselPotential_zero _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

theorem capAxis_ne_zero {d : ℕ} (c : Fin d → ℝ) : capAxis c ≠ 0 := by
  intro h
  have := congrArg (fun z : Space (d+1) => z 0) h
  simp at this

theorem angularChartRescale_eq_axis {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) :
    angularChartRescale γ c ξ = (ξ 0) • capAxis c + γ • capTransverse ξ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [angularChartRescale_succ,PiLp.add_apply,PiLp.smul_apply,
      capAxis_succ,capTransverse_succ,smul_eq_mul]
    ring

private theorem quadratic_remainder_identity (N r q b γ : ℝ)
    (hD : N+r ≠ 0) (hsq : N^2 = r^2+2*γ*r*q+γ^2*b) :
    N-r-γ*q = γ^2*(b/(N+r)-q*(2*r*q+γ*b)/(N+r)^2) := by
  field_simp
  linear_combination (N+r-γ*q)*hsq

theorem norm_angularChartRescale_expansion {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d+1)) :
    ‖angularChartRescale γ c ξ‖^2 = ((ξ 0)*‖capAxis c‖)^2 +
      2*γ*((ξ 0)*‖capAxis c‖)*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖) +
      γ^2*‖capTransverse ξ‖^2 := by
  rw [angularChartRescale_eq_axis, norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,real_inner_smul_left,real_inner_smul_right,
    mul_pow,sq_abs]
  have hc : ‖capAxis c‖ ≠ 0 := norm_ne_zero_iff.mpr (capAxis_ne_zero c)
  field_simp


/-- The exact quadratic cancellation used in the √h cap argument. -/
theorem capPhaseRemainder_identity {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d+1)) (hξ : 0 < ξ 0) :
    ‖angularChartRescale γ c ξ‖-capLinearPhase γ c ξ = γ^2*capPhaseRemainder γ c ξ := by
  have hr : 0 < (ξ 0)*‖capAxis c‖ := mul_pos hξ (norm_pos_iff.mpr (capAxis_ne_zero c))
  have hD : ‖angularChartRescale γ c ξ‖+(ξ 0)*‖capAxis c‖ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hr)
  simpa only [capLinearPhase,capPhaseRemainder,sub_add_eq_sub_sub] using
    quadratic_remainder_identity _ _ _ _ γ hD (norm_angularChartRescale_expansion γ c ξ)

theorem contDiff_capAxis (d : ℕ) : ContDiff ℝ ∞ (@capAxis d) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin d → ℝ => (1 : ℝ)))
  · simpa using (contDiff_apply ℝ ℝ j : ContDiff ℝ ∞ (fun c : Fin d → ℝ => c j))

theorem contDiff_capTransverse (d : ℕ) : ContDiff ℝ ∞ (@capTransverse d) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (d+1) => (0 : ℝ)))
  · simpa using (show ContDiff ℝ ∞ (fun ξ : Space (d+1) => ξ j.succ) by fun_prop)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_CapSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology

theorem contDiffAt_capPhaseRemainder {d : ℕ}
    (p : (ℝ × (Fin d → ℝ)) × Space (d+1)) (hp : 0 < p.2 0) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) =>
      capPhaseRemainder q.1.1 q.1.2 q.2) p := by
  have haxis : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => capAxis q.1.2) :=
    (contDiff_capAxis d).comp contDiff_fst.snd
  have haxisnorm := haxis.contDiffAt.norm ℝ (capAxis_ne_zero p.1.2)
  have hzero : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => q.2 0) := by
    fun_prop
  have htrans := (contDiff_capTransverse d).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => q.2))
  have htranssq := htrans.norm_sq ℝ
  have hq := (haxis.contDiffAt.inner ℝ htrans.contDiffAt).div haxisnorm
    (norm_ne_zero_iff.mpr (capAxis_ne_zero p.1.2))
  have hneq : angularChartRescale p.1.1 p.1.2 p.2 ≠ 0 := by
    intro he
    have := congrArg (fun z : Space (d+1) => z 0) he
    simpa only [angularChartRescale_zero,PiLp.zero_apply] using hp.ne' this
  have hN := (contDiff_angularChartRescale d).contDiffAt.norm ℝ hneq
  have hr := hzero.contDiffAt.mul haxisnorm
  have hD := hN.add hr
  have hD0 : ‖angularChartRescale p.1.1 p.1.2 p.2‖+p.2 0*‖capAxis p.1.2‖ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _)
      (mul_pos hp (norm_pos_iff.mpr (capAxis_ne_zero p.1.2))))
  unfold capPhaseRemainder
  exact (htranssq.contDiffAt.div hD hD0).sub
    ((hq.mul (((contDiffAt_const.mul hr).mul hq).add
      (contDiffAt_fst.fst.mul htranssq.contDiffAt))).div (hD.pow 2) (pow_ne_zero 2 hD0))

theorem contDiff_capWaveFamily {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) : ContDiff ℝ ∞ (capWaveFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have harg : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) =>
      (q.1.2,q.2)) := contDiff_fst.snd.prodMk contDiff_snd
  by_cases hp : 0 < p.2 0
  · have hphase := (contDiffAt_capPhaseRemainder (p.1.2,p.2) hp).comp p harg.contDiffAt
    apply ((contDiff_angularChartFamily hb ha hs).comp harg).contDiffAt.mul
    exact (contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_fst.fst.mul hphase))).cexp
  · have hnot : angularChartRescale p.1.2.1 p.1.2.2 p.2 ∉ tsupport b := by
      intro hx
      have := hs _ hx
      rw [angularChartRescale_zero] at this
      exact hp (ha.trans_le this)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      ((contDiff_angularChartRescale d).comp harg).continuous.continuousAt
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    change b (angularChartRescale q.1.2.1 q.1.2.2 q.2) = 0 at hq
    simp only [capWaveFamily,angularChartFamily,hq,zero_mul]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_Modulation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.LocalSmoothing.besselPotential_zero _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff FourierTransform RealInnerProductSpace

theorem angularInverse_modulate {n : ℕ} (φ : Space n → ℂ) (v x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (x-v) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [inner_sub_left,Complex.ofReal_sub]
  ring

theorem eLpNorm_angularInverse_modulate {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) (v : Space n) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) =
      fun x => OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (x-v) := funext (angularInverse_modulate φ v)
  rw [he]
  exact eLpNorm_comp_measurePreserving
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).aestronglyMeasurable
    (measurePreserving_sub_right volume v)

theorem eLpNorm_fourierInv_modulate {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) (v : Space n) :
    eLpNorm (𝓕⁻ (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have hm : Integrable (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) := by
    apply hφ.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    filter_upwards [] with ξ
    simp [Complex.norm_exp]
  rw [eLpNorm_fourierInv_eq_angularInverse hm,eLpNorm_fourierInv_eq_angularInverse hφ]
  exact eLpNorm_angularInverse_modulate hφ v

theorem eLpNorm_fourierInv_cap_modulate {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : Integrable φ) (t γ : ℝ) (c : Fin d → ℝ) :
    eLpNorm (𝓕⁻ (fun ξ => Complex.exp (-Complex.I*(t*capLinearPhase γ c ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  let v := (toDual ℝ (Space (d+1))).symm (t • capLinearPhaseCLM γ c)
  have hv (ξ : Space (d+1)) : inner ℝ v ξ = t*capLinearPhase γ c ξ := toDual_symm_apply
  simpa only [hv] using eLpNorm_fourierInv_modulate hφ v

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_CapKernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.BochnerRiesz.schwartzConj_apply _root_.OAI.Analysis.Fourier.LocalSmoothing.besselPotential_zero _root_.OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

theorem capWaveFamily_common_support {d : ℕ} {b : Space (d+1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (capWaveFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d+1) => -B) (fun _ => B)) := by
  intro p hp
  have hx : p ∈ tsupport (fun q : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) =>
      angularChartFamily b (q.1.2,q.2)) := tsupport_mul_subset_left hp
  have hpre := tsupport_comp_subset_preimage (angularChartFamily b)
    (continuous_fst.snd.prodMk continuous_snd) hx
  exact ⟨trivial,(angularChartFamily_common_support hs hpre).2⟩

theorem waveAmplitude_chart_rescale {d : ℕ} {b : Space (d+1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) (T : ℝ) :
    (waveAmplitude (angularChartSymbol b γ c) (γ^2) T ∘ angularChartLinearEquiv γ hγ c) =
      fun ξ => Complex.exp (-Complex.I*((T/γ^2)*capLinearPhase γ c ξ : ℝ))*
        capWaveFamily b ((T,γ,c),ξ) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hh
    have := hs ξ (subset_tsupport b hh)
    rw [hξ] at this
    linarith
  funext ξ
  have hsym : angularChartSymbol b γ c (angularChartLinearEquiv γ hγ c ξ) =
      angularChartFamily b ((γ,c),ξ) := by
    rw [angularChartSymbol_eq_rescaled hb0 hγ]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp only [Function.comp_apply,waveAmplitude,hsym,capWaveFamily]
  by_cases hbξ : b (angularChartRescale γ c ξ) = 0
  · simp [angularChartFamily,hbξ]
  · have hξ : 0 < ξ 0 := by
      have hx := hs (angularChartRescale γ c ξ) (subset_tsupport b hbξ)
      simpa only [angularChartRescale_zero] using ha.trans_le hx
    have hphase : (T/γ^2)*‖angularChartRescale γ c ξ‖ =
        (T/γ^2)*capLinearPhase γ c ξ + T*capPhaseRemainder γ c ξ := by
      have he := capPhaseRemainder_identity γ c ξ hξ
      field_simp
      linear_combination T*he
    change Complex.exp (-Complex.I*((T/γ^2)*‖angularChartRescale γ c ξ‖ : ℝ))*_ = _
    rw [hphase,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring

/-- Each √h projective cap has uniformly bounded half-wave kernel L¹
norm after removing its true linear phase. -/
theorem uniform_wave_angularChart_kernel {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude (angularChartSymbol b γ c) (γ^2) T)) 1 volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B,hB,hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    exact ⟨ne_of_gt (ha.trans_le (hs ξ hξ)),
      (show |ξ 0| ≤ ‖ξ‖ from PiLp.norm_apply_le ξ 0).trans (hbound ξ hξ)⟩
  let K : Set (ℝ × (ℝ × (Fin d → ℝ))) := Icc 1 2 ×ˢ (Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R))
  let S : Set (Space (d+1)) := WithLp.toLp 2 '' Icc (fun _ : Fin (d+1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hsupp := capWaveFamily_common_support hslab
  have hfamily := contDiff_capWaveFamily hb ha hs
  obtain ⟨C,hC,hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS hfamily hsupp
  refine ⟨C,hC,?_⟩
  intro γ hγ hγ1 c hcR T hT
  let A := angularChartLinearEquiv γ hγ.ne' c
  let f : Space (d+1) → ℂ := fun ξ => capWaveFamily b ((T,γ,c),ξ)
  have hf : ContDiff ℝ ∞ f := hfamily.comp (contDiff_const.prodMk contDiff_id)
  have hfc : HasCompactSupport f := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hsupp (tsupport_comp_subset_preimage (capWaveFamily b)
      (continuous_const.prodMk continuous_id) hξ)).2
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hbγ := contDiff_angularChartSymbol hb ha hs hγ.ne' c
  have hcγ := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset b γ c)
  have hzγ : (0 : Space (d+1)) ∉ tsupport (angularChartSymbol b γ c) := by
    intro h
    have := hs 0 (tsupport_angularChartSymbol_subset b γ c h)
    simp only [PiLp.zero_apply] at this
    linarith
  rw [← eLpNorm_fourierInv_comp_smooth (contDiff_waveAmplitude hbγ hzγ (γ^2) T)
    (hasCompactSupport_waveAmplitude hcγ (γ^2) T) A,
    waveAmplitude_chart_rescale ha hs hγ.ne' c T,
    eLpNorm_fourierInv_cap_modulate hfi]
  simpa only [ContinuousLinearEquiv.refl_apply] using hkernel (T,γ,c)
    ⟨hT,⟨hγ.le,hγ1⟩,⟨fun i => (abs_le.mp (hcR i)).1,fun i => (abs_le.mp (hcR i)).2⟩⟩
    (ContinuousLinearEquiv.refl ℝ (Space (d+1)))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_ChartSum
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

theorem fourierInv_sum_eLpNorm_le {n : ℕ} {I : Type*} [Fintype I]
    (f : I → Space n → ℂ) (hf : ∀ i, Integrable (f i)) :
    eLpNorm (𝓕⁻ (fun ξ => ∑ i, f i ξ)) 1 volume ≤
      ∑ i, eLpNorm (𝓕⁻ (f i)) 1 volume := by
  classical
  have he := OAI.Analysis.Fourier.BochnerRiesz.fourierInv_finset_sum Finset.univ f (fun i _ => hf i)
  rw [he]
  simpa only [Finset.sum_apply, Finset.sum_fn] using
    (eLpNorm_sum_le (p := (1 : ℝ≥0∞)) (μ := volume) (f := fun i => 𝓕⁻ (f i))
      (s := Finset.univ)
      (hfs := fun i _ => OAI.Analysis.Fourier.BochnerRiesz.aesm_fourierInv_ff (hf i)) le_rfl)

theorem waveAmplitude_integrable {n : ℕ} {b : Space n → ℂ}
    (hb : Continuous b) (hc : HasCompactSupport b) (h T : ℝ) :
    Integrable (waveAmplitude b h T) := by
  apply Continuous.integrable_of_hasCompactSupport _ (hasCompactSupport_waveAmplitude hc h T)
  unfold waveAmplitude
  fun_prop

/-- Summing the projective grid costs exactly the number of caps, whose
growth has the sphere dimension d rather than the ambient dimension d+1. -/
theorem uniform_wave_positive_chart_kernel {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude b (γ^2) T)) 1 volume ≤ ENNReal.ofReal (C*(γ⁻¹)^d) := by
  classical
  obtain ⟨R,C₀,hR,hC₀,hpart⟩ := angular_chart_partition hb hc ha hs
  obtain ⟨C,hC,hkernel⟩ := uniform_wave_angularChart_kernel hb hc ha hs (R+1)
  refine ⟨(2*R+3)^d*C,mul_nonneg (pow_nonneg (by linarith) d) hC,?_⟩
  intro γ hγ hγ1 T hT
  let I := Fin d → Fin (2*angularGridSize R γ+1)
  let f : I → Space (d+1) → ℂ := fun k =>
    waveAmplitude (angularChartSymbol b γ (angularGridCenter R γ k)) (γ^2) T
  have hd := hpart γ hγ hγ1
  have hfi : ∀ k, Integrable (f k) := fun k =>
    waveAmplitude_integrable (hd.2.2 k).1.continuous (hd.2.2 k).2.1 (γ^2) T
  have he : waveAmplitude b (γ^2) T = fun ξ => ∑ k, f k ξ := by
    funext ξ
    simp only [f,waveAmplitude,← Finset.mul_sum]
    rw [congrFun hd.2.1 ξ]
  rw [he]
  calc
    _ ≤ ∑ k : I, eLpNorm (𝓕⁻ (f k)) 1 volume := fourierInv_sum_eLpNorm_le f hfi
    _ ≤ ∑ _k : I, ENNReal.ofReal C := Finset.sum_le_sum (fun k _ =>
      hkernel γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k) T hT)
    _ = ENNReal.ofReal ((Fintype.card I : ℝ)*C) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp
    _ ≤ ENNReal.ofReal (((2*R+3)/γ)^d*C) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd.1 hC)
    _ = ENNReal.ofReal (((2*R+3)^d*C)*(γ⁻¹)^d) := by
      congr 1
      rw [div_eq_mul_inv,mul_pow]
      ring

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_AnnularKernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

/-- Sharp L¹ half-wave kernel growth on any smooth compact annulus.
The finite atlas and all shrinking-cap estimates are constructed. -/
theorem uniform_wave_annular_kernel_sqrt {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude φ (γ^2) T)) 1 volume ≤ ENNReal.ofReal (C*(γ⁻¹)^d) := by
  classical
  obtain ⟨s,b,a,hb,hsum⟩ := finite_angular_atlas hφ hc hz
  choose C hC hkernel using fun i : s =>
    uniform_wave_positive_chart_kernel (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2.1
  have hCsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨1+∑ i,C i,by linarith,?_⟩
  intro γ hγ hγ1 T hT
  let f : s → Space (d+1) → ℂ := fun i ξ => waveAmplitude (b i) (γ^2) T (i.val ξ)
  have hfi (i : s) : Integrable (f i) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (contDiff_waveAmplitude (hb i).1 (by
        intro h
        have := (hb i).2.2.2.1 0 h
        simp only [PiLp.zero_apply] at this
        linarith [(hb i).2.2.1]) (γ^2) T).continuous.comp i.val.continuous
    · exact (hasCompactSupport_waveAmplitude (hb i).2.1 (γ^2) T).comp_homeomorph i.val.toHomeomorph
  have he : waveAmplitude φ (γ^2) T = fun ξ => ∑ i, f i ξ := by
    funext ξ
    simp only [f,waveAmplitude,LinearIsometryEquiv.norm_map,← Finset.mul_sum]
    rw [congrFun hsum ξ]
  have hbound (i : s) : eLpNorm (𝓕⁻ (f i)) 1 volume ≤ ENNReal.ofReal (C i*(γ⁻¹)^d) := by
    have hzi : (0 : Space (d+1)) ∉ tsupport (b i) := by
      intro h
      have := (hb i).2.2.2.1 0 h
      simp only [PiLp.zero_apply] at this
      linarith [(hb i).2.2.1]
    change eLpNorm (𝓕⁻ (waveAmplitude (b i) (γ^2) T ∘ i.val)) 1 volume ≤ _
    have hcomp := eLpNorm_fourierInv_comp_smooth
      (contDiff_waveAmplitude (hb i).1 hzi (γ^2) T)
      (hasCompactSupport_waveAmplitude (hb i).2.1 (γ^2) T) i.val.toContinuousLinearEquiv
    simpa only using! hcomp.trans_le (hkernel i γ hγ hγ1 T hT)
  rw [he]
  calc
    _ ≤ ∑ i, eLpNorm (𝓕⁻ (f i)) 1 volume := fourierInv_sum_eLpNorm_le f hfi
    _ ≤ ∑ i, ENNReal.ofReal (C i*(γ⁻¹)^d) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = ENNReal.ofReal ((∑ i,C i)*(γ⁻¹)^d) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hC i) (by positivity)),
        Finset.sum_mul]
    _ ≤ ENNReal.ofReal ((1+∑ i,C i)*(γ⁻¹)^d) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem inv_sqrt_pow_eq_rpow {h : ℝ} (hh : 0 < h) (d : ℕ) :
    ((Real.sqrt h)⁻¹)^d = h^(-(d : ℝ)/2) := by
  rw [← Real.rpow_natCast,Real.inv_rpow (Real.sqrt_nonneg h),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hh.le,← Real.rpow_neg hh.le]
  congr 1
  ring

theorem uniform_wave_annular_kernel {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude φ h T)) 1 volume ≤ ENNReal.ofReal (C*h^(-(d : ℝ)/2)) := by
  obtain ⟨C,hC,hkernel⟩ := uniform_wave_annular_kernel_sqrt hφ hc hz
  refine ⟨C,hC,?_⟩
  intro h hh hh1 T hT
  have hsq1 : Real.sqrt h ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hh1
  have H := hkernel (Real.sqrt h) (Real.sqrt_pos.2 hh) hsq1 T hT
  simpa only [Real.sq_sqrt hh.le,inv_sqrt_pow_eq_rpow hh d] using H

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_NormalizedKernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal RealInnerProductSpace

/-- Exact identification of the kernel with the normalization used in
the actual half-wave convolution formula. -/
theorem normalized_semiclassicalWaveKernel_eq_angularInverse {n : ℕ}
    (φ : Space n → ℂ) {h : ℝ} (hh : 0 < h) (T : ℝ) (x : Space n) :
    (((2*Real.pi : ℝ) : ℂ)^n)⁻¹*semiclassicalWaveKernel volume φ h T x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => waveAmplitude φ h T (h • ξ)) x := by
  rw [← scaled_wave_integral φ hh T x]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hphase : (T/h)*(h*‖ξ‖) = T*‖ξ‖ := by field_simp
  simp only [waveAmplitude,norm_smul,Real.norm_eq_abs,abs_of_pos hh,hphase]
  rw [← mul_assoc,← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 2
  push_cast
  ring

theorem eLpNorm_normalized_semiclassicalWaveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    eLpNorm (fun x => (((2*Real.pi : ℝ) : ℂ)^n)⁻¹*semiclassicalWaveKernel volume φ h T x)
      1 volume = eLpNorm (𝓕⁻ (waveAmplitude φ h T)) 1 volume := by
  have he := funext (normalized_semiclassicalWaveKernel_eq_angularInverse φ hh T)
  rw [he,OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one (waveAmplitude_integrable hφ hc h T) hh,
    eLpNorm_fourierInv_eq_angularInverse (waveAmplitude_integrable hφ hc h T)]

/-- Uniform sharp L¹ bound for the actual normalized half-wave kernel.
It applies to arbitrary L¹ or bounded inputs through Young's inequality. -/
theorem uniform_semiclassicalWaveKernel_L1 {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (fun x => (((2*Real.pi : ℝ) : ℂ)^(d+1))⁻¹*
        semiclassicalWaveKernel volume φ h T x) 1 volume ≤ ENNReal.ofReal (C*h^(-(d : ℝ)/2)) := by
  obtain ⟨C,hC,hbound⟩ := uniform_wave_annular_kernel hφ hc hz
  exact ⟨C,hC,fun h hh hh1 T hT =>
    (eLpNorm_normalized_semiclassicalWaveKernel hφ.continuous hc hh T).trans_le
      (hbound h hh hh1 T hT)⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Young
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem norm_convolveKernel_le {n : ℕ} {K f : Space n → ℂ}
    (hK : Continuous K) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hKN : eLpNorm K 1 volume ≤ .ofReal B) (hf : ∀ x, ‖f x‖ ≤ M) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x‖ ≤ B * M := by
  have H : ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x‖ₑ ≤ .ofReal (B * M) := by
    rw [OAI.Analysis.Fourier.SquareFunction.convolveKernel_commuted]
    calc
      _ ≤ ∫⁻ y, ‖f (x-y) • K y‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, .ofReal M * ‖K y‖ₑ := by
        apply lintegral_mono
        intro y
        dsimp only
        rw [enorm_smul]
        exact mul_le_mul' (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hf (x-y))) le_rfl
      _ = .ofReal M * eLpNorm K 1 volume := by
        rw [lintegral_const_mul _ hK.enorm.measurable,
          eLpNorm_one_eq_lintegral_enorm]
      _ ≤ .ofReal M * .ofReal B := mul_le_mul' le_rfl hKN
      _ = _ := by rw [← ENNReal.ofReal_mul hM, mul_comm]
  rw [← ofReal_norm] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hM)).mp H

theorem frequencyWave_spacetime_young {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) {p : ℝ} (hp : 1 ≤ p) {A : ℝ≥0∞}
    (hK : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ A) :
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm f (.ofReal p) volume := by
  apply observation_norm_le_of_slices (measurable_frequencyWave hφ hs hh hf hi) (by linarith)
  intro t ht
  exact (frequencyWave_slice_young hφ hs hh hf hi t (by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top).trans (mul_le_mul' (hK t ht) le_rfl)

theorem frequencyWave_ae_bounded {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hi : Integrable f) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hK : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ .ofReal B)
    (hf : ∀ x, ‖f x‖ ≤ M) :
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤ B * M := by
  filter_upwards [observation_ae_time (n := n)] with z hz
  rw [frequencyHalfWave_eq_convolveKernel hφ hs hh z.2 hi]
  exact norm_convolveKernel_le (continuous_waveKernel hφ hs h z.2) hM hB (hK z.2 hz) hf z.1

theorem uniform_waveKernel_L1 {n : ℕ} (hn : 0 < n) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel φ h t) 1 volume ≤ .ofReal (C * h ^ (-((n:ℝ)-1)/2)) := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hb⟩ := OAI.Analysis.Fourier.WavePackets.uniform_semiclassicalWaveKernel_L1 hφ hs hz
    refine ⟨C,hC,?_⟩
    intro h hh h1 t ht
    simpa only [waveKernel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using! hb h hh h1 t ht

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Endpoints
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem frequencyWave_schwartz_bound_extends {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {p : ℝ} (hp : 1 ≤ p) {A K : ℝ≥0∞} (hA : A ≠ ⊤) (hK : K ≠ ⊤)
    (hkernel : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ K)
    (hsharp : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm g (.ofReal p) volume)
    {f : Space n → ℂ} (hf : Measurable f) (hi : Integrable f) (hfp : MemLp f (.ofReal p) volume) :
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm f (.ofReal p) volume := by
  apply bound_of_schwartz_dense (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    (fun g hg hi => ((OAI.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime
      hφ hs hh hg hi).comp measurable_swap).aestronglyMeasurable)
    (by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top hA hK hsharp
    (fun g hg hi _ => frequencyWave_spacetime_young hφ hs hh hg hi hp hkernel) hf hi hfp

theorem frequency_endpoints_of_logarithmicRefinement (hlog : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    Nonempty (FrequencyEndpoints n φ) := by
  obtain ⟨A,hA,h2⟩ := frequencyWave_two hφ hs
  obtain ⟨B,hB,hc⟩ := hlog n hn φ hφ hs hz
  obtain ⟨K,hK,hk⟩ := uniform_waveKernel_L1 (by omega : 0 < n) hφ hs hz
  refine ⟨⟨A,B,K,hA,hB,hK,?_,?_,?_⟩⟩
  · intro h hh h1 f hf hi hp
    have H := frequencyWave_schwartz_bound_extends hφ.continuous hs hh
      (p := 2) (by norm_num) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (hk h hh h1) (fun g => by simpa using (h2 h hh g).2) hf hi (by simpa using hp)
    simpa using H
  · intro h hh h1 f hf hi hp
    exact frequencyWave_schwartz_bound_extends hφ.continuous hs hh
      (by linarith [criticalExponent_gt_two hn]) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (hk h hh h1) (fun g => (hc h hh h1 g).2) hf hi hp
  · intro h hh h1 f hf hi M hM hb
    exact frequencyWave_ae_bounded hφ.continuous hs hh hi hM.le
      (mul_nonneg hK.le (Real.rpow_nonneg hh.le _)) (hk h hh h1) hb

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_High
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem infinityInterpolationConstant_ne_top {q p : ℝ} (hp : 0 < p) :
    infinityInterpolationConstant q p ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) ENNReal.ofReal_ne_top)

/-- Strong finite/infinity interpolation, with the exact powers of both
endpoint bounds. -/
theorem operator_finite_infinity_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {q p A B : ℝ} (hq : 0 < q) (hqp : q < p) (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      eLpNorm (T g) (.ofReal q) ν ≤ .ofReal A * eLpNorm g (.ofReal q) μ)
    (hinf : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖T g y‖ ≤ B * t)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (hfq : MemLp f (.ofReal q) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤ infinityInterpolationConstant q p *
      .ofReal (A ^ (q / p) * B ^ (1 - q / p)) * eLpNorm f (.ofReal p) μ := by
  let S : (X → ℂ) → Y → ℂ := fun g => B⁻¹ • T g
  have hSm : ∀ g, Measurable g → Integrable g μ → Measurable (S g) :=
    fun g hg hi => (hTm g hg hi).const_smul _
  have hSa : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      S (fun x => g x + h x) y = S g y + S h y := by
    intro g h hg hh y
    change B⁻¹ • T (fun x => g x + h x) y = B⁻¹ • T g y + B⁻¹ • T h y
    rw [hadd g h hg hh, smul_add]
  have hSb : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      (∫⁻ y, ‖S g y‖ₑ ^ q ∂ν) ≤ (.ofReal (B⁻¹ * A)) ^ q * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    intro g hg hi hqg
    apply moment_le_of_norm_le μ ν hg (hSm g hg hi) hq
    have H := norm_real_normalized_le ν (T g) (.ofReal q) hB (hbound g hg hi hqg)
    simpa only [S, ENNReal.ofReal_mul (inv_nonneg.mpr hB.le),
      ENNReal.ofReal_inv_of_pos hB] using H
  have hSi : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖S g y‖ ≤ t := by
    intro g hg hi t ht hb
    filter_upwards [hinf g hg hi t ht hb] with y hy
    change ‖B⁻¹ • T g y‖ ≤ t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
    calc
      _ ≤ B⁻¹ * (B * t) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hB.le)
      _ = t := by field_simp
  have H := operator_infinity_moment_bound μ ν S hSm hSa hq hqp hSb hSi hf hfi hfq
  rw [norm_restore_real_scale ν (T f) (.ofReal p) hB]
  refine (mul_le_mul' (le_refl (.ofReal B)) H).trans_eq ?_
  have hp : 0 < p := hq.trans hqp
  have hc : B * (B⁻¹ * A) ^ (q / p) = A ^ (q / p) * B ^ (1 - q / p) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hB.le) hA.le, Real.inv_rpow hB.le,
      Real.rpow_sub hB]
    simp only [Real.rpow_one]
    ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity),
    ← ENNReal.rpow_mul]
  rw [show q * (1 / p) = q / p by ring]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr hB.le) hA.le)
    (div_nonneg hq.le hp.le)]
  unfold infinityInterpolationConstant
  rw [show .ofReal B * (2 * (.ofReal ((B⁻¹ * A) ^ (q / p)) *
      (.ofReal (p / (p - q))) ^ (1 / p)) * eLpNorm f (.ofReal p) μ) =
      (2 * (.ofReal (p / (p - q))) ^ (1 / p)) *
        (.ofReal B * .ofReal ((B⁻¹ * A) ^ (q / p))) * eLpNorm f (.ofReal p) μ by ring]
  rw [← ENNReal.ofReal_mul hB.le, hc]

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Bounds
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem finite_constant_majorant {A : ℝ≥0∞} (hA : A ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ A ≤ .ofReal C := by
  refine ⟨A.toReal+1,by positivity,?_⟩
  calc
    A = .ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem frequency_bound_below_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (E : FrequencyEndpoints n φ)
    {p : ℝ} (hp : 2 < p) (hpq : p < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  obtain ⟨D,hD,hKD⟩ := finite_constant_majorant
    (finiteInterpolationConstant_ne_top (q₀ := 2) (q₁ := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) (by linarith : 0 < p))
  refine ⟨D*(E.twoConstant+E.criticalConstant),mul_pos hD (add_pos E.two_pos E.critical_pos),?_⟩
  intro h hh h1 f
  let L := 1+Real.log (1/h)
  have hL : 1 ≤ L := logarithm_weight_one_le hh h1
  have hpow : 1 ≤ L ^ (2*n+5) := one_le_pow₀ hL
  have hpw : 0 < L ^ (2*n+5) := lt_of_lt_of_le zero_lt_one hpow
  let M := (E.twoConstant+E.criticalConstant)*L^(2*n+5)
  have hM : 0 < M := mul_pos (add_pos E.two_pos E.critical_pos) hpw
  have h2M : E.twoConstant ≤ M := by
    calc
      _ ≤ E.twoConstant+E.criticalConstant := le_add_of_nonneg_right E.critical_pos.le
      _ ≤ M := le_mul_of_one_le_right (add_pos E.two_pos E.critical_pos).le hpow
  have hcM : E.criticalConstant*L^(2*n+5) ≤ M :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left E.two_pos.le) hpw.le
  have H := operator_common_endpoint_bound volume (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => measurable_frequencyWave hφ hs hh hg hi)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    (by norm_num : (0:ℝ)<2) hp hpq hM
    (fun g hg hi h2 _ => by
      have H2 := E.two h hh h1 g hg hi (by simpa using h2)
      exact (by simpa using H2 : eLpNorm (fun z : Space n × ℝ => frequencyHalfWave φ h z.2 g z.1)
        (.ofReal 2) (observationMeasure n) ≤ .ofReal E.twoConstant * eLpNorm g (.ofReal 2) volume).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal h2M) le_rfl))
    (fun g hg hi _ hq => (E.critical h hh h1 g hg hi hq).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hcM) le_rfl))
    f.continuous.measurable f.integrable (f.memLp _ volume) (f.memLp _ volume)
  have hcoef : finiteInterpolationConstant 2 p (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) * .ofReal M ≤
      .ofReal (D*(E.twoConstant+E.criticalConstant)*L^(2*n+5)) := by
    calc
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal M := mul_le_mul' hKD le_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le]; congr 1; dsimp [M] <;> ring
  have H' := H.trans (mul_le_mul' hcoef le_rfl)
  simpa only [smoothingOrder_of_le_critical hn (by linarith) hpq.le,
    neg_zero, Real.rpow_zero, mul_one, L] using H'

theorem frequency_bound_above_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (E : FrequencyEndpoints n φ)
    {p : ℝ} (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  have hq : 0 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := lt_trans (by norm_num) (criticalExponent_gt_two hn)
  have hp : 0 < p := hq.trans hqp
  let θ := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n/p
  have ht : 0 ≤ θ := div_nonneg hq.le hp.le
  have ht1 : θ ≤ 1 := (div_le_one hp).mpr hqp.le
  obtain ⟨D,hD,hKD⟩ := finite_constant_majorant (infinityInterpolationConstant_ne_top (q := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) hp)
  let C := D * (E.criticalConstant^θ * E.infinityConstant^(1-θ))
  have hC : 0 < C := mul_pos hD (mul_pos (Real.rpow_pos_of_pos E.critical_pos _)
    (Real.rpow_pos_of_pos E.infinity_pos _))
  refine ⟨C,hC,?_⟩
  intro h hh h1 f
  let L := 1+Real.log (1/h)
  have hL : 1 ≤ L := logarithm_weight_one_le hh h1
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have H := operator_finite_infinity_bound volume (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => measurable_frequencyWave hφ hs hh hg hi)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    hq hqp (mul_pos E.critical_pos (pow_pos hLp _))
    (mul_pos E.infinity_pos (Real.rpow_pos_of_pos hh _))
    (fun g hg hi hqg => E.critical h hh h1 g hg hi hqg)
    (fun g hg hi M hM hb => E.infinity h hh h1 g hg hi M hM hb)
    f.continuous.measurable f.integrable (f.memLp _ volume)
  have hb := interpolation_factor_le (a := -((n:ℝ)-1)/2) (k := 2*n+5)
    E.critical_pos E.infinity_pos hL hh ht ht1
  rw [high_frequency_exponent hn hqp.le] at hb
  have hc : infinityInterpolationConstant (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) p *
      .ofReal ((E.criticalConstant*L^(2*n+5))^θ *
        (E.infinityConstant*h^(-((n:ℝ)-1)/2))^(1-θ)) ≤
      .ofReal (C*h^(-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p)*L^(2*n+5)) := by
    calc
      _ ≤ .ofReal D * .ofReal ((E.criticalConstant^θ*E.infinityConstant^(1-θ))*
          h^(-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p)*L^(2*n+5)) := mul_le_mul' hKD (ENNReal.ofReal_le_ofReal hb)
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le]; congr 1; dsimp [C] <;> ring
  exact H.trans (mul_le_mul' hc le_rfl)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_Basic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

/-- The critical logarithmic estimate implies the sharp frequency-localized
bound at every finite p ≥ 2. All endpoint and interpolation inputs are proved. -/
theorem frequency_bound_of_logarithmicRefinement (hlog : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  obtain ⟨E⟩ := frequency_endpoints_of_logarithmicRefinement hlog hn hφ hs hz
  have Hb : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
    rcases eq_or_lt_of_le hp with rfl | hp
    · refine ⟨E.twoConstant,E.two_pos,?_⟩
      intro h hh h1 f
      have H := E.two h hh h1 f f.continuous.measurable f.integrable (f.memLp _ volume)
      have hweight : 1 ≤ (1+Real.log (1/h))^(2*n+5) := one_le_pow₀ (logarithm_weight_one_le hh h1)
      have hc : E.twoConstant ≤ E.twoConstant*(1+Real.log (1/h))^(2*n+5) :=
        le_mul_of_one_le_right E.two_pos.le hweight
      simpa only [ENNReal.ofReal_ofNat,OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder_two,neg_zero,Real.rpow_zero,mul_one] using
        H.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl)
    · rcases lt_trichotomy p (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) with hpq | rfl | hqp
      · exact frequency_bound_below_critical hn hφ.continuous hs E hp hpq
      · refine ⟨E.criticalConstant,E.critical_pos,?_⟩
        intro h hh h1 f
        simpa only [smoothingOrder_of_le_critical hn (by linarith [criticalExponent_gt_two hn]) le_rfl,
          neg_zero,Real.rpow_zero,mul_one] using
          E.critical h hh h1 f f.continuous.measurable f.integrable (f.memLp _ volume)
      · exact frequency_bound_above_critical hn hφ.continuous hs E hqp
  obtain ⟨C,hC,hb⟩ := Hb
  refine ⟨C,hC,?_⟩
  intro h hh h1 f
  have H := hb h hh h1 f
  refine ⟨⟨((OAI.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime hφ.continuous hs hh
    f.continuous.measurable f.integrable).comp measurable_swap).aestronglyMeasurable, H.trans_lt ?_⟩,H⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_LocalSmoothingLowFrequencyCore
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem contDiff_unweightedCutoff {n : ℕ} {χ : Space n → ℂ} {m : Space n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0) :
    ContDiff ℝ ∞ (unweightedCutoff χ m) := by
  exact (hm.1.inv hne).smul hχ

theorem hasCompactSupport_unweightedCutoff {n : ℕ} {χ : Space n → ℂ} (m : Space n → ℝ)
    (hχ : HasCompactSupport χ) : HasCompactSupport (unweightedCutoff χ m) := by
  simpa only [unweightedCutoff, Pi.smul_apply] using!
    (hχ.smul_left (f := fun ξ : Space n => (m ξ)⁻¹))

theorem frequencyHalfWave_unweight {n : ℕ} (χ : Space n → ℂ) {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (unweightedCutoff χ m) 1 t (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 t f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BesselPotential.angularFourier_angularSchwartzMultiplier hm]
  simp only [one_smul, unweightedCutoff, Complex.real_smul, Complex.ofReal_inv]
  have hc : (m ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne ξ)
  field_simp

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_LocalSmoothingLowFrequencyWeights
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem fixedFrequency_weighted_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {m : Space n → ℝ} (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0)
    (hkernel : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel (unweightedCutoff χ m) 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal C *
          eLpNorm (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) (.ofReal p) volume := by
  have hd := contDiff_unweightedCutoff hχ hm hne
  have hs := hasCompactSupport_unweightedCutoff m hc
  obtain ⟨C,hC,hkernel⟩ := hkernel
  refine ⟨C,hC,?_⟩
  intro f
  have H := frequencyWave_spacetime_young hd.continuous hs (by norm_num : (0:ℝ)<1)
    (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f).continuous.measurable
    (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f).integrable hp hkernel
  simpa only [frequencyHalfWave_unweight χ hm hne f] using H

theorem lowFrequency_bessel_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (σ : ℝ)
    (hkernel : ∀ χ : Space n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
        eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) (.ofReal p) volume := by
  have hm := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (σ/2)
  have hne (ξ : Space n) : (1+‖ξ‖^2)^(σ/2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hχ := OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n
  have hc := OAI.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingLowCutoff n
  obtain ⟨C,hC,hb⟩ := fixedFrequency_weighted_bound_of_kernel hp hχ hc hm hne
    (hkernel _ (contDiff_unweightedCutoff hχ hm hne) (hasCompactSupport_unweightedCutoff _ hc))
  refine ⟨C,hC,?_⟩
  intro f
  have H := hb f
  change _ ≤ .ofReal C * eLpNorm (OAI.Analysis.Fourier.BesselPotential.besselPotentialSchwartz σ f) (.ofReal p) volume at H
  simpa only [OAI.Analysis.Fourier.BesselPotential.besselPotentialSchwartz_eq] using H

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowFamily
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

theorem contDiff_exp_dslope : ContDiff ℝ ∞ (dslope Complex.exp 0) := by
  have H : ContDiff ℂ ∞ (dslope Complex.exp 0) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      obtain ⟨p,hp⟩ := (analyticAt_cexp : AnalyticAt ℂ Complex.exp 0)
      exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
    · apply ContDiffAt.congr_of_eventuallyEq _ (dslope_eventuallyEq_slope_of_ne Complex.exp hz)
      change ContDiffAt ℂ ∞ (fun x : ℂ => (x-0)⁻¹ • (Complex.exp x-Complex.exp 0)) z
      simpa only [sub_zero, smul_eq_mul] using!
        (contDiffAt_id.inv hz).smul
          (Complex.contDiff_exp.contDiffAt.sub (contDiffAt_const (c := Complex.exp 0)))
  exact H.restrict_scalars ℝ

theorem lowWaveFamily_identity {n : ℕ} (b χ : Space n → ℂ)
    (T r : ℝ) (ξ : Space n) :
    (r : ℂ) * lowWaveFamily b χ ((T,r),ξ) =
      b ξ * χ (r • ξ) * (Complex.exp (-Complex.I * (T*r*‖ξ‖ : ℝ)) - 1) := by
  have h := sub_smul_dslope Complex.exp (0 : ℂ) (-Complex.I * (T*r*‖ξ‖ : ℝ))
  simp only [sub_zero, smul_eq_mul, Complex.exp_zero] at h
  unfold lowWaveFamily
  rw [← h]
  push_cast
  ring

theorem contDiff_lowWaveFamily {n : ℕ} {b χ : Space n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hχ : ContDiff ℝ ∞ χ) (hz : 0 ∉ tsupport b) :
    ContDiff ℝ ∞ (lowWaveFamily b χ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · have he := (notMem_tsupport_iff_eventuallyEq.mp (hp ▸ hz)).comp_tendsto
      (continuous_snd.continuousAt : ContinuousAt (fun q : (ℝ × ℝ) × Space n => q.2) p)
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × ℝ) × Space n => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    change b q.2 = 0 at hq
    simp only [lowWaveFamily,hq,zero_mul]
  · have hnorm := (contDiffAt_snd : ContDiffAt ℝ ∞
        (fun q : (ℝ × ℝ) × Space n => q.2) p).norm ℝ hp
    have hsmall : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space n =>
        -Complex.I * (q.1.1*q.1.2*‖q.2‖ : ℝ)) p :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((contDiffAt_fst.fst.mul contDiffAt_fst.snd).mul hnorm))
    have hlarge : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space n =>
        -Complex.I * (q.1.1*‖q.2‖ : ℝ)) p :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_fst.fst.mul hnorm))
    exact (((hb.comp contDiff_snd).contDiffAt.mul
      (hχ.comp (contDiff_fst.snd.smul contDiff_snd)).contDiffAt).mul hlarge).mul
      (contDiff_exp_dslope.contDiffAt.comp p hsmall)

theorem lowWaveFamily_support {n : ℕ} (b χ : Space n → ℂ) :
    tsupport (lowWaveFamily b χ) ⊆ univ ×ˢ tsupport b := by
  intro p hp
  have hsub : tsupport (lowWaveFamily b χ) ⊆ tsupport (fun q : (ℝ × ℝ) × Space n => b q.2) := by
    unfold lowWaveFamily
    exact tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans tsupport_mul_subset_left)
  exact ⟨mem_univ _,tsupport_comp_subset_preimage b continuous_snd (hsub hp)⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowAnnulus
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

theorem lowWaveAnnulus_eq_dilate {n : ℕ} (b χ : Space n → ℂ)
    {r : ℝ} (hr : 0 < r) (T : ℝ) :
    lowWaveAnnulus b χ r T = fun ξ => r • lowWaveFamily b χ ((T,r),r⁻¹ • ξ) := by
  funext ξ
  rw [Complex.real_smul,lowWaveFamily_identity]
  simp only [smul_inv_smul₀ hr.ne',norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),lowWaveAnnulus]
  congr 3
  field_simp

/-- The small-frequency phase remainder gains one complete dyadic scale. -/
theorem uniform_lowWaveAnnulus_kernel {n : ℕ} {b χ : Space n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b)
    (hχ : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowWaveAnnulus b χ r T)) 1 volume ≤ ENNReal.ofReal (r*C) := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1
    (isCompact_Icc.prod isCompact_Icc) hc (contDiff_lowWaveFamily hb hχ hz)
    (lowWaveFamily_support b χ)
  refine ⟨C,hC,?_⟩
  intro r hr hr1 T hT
  have hi : Integrable (fun ξ => lowWaveFamily b χ ((T,r),ξ)) := by
    apply ((contDiff_lowWaveFamily hb hχ hz).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact ((lowWaveFamily_support b χ) (tsupport_comp_subset_preimage _
      (continuous_const.prodMk continuous_id) hξ)).2
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowWaveAnnulus b χ r T) = fun x =>
      r • OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => lowWaveFamily b χ ((T,r),r⁻¹ • ξ)) x := by
    rw [lowWaveAnnulus_eq_dilate b χ hr T]
    exact funext (OAI.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real r _)
  rw [he]
  change eLpNorm (r • (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => lowWaveFamily b χ ((T,r),r⁻¹ • ξ))))
    1 volume ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal hr.le,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one hi (inv_pos.mpr hr),
    ENNReal.ofReal_mul hr.le]
  exact mul_le_mul' le_rfl (hbound (T,r) ⟨hT,hr.le,hr1⟩).2

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowPartition
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

theorem inwardAnnulus_eq {n : ℕ} (ξ : Space n) :
    inwardAnnulus ξ = OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ) • ξ) := by
  simp [inwardAnnulus,OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff,smul_smul]

theorem contDiff_inwardAnnulus (n : ℕ) : ContDiff ℝ ∞ (@inwardAnnulus n) :=
  (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingAnnularCutoff n).comp (contDiff_id.const_smul _)

theorem hasCompactSupport_inwardAnnulus (n : ℕ) : HasCompactSupport (@inwardAnnulus n) :=
  (OAI.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingAnnularCutoff n).comp_smul (by norm_num)

theorem zero_notMem_tsupport_inwardAnnulus (n : ℕ) :
    (0 : Space n) ∉ tsupport inwardAnnulus := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ)<1/2)] with ξ hξ
  have hn : ‖ξ‖ < 1/2 := by simpa only [Metric.mem_ball,dist_zero_right] using hξ
  change OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ) = 0
  apply OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff_eq_zero
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem lowWaveAnnulus_sum {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (N : ℕ) (ξ : Space n) :
    ∑ k ∈ Finset.range N, lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ =
      χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) *
        (OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [lowWaveAnnulus,inwardAnnulus_eq,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale,inv_pow,inv_inv,
        smul_smul,pow_succ]
      ring_nf

theorem eventually_smoothingLowCutoff_inward_zero {n : ℕ} {ξ : Space n} (hξ : ξ ≠ 0) :
    ∀ᶠ N : ℕ in atTop, OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ) = 0 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hg : Tendsto (fun N : ℕ => (2:ℝ)^N*‖ξ‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hn
  filter_upwards [hg.eventually (eventually_ge_atTop (16:ℝ))] with N hN
  unfold OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff
  rw [(OAI.Analysis.Fourier.LocalSmoothing.smoothingLowBump n).zero_of_le_dist]
  · simp
  · simpa only [OAI.Analysis.Fourier.LocalSmoothing.smoothingLowBump,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) N)] using hN

theorem tendsto_lowWaveAnnulus_sum {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ)
      atTop (𝓝 (lowRemainder χ T ξ)) := by
  simp only [lowWaveAnnulus_sum]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [lowRemainder]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothingLowCutoff_inward_zero hξ] with N hN
    simp only [lowRemainder,hN,sub_zero]

theorem norm_lowWaveAnnulus_sum_le {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (N : ℕ) (ξ : Space n) :
    ‖∑ k ∈ Finset.range N,lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ‖ ≤
      4*‖χ ξ‖ := by
  rw [lowWaveAnnulus_sum,norm_mul,norm_mul]
  have he : ‖Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1‖ ≤ 2 := by
    have H := norm_sub_le (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))) (1:ℂ)
    norm_num [Complex.norm_exp] at H
    simpa only [Complex.ofReal_mul,neg_mul] using H
  have hl : ‖OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [OAI.Analysis.Fourier.LocalSmoothing.norm_smoothingLowCutoff_le_one ξ,
      OAI.Analysis.Fourier.LocalSmoothing.norm_smoothingLowCutoff_le_one ((2:ℝ)^N • ξ)])
  calc
    _ ≤ (‖χ ξ‖*2)*2 := mul_le_mul
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)) hl (norm_nonneg _) (by positivity)
    _ = _ := by ring

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowSummation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

theorem continuous_lowWaveAnnulus {n : ℕ} {b χ : Space n → ℂ}
    (hb : Continuous b) (hχ : Continuous χ) (r T : ℝ) :
    Continuous (lowWaveAnnulus b χ r T) := by
  unfold lowWaveAnnulus
  fun_prop

theorem integrable_lowWaveAnnulus {n : ℕ} {b χ : Space n → ℂ}
    (hb : Continuous b) (hχ : Continuous χ) (hc : HasCompactSupport χ) (r T : ℝ) :
    Integrable (lowWaveAnnulus b χ r T) := by
  apply (continuous_lowWaveAnnulus hb hχ r T).integrable_of_hasCompactSupport
  exact (hc.mul_left).mul_right

theorem angularInverse_finset_sum {n : ℕ} {I : Type*} (s : Finset I)
    (f : I → Space n → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ i ∈ s,f i ξ) = fun x => ∑ i ∈ s, OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f i) x := by
  funext x
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,Finset.mul_sum,integral_finsetSum s
    (fun i hi => OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul (hf i hi) x),Finset.smul_sum]

theorem integrable_lowRemainder {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (T : ℝ) :
    Integrable (lowRemainder χ T) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold lowRemainder
    have := (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n).continuous
    fun_prop
  · exact hc.mul_right.mul_right

theorem tendsto_angularInverse_low_sum {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (T : ℝ) (x : Space n) :
    Tendsto (fun N : ℕ => OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ k ∈ Finset.range N,
      lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ) x)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowRemainder χ T) x)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  apply Tendsto.const_smul
  apply tendsto_integral_of_dominated_convergence (fun ξ => 4*‖χ ξ‖)
  · intro N
    apply (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul _ x).aestronglyMeasurable
    exact integrable_finsetSum _ (fun k _ => integrable_lowWaveAnnulus
      (contDiff_inwardAnnulus n).continuous hχ hc _ T)
  · exact (hχ.integrable_of_hasCompactSupport hc).norm.const_mul 4
  · intro N
    filter_upwards [] with ξ
    simpa [norm_mul,Complex.norm_exp] using norm_lowWaveAnnulus_sum_le χ T N ξ
  · filter_upwards [] with ξ
    exact tendsto_const_nhds.mul (tendsto_lowWaveAnnulus_sum χ T ξ)

/-- The singularity at zero is removed by a geometrically summable
dyadic gain, not by assuming that the wave symbol is smooth there. -/
theorem uniform_lowRemainder_kernel {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowRemainder χ T)) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := uniform_lowWaveAnnulus_kernel
    (contDiff_inwardAnnulus n) (hasCompactSupport_inwardAnnulus n)
    (zero_notMem_tsupport_inwardAnnulus n) hχ
  refine ⟨2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro T hT
  let f : ℕ → Space n → ℂ := fun k => lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T
  have hi (k : ℕ) : Integrable (f k) := integrable_lowWaveAnnulus
    (contDiff_inwardAnnulus n).continuous hχ.continuous hc _ T
  have hsum (N : ℕ) : (∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) ≤ 2 := by
    have ht : (∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) = 2*(1-OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale N) := by
      induction N with
      | zero => simp [OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale]
      | succ N ih => rw [Finset.sum_range_succ,ih,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_succ]; ring
    rw [ht]
    linarith [OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos N]
  have hpartial (N : ℕ) :
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ k ∈ Finset.range N,f k ξ)) 1 volume ≤
        ENNReal.ofReal (2*C) := by
    rw [angularInverse_finset_sum _ f (fun k _ => hi k)]
    calc
      _ ≤ ∑ k ∈ Finset.range N,eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f k)) 1 volume := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (s := Finset.range N) (f := fun k => OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f k))
            (hfs := fun k _ => (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse (hi k)).aestronglyMeasurable)
            le_rfl)
      _ ≤ ∑ k ∈ Finset.range N,ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k*C) :=
        Finset.sum_le_sum (fun k _ => hbound _ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos k)
          (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_le_one k) T hT)
      _ = ENNReal.ofReal ((∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k)*C) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
          mul_nonneg (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos k).le hC),Finset.sum_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hsum N) hC)
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hpartial)
  · intro N
    exact (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse
      (integrable_finsetSum _ (fun k _ => hi k))).aestronglyMeasurable
  · exact Eventually.of_forall (tendsto_angularInverse_low_sum hχ.continuous hc T)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Half_Wave_LowKernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

theorem angularInverse_add_integrable {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f+g) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse f+OAI.Analysis.Fourier.LocalSmoothing.angularInverse g := by
  funext x
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,mul_add,integral_add (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul hf x)
    (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul hg x),smul_add,Pi.add_apply]

theorem lowCore_smooth {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (lowCore χ) := hχ.mul (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff _)
theorem highCore_smooth {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (highCore χ) := hχ.mul (contDiff_const.sub (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff _))
theorem lowCore_compact {n : ℕ} {χ : Space n → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (lowCore χ) := hc.mul_right
theorem highCore_compact {n : ℕ} {χ : Space n → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (highCore χ) := hc.mul_right
theorem highCore_away {n : ℕ} (χ : Space n → ℂ) : (0 : Space n) ∉ tsupport (highCore χ) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ)<1)] with ξ hξ
  have hnorm : ‖ξ‖ ≤ 1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hξ : ‖ξ‖<1).le
  simp only [highCore,OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff_eq_one hnorm,sub_self,mul_zero,Pi.zero_apply]

theorem waveAmplitude_low_decomposition {n : ℕ} (χ : Space n → ℂ) (T : ℝ) :
    waveAmplitude χ 1 T = (lowCore χ+lowRemainder χ T)+waveAmplitude (highCore χ) 1 T := by
  funext ξ
  simp only [lowCore,highCore,lowRemainder,waveAmplitude,div_one,Pi.add_apply]
  ring

theorem inverse_kernel_triple_bound {n : ℕ} {f g h : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfa : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse f) 1 volume ≤ .ofReal A)
    (hgb : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g) 1 volume ≤ .ofReal B)
    (hhd : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse h) 1 volume ≤ .ofReal D) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse ((f+g)+h)) 1 volume ≤ .ofReal (A+B+D) := by
  rw [angularInverse_add_integrable (hf.add hg) hh,angularInverse_add_integrable hf hg]
  exact ((eLpNorm_add_le (hf := ((OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hf).add (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hg)).aestronglyMeasurable)
      (hg := (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hh).aestronglyMeasurable) le_rfl).trans (add_le_add
      (eLpNorm_add_le (hf := (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hf).aestronglyMeasurable)
        (hg := (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hg).aestronglyMeasurable) le_rfl) le_rfl)).trans
    ((add_le_add (add_le_add hfa hgb) hhd).trans_eq (by
      rw [ENNReal.ofReal_add (add_nonneg hA hB) hD,ENNReal.ofReal_add hA hB]))

theorem fixed_smooth_kernel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ A : ℝ, 0 ≤ A ∧ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume ≤ .ofReal A := by
  have ht := (memLp_one_iff_integrable.mpr
    (OAI.Analysis.Fourier.BochnerRiesz.integrable_angularInverse_cutoff hχ hc)).eLpNorm_ne_top
  exact ⟨_,ENNReal.toReal_nonneg,le_of_eq (ENNReal.ofReal_toReal ht).symm⟩

/-- Uniform fixed-frequency L¹ bound, including the nonsmooth phase at
the origin. The amplitude may be any smooth compact function. -/
theorem uniform_fixed_frequency_kernel {d : ℕ} {χ : Space (d+1) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (waveAmplitude χ 1 T)) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨A,hA,ha⟩ := fixed_smooth_kernel_bound (lowCore_smooth hχ) (lowCore_compact hc)
  obtain ⟨B,hB,hb⟩ := uniform_lowRemainder_kernel hχ hc
  obtain ⟨D,hD,hd⟩ := uniform_wave_annular_kernel
    (highCore_smooth hχ) (highCore_compact hc) (highCore_away χ)
  refine ⟨A+B+D,by positivity,?_⟩
  intro T hT
  have hai : Integrable (lowCore χ) volume :=
    (lowCore_smooth hχ).continuous.integrable_of_hasCompactSupport (lowCore_compact hc)
  have hdi := waveAmplitude_integrable (highCore_smooth hχ).continuous (highCore_compact hc) 1 T
  rw [waveAmplitude_low_decomposition]
  apply inverse_kernel_triple_bound hai (integrable_lowRemainder hχ.continuous hc T) hdi hA hB hD.le ha (hb T hT)
  rw [← eLpNorm_fourierInv_eq_angularInverse hdi]
  simpa only [Real.one_rpow,mul_one] using hd 1 (by norm_num) le_rfl T hT

theorem uniform_fixed_semiclassicalWaveKernel_L1 {d : ℕ} {χ : Space (d+1) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (fun x => (((2*Real.pi:ℝ):ℂ)^(d+1))⁻¹*
        semiclassicalWaveKernel volume χ 1 T x) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := uniform_fixed_frequency_kernel hχ hc
  refine ⟨C,hC,?_⟩
  intro T hT
  have he := funext (normalized_semiclassicalWaveKernel_eq_angularInverse χ
    (by norm_num : (0:ℝ)<1) T)
  rw [he]
  simpa only [one_smul] using hbound T hT

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Interpolation_LocalSmoothingLowFrequency
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

theorem uniform_fixed_waveKernel_L1 {n : ℕ} (hn : 0 < n) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hb⟩ := OAI.Analysis.Fourier.WavePackets.uniform_fixed_semiclassicalWaveKernel_L1 hχ hc
    refine ⟨C,hC,?_⟩
    intro t ht
    simpa only [waveKernel] using! hb t ht

theorem lowFrequency_bessel_bound {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) (.ofReal p) volume := by
  exact lowFrequency_bessel_bound_of_kernel hp σ
    (fun _ hχ hc => uniform_fixed_waveKernel_L1 hn hχ hc)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_FromLogarithmic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero _root_.OAI.Analysis.Normed.Function.Sobolev.norm_fourierKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

/-- The frequency-localized logarithmic refinement gives the exact
positive-loss local-smoothing theorem, including its zero-loss L² case. -/
theorem euclideanLocalSmoothing_of_logarithmicRefinement
    (hlog : LogarithmicRefinement) : EuclideanLocalSmoothing := by
  intro n hn p ε hp hε
  rcases hε with hε | ⟨rfl, rfl⟩
  · obtain ⟨C,hC,hfreq⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.frequency_bound_of_logarithmicRefinement
      hlog hn hp (contDiff_smoothingAnnularCutoff n)
      (hasCompactSupport_smoothingAnnularCutoff n) (zero_notMem_tsupport_smoothingAnnularCutoff n)
    obtain ⟨C₀,hC₀,hlow⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.lowFrequency_bessel_bound
      (show 0 < n by omega) (show 1 ≤ p by linarith) (smoothingOrder n p + ε)
    have hpp : 1 ≤ ENNReal.ofReal p := by
      simpa only [← ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
    exact localSmoothing_sobolev_of_frequency_bounds hpp ENNReal.ofReal_ne_top
      (smoothingOrder n p) (2*n+5) hC.le
      (fun h hh h1 f ↦ (hfreq h hh h1 f).2) hε hC₀.le hlow
  · refine ⟨1, by norm_num, ?_⟩
    intro f
    simpa only [add_zero, ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_mul] using
      localSmoothing_two f

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean wave local smoothing and its logarithmic refinement -/

noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

/-- Theorem `thm:local-smoothing`, including the zero-loss `p = 2` endpoint. -/
theorem euclidean_local_smoothing : EuclideanLocalSmoothing :=
  euclideanLocalSmoothing_of_logarithmicRefinement logarithmic_refinement

end OAI.Analysis.Fourier.LocalSmoothing
end
end

section
-- module Solutions.OAIQ538LS.Fourier_LocalSmoothing_Comparator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparator solution

The definitions below deliberately mirror the Mathlib-only reference in one
compilation unit, so Lean's generated auxiliary declarations match as well.
This file does not import `Challenge`; its six proofs use the existing development.
-/

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace OAI.Analysis.Fourier.LocalSmoothing.Comparator



open OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications

/-- Local smoothing for every finite `p ≥ 2`, including zero loss at `p = 2`. -/
theorem euclidean_local_smoothing_oai :
    ∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
      ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (besselPotential (max 0 (((n : ℝ) - 1) / 2 - n / p) + ε) f)
          (ENNReal.ofReal p) ∧
        MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
          (ENNReal.ofReal p) (observationMeasure n) ∧
        eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
          (ENNReal.ofReal p) (observationMeasure n) ≤
        ENNReal.ofReal C *
          eLpNorm (besselPotential (max 0 (((n : ℝ) - 1) / 2 - n / p) + ε) f)
            (ENNReal.ofReal p) volume := by
  exact OAI.Analysis.Fourier.LocalSmoothing.euclidean_local_smoothing

end OAI.Analysis.Fourier.LocalSmoothing.Comparator
end
end

theorem solution : type_of% @OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing_oai := @OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing_oai
