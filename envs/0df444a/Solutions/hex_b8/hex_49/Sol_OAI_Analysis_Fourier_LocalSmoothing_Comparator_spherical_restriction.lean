-- Prove2me | solution 1 for OAI.Analysis.Fourier.LocalSmoothing.Comparator.spherical_restriction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T13:42:44.630448+00:00
-- url     : https://prove2.me/submissions/7e74f589-dc7c-41db-b289-b76425feded5

import Definitions.hex_3c.hex_9b.Def_EuclideanLocalSmoothing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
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
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Find
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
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
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Data.Pi.Interval
import Mathlib.Analysis.Convex.Integral
import Theorems.hex_45.hex_3c.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_euclidean_local_smoothing

namespace OAI
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
end OAI

section
section
open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace OAI.Analysis.Fourier.Wave

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2

/-- In mathlib's Fourier convention this is the symbol of the physical
half-wave propagator, expressed in cycles rather than angular frequency. -/
def wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    ‖wavePhase t ξ‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]

theorem continuous_wavePhase {n : ℕ} (t : ℝ) :
    Continuous (wavePhase (n := n) t) := by
  unfold wavePhase
  fun_prop

private theorem memLp_wavePhase_mul {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    MemLp (fun ξ ↦ wavePhase t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp

/-- Multiplication by the unimodular half-wave symbol on Fourier-side `L²`. -/
def phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (memLp_wavePhase_mul t f).toLp _

theorem phaseMultiply_coe {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    (phaseMultiply t f : Space n → ℂ) =ᵐ[volume] fun ξ ↦ wavePhase t ξ * f ξ :=
  MemLp.coeFn_toLp _

@[simp] theorem norm_phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖phaseMultiply t f‖ = ‖f‖ := by
  rw [phaseMultiply, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by simp

/-- The Euclidean half-wave propagator, defined using the unitary `L²` Fourier transform. -/
def halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
    (phaseMultiply t ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))

/-- Conservation of the `L²` norm, without assumptions on dimension or time. -/
@[simp] theorem norm_halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖halfWaveL2 t f‖ = ‖f‖ := by
  simp [halfWaveL2]

@[simp] theorem wavePhase_zero {n : ℕ} (ξ : Space n) : wavePhase 0 ξ = 1 := by
  simp [wavePhase]

theorem wavePhase_add {n : ℕ} (s t : ℝ) (ξ : Space n) :
    wavePhase (s + t) ξ = wavePhase s ξ * wavePhase t ξ := by
  simp only [wavePhase, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]

@[simp] theorem phaseMultiply_zero {n : ℕ} (f : WaveL2 n) :
    phaseMultiply 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe 0 f] with ξ hξ
  simpa using hξ

theorem phaseMultiply_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    phaseMultiply (s + t) f = phaseMultiply s (phaseMultiply t f) := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe (s + t) f,
    phaseMultiply_coe s (phaseMultiply t f), phaseMultiply_coe t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, wavePhase_add, mul_assoc]

theorem phaseMultiply_map_add {n : ℕ} (t : ℝ) (f g : WaveL2 n) :
    phaseMultiply t (f + g) = phaseMultiply t f + phaseMultiply t g := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (f + g), phaseMultiply_coe t f,
    phaseMultiply_coe t g, Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMultiply t f) (phaseMultiply t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]

theorem phaseMultiply_map_smul {n : ℕ} (t : ℝ) (c : ℂ) (f : WaveL2 n) :
    phaseMultiply t (c • f) = c • phaseMultiply t f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (c • f), phaseMultiply_coe t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (phaseMultiply t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring

/-- The spectral phase action is unitary and has inverse at time `-t`. -/
def phaseMultiplyEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n where
  toFun := phaseMultiply t
  invFun := phaseMultiply (-t)
  left_inv f := by rw [← phaseMultiply_add]; simp
  right_inv f := by rw [← phaseMultiply_add]; simp
  map_add' := phaseMultiply_map_add t
  map_smul' := phaseMultiply_map_smul t
  norm_map' := norm_phaseMultiply t

/-- Unitarity of the physical half-wave flow. -/
def halfWaveEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).trans
    ((phaseMultiplyEquiv t).trans (Lp.fourierTransformₗᵢ (Space n) ℂ).symm)

@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    halfWaveEquiv t f = halfWaveL2 t f := rfl

@[simp] theorem halfWaveL2_zero {n : ℕ} (f : WaveL2 n) : halfWaveL2 0 f = f := by
  simp [halfWaveL2]

end OAI.Analysis.Fourier.Wave
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-!
Exact analytic targets from `sections/introduction.tex`.

These are propositions, not asserted theorems. Their proofs require the current,
Dirichlet, concentration, and transfer constructions. Fourier integrals use the
angular-frequency normalization of the manuscript. Extended norms retain
infinite values; the hypotheses and conclusions explicitly require integrability
where needed.
-/

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

def criticalExponent (n : ℕ) : ℝ := 2 * n / (n - 1)
def smoothingOrder (n : ℕ) (p : ℝ) : ℝ := max 0 (((n : ℝ) - 1) / 2 - n / p)

/-- The angular-frequency Fourier transform in the introduction. -/
def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ

/-- The exact oscillatory integral defining `U(t)` in the manuscript. -/
def halfWaveIntegral {n : ℕ} (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    angularFourier f ξ)

/-- The multiplier `J^s`, with `J = (I - Δ)^(1/2)`. -/
def besselPotential {n : ℕ} (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • angularFourier f ξ)

def frequencyHalfWave {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ)

def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))

/-- Theorem `thm:local-smoothing`, including the zero-loss `p=2` case.
No local-smoothing estimate is included as a hypothesis. -/
def EuclideanLocalSmoothing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) volume

end OAI.Analysis.Fourier.LocalSmoothing
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! # Spherical measure, extension, and the strict restriction range -/

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Euclidean surface measure obtained by polar disintegration of Lebesgue
measure, represented on the ambient Euclidean space. -/
def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val

def sphericalExtension {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂sphereMeasure n

/-- Conjugate exponent, including the input exponent `∞`. -/
def conjugateExponent (a : ℝ≥0∞) : ℝ :=
  if a = ∞ then 1 else a.toReal / (a.toReal - 1)

def SphericalRestrictionConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ,
    OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < b →
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * conjugateExponent a < b →
    ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ, MemLp g a (sphereMeasure n) →
      MemLp (sphericalExtension g) (ENNReal.ofReal b) ∧
      eLpNorm (sphericalExtension g) (ENNReal.ofReal b) volume ≤
        ENNReal.ofReal C * eLpNorm g a (sphereMeasure n)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! # Bochner–Riesz multipliers and critical indices -/

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def bochnerRieszSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℝ :=
  (max (1 - (‖ξ‖ / R) ^ 2) 0) ^ δ

def bochnerRiesz {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ bochnerRieszSymbol δ R ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)

/-- The critical index for all input exponents, including `∞`. -/
def bochnerRieszIndex (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  max ((n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2) 0

def BochnerRieszConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ δ : ℝ,
    bochnerRieszIndex n p < δ → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (bochnerRiesz δ R f) p ∧
      eLpNorm (bochnerRiesz δ R f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! # Unit tubes, the Kakeya maximal operator, and Kakeya sets -/

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! # Radius derivatives and Stein's square function -/

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
/-! The estimate interfaces, collected without asserting any of them. -/
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace OAI.Analysis.Fourier.Restriction

instance sphereMeasure_isFinite (n : ℕ) : IsFiniteMeasure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

theorem norm_spherical_character {n : ℕ} (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))‖ = 1 := by
  simp [Complex.norm_exp]

theorem norm_spherical_integrand {n : ℕ} (g : Space n → ℂ) (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ = ‖g ω‖ := by
  rw [norm_mul, norm_spherical_character, one_mul]

theorem spherical_integrand_integrable {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply hg.norm.mono'
  · have hchar : Continuous (fun ω : Space n ↦
        Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))) := by fun_prop
    exact hchar.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun ω ↦ (norm_spherical_integrand g x ω).le

/-- The elementary extension endpoint used for interpolation in the manuscript. -/
theorem norm_sphericalExtension_le {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  calc
    ‖∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      ∫ ω, ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        norm_integral_le_integral_norm _
    _ = ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by simp only [norm_spherical_integrand]

theorem continuous_sphericalExtension {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) : Continuous (OAI.Analysis.Fourier.Restriction.sphericalExtension g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖g ω‖)
  · exact Eventually.of_forall fun z ↦ (spherical_integrand_integrable hg z).aestronglyMeasurable
  · exact Eventually.of_forall fun z ↦
      Eventually.of_forall fun ω ↦ (norm_spherical_integrand g z ω).le
  · exact hg.norm
  · exact Eventually.of_forall fun ω ↦ Continuous.tendsto (by fun_prop) x

theorem enorm_sphericalExtension_le {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ≤ ∫⁻ ω, ‖g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  calc
    ‖∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ₑ ≤
      ∫⁻ ω, ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ ω, ‖g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      congr 1
      funext ω
      simp only [← ofReal_norm, norm_spherical_integrand]

theorem sphericalExtension_const_mul {n : ℕ} (c : ℂ) (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c * g ω) x = c * OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ by ring

/-- Small phase oscillation cannot cancel half the mass of a finite measure.
This is the analytic step in the packet lower bound of the Kakeya argument. -/
theorem small_phase_integral_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (θ : α → ℝ) (hθ : Measurable θ)
    (hsmall : ∀ᵐ a ∂μ, |θ a| ≤ 1 / 4) :
    μ.real Set.univ / 2 ≤ ‖∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ‖ := by
  have hn (a : α) : ‖Complex.exp (Complex.I * (θ a : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  have hi : Integrable (fun a ↦ Complex.exp (Complex.I * (θ a : ℂ))) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((Complex.measurable_ofReal.comp hθ).const_mul Complex.I).cexp.aestronglyMeasurable
    · exact Eventually.of_forall fun a ↦ (hn a).le
  have hre : ∀ᵐ a ∂μ, (1 / 2 : ℝ) ≤
      (Complex.exp (Complex.I * (θ a : ℂ))).re := by
    filter_upwards [hsmall] with a ha
    have habs := abs_le.mp ha
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ a)
    have hr : (Complex.exp (Complex.I * (θ a : ℂ))).re = Real.cos (θ a) := by
      simp [Complex.exp_re]
    rw [hr]
    nlinarith
  calc
    μ.real Set.univ / 2 = ∫ _ : α, (1 / 2 : ℝ) ∂μ := by
      simp [integral_const, smul_eq_mul, div_eq_mul_inv]
    _ ≤ ∫ a, (Complex.exp (Complex.I * (θ a : ℂ))).re ∂μ :=
      integral_mono_ae (integrable_const _) hi.re hre
    _ = (∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ).re := integral_re hi
    _ ≤ ‖∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ‖ := Complex.re_le_norm _

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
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
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem angularFourier_dilate {n : ℕ} (f : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (r • x)) ξ = (r ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (r⁻¹ • ξ) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun y ↦ Complex.exp (-Complex.I * ((inner ℝ y (r⁻¹ • ξ) : ℝ) : ℂ)) * f y)
    r (hR := hr.le)
  have hid (x : Space n) : inner ℝ (r • x) (r⁻¹ • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simpa only [OAI.Analysis.Fourier.LocalSmoothing.angularFourier, hid, Space, finrank_euclideanSpace_fin] using hchange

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

/-- Space and time have the same scaling for the exact angular half-wave
integral. All Fourier Jacobian factors cancel. -/
theorem halfWaveIntegral_dilate {n : ℕ} (f : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (fun y ↦ f (r • y)) x = OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (r * t) f (r • x) := by
  let g : Space n → ℂ := fun ξ ↦ Complex.exp (-Complex.I * ((r * t) * ‖ξ‖ : ℝ)) *
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have hphase (ξ : Space n) : (r * t) * ‖r⁻¹ • ξ‖ = t * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    field_simp
  have heq : (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ f (r • y)) ξ) =
      (fun ξ ↦ (r ^ n)⁻¹ • g (r⁻¹ • ξ)) := by
    funext ξ
    rw [angularFourier_dilate f hr ξ]
    dsimp only [g]
    rw [hphase, mul_smul_comm]
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, heq, angularInverse_smul_real,
    angularInverse_dilate g (inv_pos.mpr hr)]
  simp only [inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  rfl

/-- Real scalar dilation as a continuous linear equivalence. -/
def realDilationEquiv (n : ℕ) (r : ℝ) (hr : r ≠ 0) : Space n ≃L[ℝ] Space n where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def schwartzDilate {n : ℕ} (r : ℝ) (hr : r ≠ 0) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realDilationEquiv n r hr) f

@[simp] theorem schwartzDilate_apply {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : schwartzDilate r hr f x = f (r • x) := rfl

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

theorem eLpNorm_schwartzDilate {n : ℕ} (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (schwartzDilate r hr.ne' f) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) :=
  eLpNorm_dilate f f.continuous.measurable p hr

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
/-!
Integration by parts for the oscillatory kernels in `sections/transfer.tex`.
The derivative and integrability hypotheses below are the explicit analytic
conditions to be checked for each amplitude; the identities themselves are proved.
-/

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

/-- The phase in the semiclassically rescaled Euclidean half-wave kernel. -/
noncomputable def euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (T : ℝ) (ξ : E) : ℝ :=
  ⟪X, ξ⟫ - T * ‖ξ‖

noncomputable def oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((φ x / h : ℝ) : ℂ) * Complex.I)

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

noncomputable def quotientAmplitude {E : Type*} (d : E → ℂ) (a : E → ℂ) : E → ℂ :=
  fun ξ => a ξ / d ξ

theorem tsupport_quotientAmplitude_subset {E : Type*} [TopologicalSpace E]
    (d a : E → ℂ) : tsupport (quotientAmplitude d a) ⊆ tsupport a := by
  unfold quotientAmplitude
  simp_rw [div_eq_mul_inv]
  exact tsupport_mul_subset_left

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

section JointAmplitudes

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def jointAmplitudeStep (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) (q : P × E) : ℂ :=
  fderiv ℝ (quotientAmplitude d a) q (0, v q.1)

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

noncomputable def jointAmplitude (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : ℕ → P × E → ℂ
  | 0 => a
  | k + 1 => jointAmplitudeStep d v (jointAmplitude d v a k)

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

section WaveParameters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rescaled Euclidean kernel, with the Fourier normalization absorbed
into the amplitude. -/
noncomputable def semiclassicalWaveKernel [MeasurableSpace E]
    (μ : Measure E) (a : E → ℂ) (h T : ℝ) (X : E) : ℂ :=
  ((h : ℂ) ^ Module.finrank ℝ E)⁻¹ *
    ∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ

end WaveParameters

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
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
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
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

/-- Complex convolution, written explicitly to expose the operator used by
the Euclidean transfer argument. -/
noncomputable def complexConvolution (k f : G → ℂ) (μ : Measure G) (x : G) : ℂ :=
  ∫ y, k y * f (x - y) ∂μ

theorem aestronglyMeasurable_complexConvolution {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (complexConvolution k f μ) μ := by
  have h : AEStronglyMeasurable (fun p : G × G => k p.2 * f (p.1 - p.2)) (μ.prod μ) :=
    hk.comp_snd.mul (hf.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant μ μ))
  exact h.integral_prod_right'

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

section WaveTail

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

end WaveTail

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

section WaveTail

open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

end WaveTail

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-- The standard integer lattice, realized as a discrete submodule of
Euclidean space so that lattice summation uses its Euclidean norm. -/
noncomputable def integerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

instance (n : ℕ) : DiscreteTopology (integerLattice n) := by
  unfold integerLattice
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

instance (n : ℕ) : IsZLattice ℝ (integerLattice n) := by
  unfold integerLattice
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

theorem integerLattice_coordinate {n : ℕ} (k : integerLattice n) (i : Fin n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ (Fin n)) i := by
  have hi := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ (Fin n))).mp k.property i
  simpa using hi

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff ENNReal

section Periodization

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

end Periodization

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Integer frequency vectors in Euclidean coordinates. -/
def integerVector {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

theorem integerVector_injective {n : ℕ} : Function.Injective (@integerVector n) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi

theorem integerVector_mem {n : ℕ} (k : Fin n → ℤ) : integerVector k ∈ integerLattice n := by
  apply ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [integerVector]⟩

noncomputable def integerLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ integerLattice n :=
  Equiv.ofBijective (fun k => ⟨integerVector k, integerVector_mem k⟩) (by
    constructor
    · intro k l h
      exact integerVector_injective (congrArg Subtype.val h)
    · intro z
      choose k hk using integerLattice_coordinate z
      refine ⟨k, ?_⟩
      apply Subtype.ext
      ext i
      exact hk i)

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

theorem integral_eq_tsum_unitCell {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) :
    (∫ x, f x) = ∑' k : Fin n → ℤ, ∫ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).integral_eq_tsum'' f hf]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

theorem lintegral_eq_tsum_unitCell {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : Fin n → ℤ, ∫⁻ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).lintegral_eq_tsum'' f]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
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
end

section
section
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
end

section
section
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
end

section
section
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
end

section
section
open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Wave

end OAI.Analysis.Fourier.Wave
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

@[simp] theorem smoothingOrder_two (n : ℕ) : smoothingOrder n 2 = 0 := by
  unfold smoothingOrder
  have h : ((n : ℝ) - 1) / 2 - n / 2 = -(1 / 2 : ℝ) := by ring
  rw [h]
  norm_num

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

end OAI.Analysis.Fourier.LocalSmoothing
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def shortTimeWaveSymbol {n : ℕ} (χ : Space n → ℂ) (z : ℝ × Space n) : ℂ :=
  Complex.exp (-Complex.I * (z.1 * ‖z.2‖ : ℝ)) * χ z.2

theorem tsupport_shortTimeWaveSymbol {n : ℕ} (χ : Space n → ℂ) :
    tsupport (shortTimeWaveSymbol χ) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial, ?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : ℝ × Space n ↦
      Complex.exp (-Complex.I * (z.1 * ‖z.2‖ : ℝ))) hz)

theorem contDiff_shortTimeWaveSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ContDiff ℝ ∞ (shortTimeWaveSymbol χ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hx : z.2 ≠ 0 := by intro h; exact hzero (h ▸ hz)
    have hn : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦ ‖z.2‖) z :=
      ContDiffAt.norm (𝕜 := ℝ) contDiffAt_snd hx
    have hr := contDiffAt_fst.mul hn
    have hp : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦
        -Complex.I * (z.1 * ‖z.2‖ : ℝ)) z :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr)
    exact (Complex.contDiff_exp.contDiffAt.comp z hp).mul
      (hχ.contDiffAt.comp z contDiffAt_snd)
  · have hnear := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto (continuous_snd.tendsto z)
    have heq : shortTimeWaveSymbol χ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [hnear] with q hq
      change χ q.2 = 0 at hq
      simp [shortTimeWaveSymbol, hq]
    exact contDiffAt_const.congr_of_eventuallyEq heq

theorem halfWave_eq_shortTime_multiplier {n : ℕ} (χ : Space n → ℂ)
    {h : ℝ} (hh : 0 < h) (τ : ℝ) (f : Space n → ℂ)
    (hcut : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (τ * h) f =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ shortTimeWaveSymbol χ (τ, ξ)) h 0 f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  by_cases hz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 0
  · simp [hz]
  have he : τ * ‖h • ξ‖ = τ * h * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    ring
  simp [shortTimeWaveSymbol, he, hcut ξ hz]

theorem shortTime_annular_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      ∀ f : Space n → ℂ, Integrable f →
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (τ * h) f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (contDiff_shortTimeWaveSymbol hχ hzero) (tsupport_shortTimeWaveSymbol χ)
  refine ⟨C, hC, ?_⟩
  intro h hh τ hτ f hf hcut p hp hptop
  rw [halfWave_eq_shortTime_multiplier χ hh τ f hcut]
  exact hb τ hτ h hh f hf p hp hptop

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def timeSlabMeasure (n : ℕ) (r : ℝ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc r (2 * r)))

theorem map_time_interval_dilate {r : ℝ} (hr : 0 < r) :
    Measure.map (fun t : ℝ ↦ r * t) (volume.restrict (Set.Icc 1 2)) =
      ENNReal.ofReal r⁻¹ • volume.restrict (Set.Icc r (2 * r)) := by
  have hpre : (fun t : ℝ ↦ r * t) ⁻¹' Set.Icc r (2 * r) = Set.Icc 1 2 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  rw [← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Icc]
  have hm : Measure.map (fun t : ℝ ↦ r * t) volume = ENNReal.ofReal r⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hr)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
  rw [hm, Measure.restrict_smul]

theorem map_observation_dilate {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : Space n × ℝ ↦ (r • z.1, r * z.2)) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) • timeSlabMeasure n r := by
  change Measure.map (Prod.map (fun x : Space n ↦ r • x) (fun t : ℝ ↦ r * t))
    (volume.prod (volume.restrict (Set.Icc 1 2))) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), map_time_interval_dilate hr]
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne']
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le n))]
  congr 1
  rw [pow_succ, mul_inv_rev]
  ring_nf

theorem eLpNorm_spacetime_dilate {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F)
    (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun z : Space n × ℝ ↦ F (r • z.1, r * z.2)) p (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p.toReal) *
        eLpNorm F p (timeSlabMeasure n r) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))
      (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) := (by fun_prop : Measurable
        (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))).aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_observation_dilate hr,
    eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h

theorem spacetime_dilation_factor {n : ℕ} {r : ℝ} (hr : 0 < r) (q : ℝ) :
    ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ q * ENNReal.ofReal (r ^ q) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ q := by
  rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hr _)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) _),
    ← Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hr.le _)) hr.le]
  have hid : (r ^ (n + 1))⁻¹ * r = (r ^ n)⁻¹ := by
    rw [pow_succ, mul_inv_rev]
    field_simp
  rw [hid, ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hr _))]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem lintegral_enorm_rpow_eq_eLpNorm_pow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem eLpNorm_prod_le_of_section_bound {n : ℕ} {F : Space n × ℝ → ℂ}
    (hF : Continuous F) {ν : Measure ℝ} [SFinite ν] {p : ℝ} (hp : 0 < p)
    {B : ℝ≥0∞} (hb : ∀ᵐ t ∂ν, eLpNorm (fun x ↦ F (x, t)) (ENNReal.ofReal p) volume ≤ B) :
    eLpNorm F (ENNReal.ofReal p) (volume.prod ν) ≤ ν Set.univ ^ (1 / p) * B := by
  have hmeas : AEMeasurable (fun z ↦ ‖F z‖ₑ ^ p) (volume.prod ν) :=
    hF.measurable.enorm.aemeasurable.pow_const p
  have hi : (∫⁻ z, ‖F z‖ₑ ^ p ∂volume.prod ν) ≤ ν Set.univ * B ^ p := by
    rw [lintegral_prod_symm _ hmeas]
    calc
      _ ≤ ∫⁻ t, B ^ p ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hb] with t ht
        have hm : AEStronglyMeasurable (fun x : Space n ↦ F (x, t)) volume :=
          (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        rw [lintegral_enorm_rpow_eq_eLpNorm_pow hm hp]
        exact ENNReal.rpow_le_rpow ht hp.le
      _ = _ := by simp [mul_comm]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  calc
    _ ≤ (ν Set.univ * B ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem shortTime_annular_slab {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h r : ℝ, 0 < r → r ≤ h →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (C * r ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := shortTime_annular_bound hχ hc hzero
  refine ⟨C, hC, ?_⟩
  intro h r hr hrh f hcut
  have hh : 0 < h := lt_of_lt_of_le hr hrh
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpone : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hb' : ∀ᵐ t ∂volume.restrict (Set.Icc r (2 * r)),
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' : t / h ∈ Set.Icc (-2 : ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hh).mpr
        nlinarith [ht.1]
      · apply (div_le_iff₀ hh).mpr
        nlinarith [ht.2]
    simpa only [div_mul_cancel₀ _ hh.ne'] using
      hb h hh (t / h) ht' f f.integrable hcut _ hpone ENNReal.ofReal_ne_top
  have H := eLpNorm_prod_le_of_section_bound (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f) hp0 hb'
  have hv : volume.restrict (Set.Icc r (2 * r)) Set.univ = ENNReal.ofReal r := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    congr 1
    ring
  rw [hv, ENNReal.ofReal_rpow_of_pos hr] at H
  simpa only [timeSlabMeasure, ENNReal.ofReal_mul hC, mul_assoc, mul_comm, mul_left_comm] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- Weighted time integration maps a space-time `Lᵖ` bound to a spatial
`Lᵖ` bound. The dominating time density may be chosen once for every
radius of a thin shell. -/
theorem eLpNorm_of_weighted_time_domination {E : Type*} [TopologicalSpace E] [ENorm E]
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hκone : ∀ t, κ t ≤ 1)
    {F : Space n × ℝ → ℂ} (hF : Measurable F) {T : Space n → E}
    (hT : AEStronglyMeasurable T volume) {A : ℝ≥0∞}
    (hdom : ∀ x, ‖T x‖ₑ ≤ A * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) :
    eLpNorm T (ENNReal.ofReal p) volume ≤
      A * (∫⁻ t : ℝ, κ t) ^ ((p - 1) / p) *
        eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpoint (x : Space n) : ‖T x‖ₑ ^ p ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
    calc
      _ ≤ (A * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) ^ p :=
        ENNReal.rpow_le_rpow (hdom x) hp0.le
      _ = A ^ p * (∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ ≤ A ^ p * ((∫⁻ t : ℝ, κ t) ^ (p - 1) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p) := by
        apply mul_le_mul' le_rfl
        exact OAI.Analysis.Fourier.WavePackets.lintegral_weighted_rpow_le hκ
          (hF.comp (measurable_const.prodMk measurable_id)).enorm hp
      _ = _ := (mul_assoc _ _ _).symm
  have hi : (∫⁻ x : Space n, ‖T x‖ₑ ^ p) ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume := by
    calc
      _ ≤ ∫⁻ x : Space n, (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := lintegral_mono hpoint
      _ = (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
        apply lintegral_const_mul''
        exact ((hκ.comp measurable_snd).mul (hF.enorm.pow_const p)).lintegral_prod_right.aemeasurable
      _ ≤ (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, ‖F (x, t)‖ₑ ^ p := by
        apply mul_le_mul' le_rfl
        apply lintegral_mono
        intro x
        apply lintegral_mono
        intro t
        simpa only [one_mul] using mul_le_mul' (hκone t) (le_refl (‖F (x, t)‖ₑ ^ p))
      _ = _ := by rw [lintegral_prod _ (hF.enorm.pow_const p).aemeasurable]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  calc
    _ ≤ ((A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul]
      congr 2
      simp only [div_eq_mul_inv, one_mul]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
/-!
Scalar identities underlying Section `stein_square.tex`.
The integral below is the exact constant occurring after spatial Plancherel
and the change of variables `u = |ξ|²/r²` in the `p = 2` argument.
-/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory intervalIntegral

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The radius derivative of the Bochner--Riesz multiplier from `stein_square.tex`. -/

namespace OAI.Analysis.Fourier.SquareFunction

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The exact radius integral in the `p = 2` Stein square-function argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

open Set _root_.MeasureTheory
open scoped ENNReal

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Wave

/-- A Fourier multiplier on its natural L² domain; no boundedness of the
symbol is required. The domain condition is supplied explicitly. -/
def fourierMultiplierL2 {n : ℕ} (m : Space n → ℂ) (f : WaveL2 n)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hmf.toLp _)

/-- Plancherel for a multiplier on its natural domain, including unbounded
symbols such as the differentiated Bochner–Riesz multiplier. -/
theorem norm_sq_fourierMultiplierL2 {n : ℕ} (m : Space n → ℂ) (f : WaveL2 n)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    ‖fourierMultiplierL2 m f hmf‖ ^ 2 =
      ∫ ξ, ‖m ξ‖ ^ 2 * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
  unfold fourierMultiplierL2
  rw [LinearIsometryEquiv.norm_map, waveL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hmf.coeFn_toLp] with ξ hξ
  simp only [hξ, norm_mul, mul_pow]

theorem memLp_mul_bounded_symbol {n : ℕ} (m : Space n → ℂ)
    (hm : AEStronglyMeasurable m volume) (M : ℝ)
    (hM : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ M) (g : WaveL2 n) :
    MemLp (fun ξ ↦ m ξ * g ξ) 2 := by
  apply (Lp.memLp g).of_le_mul (c := M) (hm.mul (Lp.aestronglyMeasurable g))
  filter_upwards [hM] with ξ hξ
  simpa only [Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right hξ (norm_nonneg (g ξ))

end OAI.Analysis.Fourier.Wave
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open Set _root_.MeasureTheory
open scoped ENNReal

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

def radiusPhase (t s : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * s * t : ℝ) * Complex.I)

@[simp] theorem norm_radiusPhase (t s : ℝ) : ‖radiusPhase t s‖ = 1 := by
  simp [radiusPhase, Complex.norm_exp]

theorem measurable_radiusPhase (t : ℝ) : Measurable (radiusPhase t) := by
  unfold radiusPhase
  fun_prop

theorem radiusPhase_add (t a b : ℝ) :
    radiusPhase t (a + b) = radiusPhase t a * radiusPhase t b := by
  rw [radiusPhase, radiusPhase, radiusPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem radiusPhase_mul (t a b : ℝ) : radiusPhase t (a * b) = radiusPhase (a * t) b := by
  unfold radiusPhase
  congr 1
  push_cast
  ring

theorem fourier_eq_radiusPhase (φ : ℝ → ℂ) (t : ℝ) :
    𝓕 φ t = ∫ s, radiusPhase t s * φ s := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rfl

theorem integral_radius_shift_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (b δ : ℝ) :
    (∫ s, φ ((s - b) / δ)) = |δ| • ∫ s, φ s := by
  rw [integral_sub_right_eq_self (fun s => φ (s / δ)) b, Measure.integral_comp_div]

theorem integrable_radius_shift_dilate {φ : ℝ → ℂ} (hφ : Integrable φ)
    (b : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    Integrable (fun s => φ ((s - b) / δ)) :=
  (hφ.comp_div hδ).comp_sub_right b

/-- Fourier transformation of a translated and dilated radius cutoff. -/
theorem fourier_radius_shift_dilate (φ : ℝ → ℂ) (b t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    𝓕 (fun s => φ ((s - b) / δ)) t =
      (δ : ℂ) * radiusPhase t b * 𝓕 φ (δ * t) := by
  rw [fourier_eq_radiusPhase, fourier_eq_radiusPhase]
  have he (s : ℝ) : radiusPhase t s * φ ((s - b) / δ) =
      radiusPhase t b * (radiusPhase (δ * t) ((s - b) / δ) * φ ((s - b) / δ)) := by
    have hp : radiusPhase t s = radiusPhase t b * radiusPhase (δ * t) ((s - b) / δ) := by
      rw [← radiusPhase_mul, mul_div_cancel₀ _ hδ.ne', ← radiusPhase_add]
      congr 1
      ring
    rw [hp, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,
    integral_radius_shift_dilate (fun s => radiusPhase (δ * t) s * φ s) b δ, abs_of_pos hδ,
    Complex.real_smul]
  ring

section Superposition

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem fourier_integral_swap {G : ℝ × X → ℂ} (hG : Integrable G (volume.prod μ))
    (t : ℝ) :
    𝓕 (fun s => ∫ ξ, G (s, ξ) ∂μ) t = ∫ ξ, 𝓕 (fun s => G (s, ξ)) t ∂μ := by
  have ht : Integrable (fun z : ℝ × X => radiusPhase t z.1 * G z) (volume.prod μ) := by
    apply hG.mono
      (((measurable_radiusPhase t).comp measurable_fst).aestronglyMeasurable.mul
        hG.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by simp
  simp_rw [fourier_eq_radiusPhase, ← integral_const_mul]
  exact integral_integral_swap ht

def radiusSuperposition (φ : ℝ → ℂ) (δ : ℝ) (R : X → ℝ) (a : X → ℂ) (s : ℝ) : ℂ :=
  ∫ ξ, φ ((s - R ξ) / δ) * a ξ ∂μ

omit [SFinite μ] in
theorem integrable_radiusSuperposition_kernel (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    Integrable (fun z : X × ℝ => φ ((z.2 - R z.1) / δ) * a z.1) (μ.prod volume) := by
  have hm : Measurable (fun z : X × ℝ => φ ((z.2 - R z.1) / δ) * a z.1) :=
    (φ.continuous.measurable.comp
      ((measurable_snd.sub (hR.comp measurable_fst)).div_const δ)).mul
        (ham.comp measurable_fst)
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · exact Filter.Eventually.of_forall fun ξ =>
      (integrable_radius_shift_dilate (φ.integrable) (R ξ) hδ.ne').mul_const (a ξ)
  · have he (ξ : X) : (∫ s : ℝ, ‖φ ((s - R ξ) / δ) * a ξ‖) =
        (δ * ∫ s : ℝ, ‖φ s‖) * ‖a ξ‖ := by
      simp_rw [norm_mul]
      rw [integral_mul_const,
        integral_radius_shift_dilate (fun s : ℝ => ‖φ s‖) (R ξ) δ,
        abs_of_pos hδ, smul_eq_mul]
    simpa only [he] using ha.norm.const_mul (δ * ∫ s : ℝ, ‖φ s‖)

theorem integrable_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    Integrable (radiusSuperposition μ φ δ R a) :=
  (integrable_radiusSuperposition_kernel μ φ hδ hR ham ha).integral_prod_right

/-- The exact radius-Fourier identity underlying the thin-shell argument.
All integrals are ordinary Bochner integrals, and product integrability is proved. -/
theorem fourier_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) (t : ℝ) :
    𝓕 (radiusSuperposition μ φ δ R a) t =
      (δ : ℂ) * 𝓕 (φ : ℝ → ℂ) (δ * t) *
        ∫ ξ, radiusPhase t (R ξ) * a ξ ∂μ := by
  have hk : Integrable (fun z : ℝ × X => φ ((z.1 - R z.2) / δ) * a z.2)
      (volume.prod μ) :=
    (integrable_radiusSuperposition_kernel μ φ hδ hR ham ha).swap
  change 𝓕 (fun s => ∫ ξ, φ ((s - R ξ) / δ) * a ξ ∂μ) t = _
  rw [fourier_integral_swap μ hk]
  have he (ξ : X) : 𝓕 (fun s => φ ((s - R ξ) / δ) * a ξ) t =
      ((δ : ℂ) * 𝓕 (φ : ℝ → ℂ) (δ * t)) * (radiusPhase t (R ξ) * a ξ) := by
    rw [fourier_eq_radiusPhase]
    simp_rw [← mul_assoc]
    rw [integral_mul_const, ← fourier_eq_radiusPhase,
      fourier_radius_shift_dilate (φ : ℝ → ℂ) (R ξ) t hδ]
    ring
  simp_rw [he]
  exact integral_const_mul _ _

end Superposition

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

def spatialPhase {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)

@[simp] theorem norm_spatialPhase {n : ℕ} (x ξ : Space n) : ‖spatialPhase x ξ‖ = 1 := by
  simp [spatialPhase, Complex.norm_exp]

theorem continuous_spatialPhase {n : ℕ} (x : Space n) : Continuous (spatialPhase x) := by
  unfold spatialPhase
  fun_prop

theorem integrable_spatialPhase_mul {n : ℕ} (x : Space n) {a : Space n → ℂ}
    (ha : Integrable a) : Integrable (fun ξ => spatialPhase x ξ * a ξ) := by
  apply ha.mono ((continuous_spatialPhase x).aestronglyMeasurable.mul ha.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by simp

/-- Thin radial shell without the auxiliary smooth amplitude, in cycles frequency. -/
def thinShellCycles {n : ℕ} (φ : ℝ → ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) (s : ℝ) : ℂ :=
  𝓕⁻ (fun ξ : Space n => φ ((s - ‖ξ‖) / δ) * (𝓕 f) ξ) x

theorem thinShellCycles_eq_radiusSuperposition {n : ℕ} (φ : ℝ → ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    thinShellCycles φ δ f x =
      radiusSuperposition volume φ δ (fun ξ : Space n => ‖ξ‖)
        (fun ξ => spatialPhase x ξ * (𝓕 f) ξ) := by
  funext s
  rw [thinShellCycles, Real.fourierInv_eq', radiusSuperposition]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    simp only [spatialPhase, smul_eq_mul]
    ring

theorem radiusPhase_norm_eq_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    radiusPhase t ‖ξ‖ = OAI.Analysis.Fourier.Wave.wavePhase t ξ := by
  unfold radiusPhase OAI.Analysis.Fourier.Wave.wavePhase
  congr 1
  push_cast
  ring

theorem halfWaveIntegral_eq_spatialPhase {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x =
      ∫ ξ : Space n, radiusPhase t ‖ξ‖ * (spatialPhase x ξ * (𝓕 f) ξ) := by
  rw [OAI.Analysis.Fourier.Wave.halfWaveIntegral_eq_fourierInv, Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only
    rw [radiusPhase_norm_eq_wavePhase]
    simp only [spatialPhase, smul_eq_mul]
    change spatialPhase x ξ * (OAI.Analysis.Fourier.Wave.wavePhase t ξ * (𝓕 f) ξ) =
      OAI.Analysis.Fourier.Wave.wavePhase t ξ * (spatialPhase x ξ * (𝓕 f) ξ)
    ring

/-- Fourier transformation in the radius converts a thin shell exactly into
the half-wave propagator weighted by the Fourier transform of its cutoff. -/
theorem fourier_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) (t : ℝ) :
    𝓕 (thinShellCycles φ δ f x) t =
      (δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x := by
  rw [thinShellCycles_eq_radiusSuperposition]
  have ham : Measurable (fun ξ : Space n => spatialPhase x ξ * (𝓕 f) ξ) :=
    (continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable
  rw [fourier_radiusSuperposition volume φ hδ continuous_norm.measurable ham
    (integrable_spatialPhase_mul x (𝓕 f).integrable) t,
    ← halfWaveIntegral_eq_spatialPhase]
  rfl

theorem integrable_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (thinShellCycles φ δ f x) := by
  rw [thinShellCycles_eq_radiusSuperposition]
  exact integrable_radiusSuperposition volume φ hδ continuous_norm.measurable
    ((continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable)
    (integrable_spatialPhase_mul x (𝓕 f).integrable)

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Weighted time integration into a spatial square norm. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def timeDensity (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + |t|) ^ (-2 : ℝ))

theorem measurable_timeDensity : Measurable timeDensity := by
  unfold timeDensity
  fun_prop

theorem timeDensity_le_one (t : ℝ) : timeDensity t ≤ 1 := by
  change ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)

theorem lintegral_timeDensity_lt_top : (∫⁻ t : ℝ, timeDensity t) < ⊤ := by
  have hi : Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-2 : ℝ)) := by
    apply integrable_one_add_norm
    norm_num
  have hn : ∀ t : ℝ, 0 ≤ (1 + |t|) ^ (-2 : ℝ) := by intro t; positivity
  have hi' : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) := by
    simpa only [Real.norm_eq_abs] using hi
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mp hi'.hasFiniteIntegral

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- The compact family obtained by normalizing a Bessel potential on an
annulus. The parameter λ will be the reciprocal of the frequency scale. -/
def annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) (z : ℝ × Space n) : ℂ :=
  ((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) * χ z.2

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

theorem besselPotential_eq_annular_multiplier {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (f : Space n → ℂ)
    (hcut : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f x = h ^ (-σ) •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ annularSobolevSymbol χ σ (h, ξ)) h 0 f x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.besselPotential, OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul]
  rw [← angularInverse_smul_real]
  congr 1
  funext ξ
  by_cases hz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 0
  · simp [hz]
  rw [annularSobolevSymbol_scaling χ σ hh, hcut ξ hz, mul_one]
  simp only [Complex.real_smul]
  rw [Real.rpow_neg hh.le]
  have hn : h ^ σ ≠ 0 := (Real.rpow_pos_of_pos hh σ).ne'
  simp only [Complex.ofReal_inv]
  field_simp [hn]

theorem annular_besselPotential_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
      Integrable f → (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume ≤
        ENNReal.ofReal (C * h ^ (-σ)) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (contDiff_annularSobolevSymbol hχ hzero σ) (tsupport_annularSobolevSymbol χ σ)
  refine ⟨C, hC, ?_⟩
  intro h hh hone f hf hcut p hp hptop
  have heq : OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f = h ^ (-σ) •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ annularSobolevSymbol χ σ (h, ξ)) h 0 f :=
    funext (besselPotential_eq_annular_multiplier χ σ hh f hcut)
  rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.rpow_nonneg hh.le _)]
  calc
    _ ≤ ENNReal.ofReal (h ^ (-σ)) * (ENNReal.ofReal C * eLpNorm f p volume) :=
      mul_le_mul' le_rfl (hb h ⟨hh.le, hone⟩ h hh f hf p hp hptop)
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ac_rfl

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- The local-smoothing hypothesis on genuine annular data, with its Sobolev
norm replaced by the sharp positive-loss frequency power. -/
theorem localSmoothing_annular_unit (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := hls n hn p ε hp (Or.inl hε)
  obtain ⟨B, hB, hb⟩ := annular_besselPotential_bound hχ hc hzero (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)
  refine ⟨A * (B + 1), mul_pos hA (by linarith), ?_⟩
  intro h hh hone f hcut
  have hpone : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  calc
    _ ≤ ENNReal.ofReal A * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) f)
        (ENNReal.ofReal p) volume := (ha f).2.2
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume) :=
      mul_le_mul' le_rfl (hb h hh hone f f.integrable hcut _ hpone ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal (A * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
      rw [ENNReal.ofReal_mul (mul_nonneg hA.le hB),
        ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hA.le]
      ac_rfl
    _ ≤ _ := by gcongr; linarith

/-- The exact rescaled annular estimate on a positive dyadic time slab. -/
theorem localSmoothing_annular_slab (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h r : ℝ, 0 < h → h ≤ r →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (C * r ^ (1 / p) * (h / r) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_annular_unit hls hn hχ hc hzero hp hε
  refine ⟨C, hC, ?_⟩
  intro h r hh hhr f hcut
  have hr : 0 < r := lt_of_lt_of_le hh hhr
  let g := schwartzDilate r hr.ne' f
  have hcutg : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ ≠ 0 → χ ((h / r) • ξ) = 1 := by
    intro ξ hξ
    have hnz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (r⁻¹ • ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (r • x)) ξ = 0
      rw [angularFourier_dilate f hr, hz, smul_zero]
    simpa only [smul_smul, div_eq_mul_inv] using hcut (r⁻¹ • ξ) hnz
  have hg := hb (h / r) (div_pos hh hr) ((div_le_one hr).mpr hhr) g hcutg
  have heq : (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 g z.1) =
      (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (r * z.2) f (r • z.1)) := by
    funext z
    exact halfWaveIntegral_dilate f hr z.2 z.1
  rw [heq, eLpNorm_spacetime_dilate _ (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable _ hr,
    eLpNorm_schwartzDilate f _ hr] at hg
  simp only [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] at hg
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p)
  have hD : D ≠ 0 := by dsimp [D] <;> positivity
  have hDt : D ≠ ⊤ := by dsimp [D]; finiteness
  apply (ENNReal.mul_le_mul_iff_right hD hDt).mp
  calc
    _ ≤ ENNReal.ofReal (C * (h / r) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        (ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) := hg
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)),
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le]
      rw [← spacetime_dilation_factor hr (1 / p)]
      dsimp [D]
      ac_rfl

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def weightedTimeFunction {n : ℕ} (M : ℝ) (F : Space n × ℝ → ℂ) (z : Space n × ℝ) : ℂ :=
  (1 + |z.2|) ^ (-M) • F z

theorem continuous_weightedTimeFunction {n : ℕ} (M : ℝ) {F : Space n × ℝ → ℂ}
    (hF : Continuous F) : Continuous (weightedTimeFunction M F) := by
  unfold weightedTimeFunction
  change Continuous ((fun z : Space n × ℝ ↦ (1 + |z.2|) ^ (-M)) • F)
  apply Continuous.smul _ hF
  apply Continuous.rpow_const (by fun_prop)
  intro z
  exact Or.inl (by positivity)

theorem weightedTimeFunction_slab_bound {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Continuous F)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (p : ℝ≥0∞) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      ENNReal.ofReal ((1 + r) ^ (-M)) * eLpNorm F p (timeSlabMeasure n r) := by
  have hmem : ∀ᵐ z : Space n × ℝ ∂timeSlabMeasure n r, z.2 ∈ Set.Icc r (2 * r) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
  have hcomp : eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      eLpNorm (((1 + r) ^ (-M)) • F) p (timeSlabMeasure n r) := by
    apply eLpNorm_mono_ae
    filter_upwards [hmem] with z hz
    have hbase : 1 + r ≤ 1 + |z.2| := add_le_add le_rfl (hz.1.trans (le_abs_self _))
    have hb := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1 + r) hbase (neg_nonpos.mpr hM)
    simp only [weightedTimeFunction, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + |z.2|) (-M)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + r) (-M))]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  simpa only [eLpNorm_const_smul,
    Real.enorm_eq_ofReal (Real.rpow_nonneg (by linarith : 0 ≤ 1 + r) (-M))] using hcomp

theorem weighted_small_slab_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {M r q σ : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hrone : r ≤ 1) {p : ℝ≥0∞} {B : ℝ≥0∞}
    (hb : eLpNorm F p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q * (max 1 r) ^ σ) * B) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q) * B := by
  have hw : ENNReal.ofReal ((1 + r) ^ (-M)) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hM)
  simp only [max_eq_left hrone, Real.one_rpow, mul_one] at hb
  exact (weightedTimeFunction_slab_bound F hF hM hr p).trans
    (by simpa only [one_mul] using mul_le_mul' hw hb)

theorem weighted_large_slab_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {M r q σ : ℝ} (hM : 0 ≤ M) (hrone : 1 ≤ r) {p : ℝ≥0∞} {B : ℝ≥0∞}
    (hb : eLpNorm F p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q * (max 1 r) ^ σ) * B) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      ENNReal.ofReal (r ^ (q + σ - M)) * B := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hrone
  have hw : ENNReal.ofReal ((1 + r) ^ (-M)) ≤ ENNReal.ofReal (r ^ (-M)) := by
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_nonpos hr (by linarith) (neg_nonpos.mpr hM)
  simp only [max_eq_right hrone, ← Real.rpow_add hr] at hb
  refine (weightedTimeFunction_slab_bound F hF hM hr p).trans ((mul_le_mul' hw hb).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  congr 3
  ring

theorem localSmoothing_all_positive_slabs (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal ((C * r ^ (1 / p) * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        (max 1 r) ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_annular_slab hls hn hχ hc hzero hp hε
  obtain ⟨B, hB, hb⟩ := shortTime_annular_slab hχ hc hzero (show 1 ≤ p by linarith)
  refine ⟨A + B + 1, by linarith, ?_⟩
  intro h r hh hone hr f hcut
  let σ := OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε
  have hσ : 0 ≤ σ := add_nonneg (le_max_left _ _) hε.le
  by_cases hhr : h ≤ r
  · refine (ha h r hh hhr f hcut).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    change A * r ^ (1 / p) * (h / r) ^ (-σ) ≤
      (A + B + 1) * r ^ (1 / p) * h ^ (-σ) * (max 1 r) ^ σ
    rw [Real.div_rpow hh.le hr.le, Real.rpow_neg hr.le, div_inv_eq_mul]
    calc
      _ = A * r ^ (1 / p) * h ^ (-σ) * r ^ σ := by ring
      _ ≤ _ := by gcongr; linarith; exact le_max_right 1 r
  · refine (hb h r hr (le_of_not_ge hhr) f hcut).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hrone : r ≤ 1 := (le_of_not_ge hhr).trans hone
    have hpow : 1 ≤ h ^ (-σ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hone (neg_nonpos.mpr hσ)
    change B * r ^ (1 / p) ≤ (A + B + 1) * r ^ (1 / p) * h ^ (-σ) * (max 1 r) ^ σ
    rw [max_eq_left hrone, Real.one_rpow, mul_one]
    calc
      _ ≤ (A + B + 1) * r ^ (1 / p) := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def smallTimeRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
def largeTimeRadius (k : ℕ) : ℝ := (2 : ℝ) ^ k

theorem positive_time_dyadic_cover :
    Ioi (0 : ℝ) ⊆ (⋃ k : ℕ, Icc (smallTimeRadius k) (2 * smallTimeRadius k)) ∪
      (⋃ k : ℕ, Icc (largeTimeRadius k) (2 * largeTimeRadius k)) := by
  intro t ht
  by_cases hone : t ≤ 1
  · obtain ⟨k, hk⟩ := exists_nat_pow_near_of_lt_one ht hone
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    apply Or.inl
    refine mem_iUnion.mpr ⟨k, ?_⟩
    have hid : 2 * smallTimeRadius k = (1 / 2 : ℝ) ^ k := by
      simp only [smallTimeRadius, pow_succ]
      ring
    rw [hid]
    exact ⟨hk.1.le, hk.2⟩
  · obtain ⟨k, hk⟩ := exists_nat_pow_near (le_of_not_ge hone) (show (1 : ℝ) < 2 by norm_num)
    apply Or.inr
    refine mem_iUnion.mpr ⟨k, ?_⟩
    exact ⟨hk.1, by simpa [largeTimeRadius, pow_succ, mul_comm] using hk.2.le⟩

theorem lintegral_positive_le_dyadic (G : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), G t) ≤
      (∑' k : ℕ, ∫⁻ t in Icc (smallTimeRadius k) (2 * smallTimeRadius k), G t) +
      (∑' k : ℕ, ∫⁻ t in Icc (largeTimeRadius k) (2 * largeTimeRadius k), G t) := by
  exact (lintegral_mono_set positive_time_dyadic_cover).trans
    ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)))

theorem dyadic_time_moment_bound (G : ℝ → ℝ≥0∞) (B a : ℝ≥0∞)
    (hsmall : ∀ k : ℕ, (∫⁻ t in Icc (smallTimeRadius k) (2 * smallTimeRadius k), G t) ≤
      B * (1 / 2 : ℝ≥0∞) ^ (k + 1))
    (hlarge : ∀ k : ℕ, (∫⁻ t in Icc (largeTimeRadius k) (2 * largeTimeRadius k), G t) ≤ B * a ^ k) :
    (∫⁻ t in Ioi (0 : ℝ), G t) ≤
      B * ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, a ^ k)) := by
  refine (lintegral_positive_le_dyadic G).trans ?_
  calc
    _ ≤ (∑' k : ℕ, B * (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, B * a ^ k) :=
      add_le_add (ENNReal.tsum_le_tsum hsmall) (ENNReal.tsum_le_tsum hlarge)
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add]

theorem time_section_moment_eq {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {ν : Measure ℝ} [SFinite ν] {p : ℝ} (hp : 0 < p) :
    (∫⁻ t, ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p ∂volume ∂ν) =
      eLpNorm F (ENNReal.ofReal p) (volume.prod ν) ^ p := by
  rw [← lintegral_prod_symm _ (hF.measurable.enorm.aemeasurable.pow_const p)]
  exact lintegral_enorm_rpow_eq_eLpNorm_pow hF.aestronglyMeasurable hp

theorem slab_moment_of_norm_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {p r e : ℝ} (hp : 0 < p) (hr : 0 < r) {B : ℝ≥0∞}
    (hb : eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ e) * B) :
    (∫⁻ t in Icc r (2 * r), ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p) ≤
      ENNReal.ofReal (r ^ (e * p)) * B ^ p := by
  rw [time_section_moment_eq hF hp]
  calc
    _ ≤ (ENNReal.ofReal (r ^ e) * B) ^ p := ENNReal.rpow_le_rpow hb hp.le
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr e), ← Real.rpow_mul hr.le]

theorem dyadic_norm_bounds_imply_positive_moment {n : ℕ} {F : Space n × ℝ → ℂ}
    (hF : Continuous F) {p : ℝ} (hp : 0 < p) (e : ℝ) (B : ℝ≥0∞)
    (hsmall : ∀ k : ℕ, eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n (smallTimeRadius k)) ≤
      ENNReal.ofReal ((smallTimeRadius k) ^ (1 / p)) * B)
    (hlarge : ∀ k : ℕ, eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n (largeTimeRadius k)) ≤
      ENNReal.ofReal ((largeTimeRadius k) ^ e) * B) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p) ≤
      B ^ p * ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) +
        (∑' k : ℕ, (ENNReal.ofReal (2 ^ (e * p))) ^ k)) := by
  apply dyadic_time_moment_bound
  · intro k
    have hr : 0 < smallTimeRadius k := by unfold smallTimeRadius; positivity
    have H := slab_moment_of_norm_bound hF hp hr (hsmall k)
    rw [one_div_mul_cancel hp.ne', Real.rpow_one] at H
    have hc : ENNReal.ofReal (smallTimeRadius k) = (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
      rw [smallTimeRadius, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hc] at H
    simpa only [mul_comm] using H
  · intro k
    have hr : 0 < largeTimeRadius k := by unfold largeTimeRadius; positivity
    have H := slab_moment_of_norm_bound hF hp hr (hlarge k)
    have heq : (largeTimeRadius k) ^ (e * p) = (2 ^ (e * p) : ℝ) ^ k := by
      rw [largeTimeRadius, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 ^ (e * p))] at H
    simpa only [mul_comm] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def positiveTimeMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Ioi 0))

theorem positive_weighted_bound_from_slabs {p σ M : ℝ}
    (hp : 0 < p) (hσ : 0 ≤ σ) (hM : 1 / p + σ < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ F : Space n × ℝ → ℂ, Continuous F → ∀ B : ℝ≥0∞,
      (∀ r : ℝ, 0 < r → eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
        ENNReal.ofReal (r ^ (1 / p) * (max 1 r) ^ σ) * B) →
      eLpNorm (weightedTimeFunction M F) (ENNReal.ofReal p) (positiveTimeMeasure n) ≤
        ENNReal.ofReal C * B := by
  let e : ℝ := 1 / p + σ - M
  have he : e < 0 := sub_neg.mpr hM
  have hM0 : 0 ≤ M := by have := one_div_pos.mpr hp; linarith
  let a : ℝ≥0∞ := ENNReal.ofReal (2 ^ (e * p))
  have ha : a < 1 := by
    apply ENNReal.ofReal_lt_one.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_neg_of_pos he hp)
  let D : ℝ≥0∞ := (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, a ^ k)
  have hsmall : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) < ⊤ := by
    simp only [pow_succ, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr (by norm_num)) (by norm_num)
  have hD : D < ⊤ := ENNReal.add_lt_top.mpr ⟨hsmall, tsum_geometric_lt_top.mpr ha⟩
  let S : ℝ≥0∞ := D ^ (1 / p)
  have hS : S ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hD.ne).ne
  have hSb : S ≤ ENNReal.ofReal (S.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hS]
    exact ENNReal.ofReal_le_ofReal (by simp)
  refine ⟨S.toReal + 1, by positivity, ?_⟩
  intro n F hF B hb
  have hWF := continuous_weightedTimeFunction M hF
  have H := dyadic_norm_bounds_imply_positive_moment hWF hp e B
    (fun k ↦ weighted_small_slab_bound hF hM0
      (by unfold smallTimeRadius; positivity)
      (by unfold smallTimeRadius; exact pow_le_one₀ (by norm_num) (by norm_num))
      (hb _ (by unfold smallTimeRadius; positivity)))
    (fun k ↦ weighted_large_slab_bound hF hM0
      (by unfold largeTimeRadius; exact one_le_pow₀ (by norm_num))
      (hb _ (by unfold largeTimeRadius; positivity)))
  rw [time_section_moment_eq hWF hp] at H
  have Hn := ENNReal.rpow_le_rpow H (show 0 ≤ 1 / p by positivity)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at Hn
  change eLpNorm (weightedTimeFunction M F) (ENNReal.ofReal p) (positiveTimeMeasure n) ≤ B * S at Hn
  exact Hn.trans ((mul_le_mul' (le_refl B) hSb).trans_eq (mul_comm B _))

theorem localSmoothing_positive_weighted (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (positiveTimeMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_all_positive_slabs hls hn hχ hc hzero hp hε
  have hp0 : 0 < p := by linarith
  have hσ : 0 ≤ OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε := add_nonneg (le_max_left _ _) hε.le
  obtain ⟨D, hD, hd⟩ := positive_weighted_bound_from_slabs hp0 hσ hM
  refine ⟨D * A, mul_pos hD hA, ?_⟩
  intro h hh hone f hcut
  have hf := OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f
  have HB := hd n _ hf
    (ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume)
  have HS : ∀ r : ℝ, 0 < r →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (r ^ (1 / p) * (max 1 r) ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) *
        (ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume) := by
    intro r hr
    convert ha h r hh hone hr f hcut using 1
    all_goals try with_reducible_and_instances rfl
    simp only [ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_mul (mul_nonneg hA.le (Real.rpow_nonneg hr.le _)),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg hh.le _)), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    ac_rfl
  have H := HB HS
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  rw [ENNReal.ofReal_mul (mul_nonneg hD.le hA.le), ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_mul hA.le]
  ac_rfl

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem angularFourier_conj {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ conj (f x)) ξ = conj (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (-ξ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← Complex.exp_conj]

theorem angularInverse_conj {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ conj (g ξ)) x = conj (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (-x)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp [← Complex.exp_conj]

theorem angularInverse_neg {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ g (-ξ)) x = OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (-x) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  congr 1
  have h := integral_neg_eq_self (fun ξ : Space n ↦
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g (-ξ)) volume
  simpa only [neg_neg, inner_neg_right, inner_neg_left] using h.symm

theorem halfWaveIntegral_conj {n : ℕ} (f : Space n → ℂ) (t : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (fun y ↦ conj (f y)) x = conj (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (-t) f x) := by
  let g : Space n → ℂ := fun ξ ↦ Complex.exp (-Complex.I * ((-t) * ‖ξ‖ : ℝ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have heq : (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ conj (f y)) ξ) = (fun ξ ↦ conj (g (-ξ))) := by
    funext ξ
    rw [angularFourier_conj]
    simp [g, ← Complex.exp_conj]
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, heq, angularInverse_conj, angularInverse_neg, neg_neg]
  rfl

def schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem schwartzConj_apply {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    schwartzConj f x = conj (f x) := rfl

theorem eLpNorm_schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (schwartzConj f) p volume = eLpNorm f p volume :=
  eLpNorm_conj (f : Space n → ℂ) p volume

def negativeTimeMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Iio 0))

theorem map_positive_time_neg :
    Measure.map (fun t : ℝ ↦ -t) (volume.restrict (Set.Ioi 0)) = volume.restrict (Set.Iio 0) := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext t; simp
  rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Iio]
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)]

theorem map_positiveTimeMeasure_reflect (n : ℕ) :
    Measure.map (fun z : Space n × ℝ ↦ (z.1, -z.2)) (positiveTimeMeasure n) =
      negativeTimeMeasure n := by
  change Measure.map (Prod.map id (fun t : ℝ ↦ -t))
    (volume.prod (volume.restrict (Set.Ioi 0))) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
    map_positive_time_neg]
  rfl

theorem eLpNorm_time_reflect {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F) (p : ℝ≥0∞) :
    eLpNorm (fun z : Space n × ℝ ↦ F (z.1, -z.2)) p (positiveTimeMeasure n) =
      eLpNorm F p (negativeTimeMeasure n) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (z.1, -z.2)) (positiveTimeMeasure n) :=
    (by fun_prop : Measurable (fun z : Space n × ℝ ↦ (z.1, -z.2))).aemeasurable
  have H := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_positiveTimeMeasure_reflect] at H
  exact H

theorem eLpNorm_weighted_schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) (M : ℝ) (p : ℝ≥0∞) :
    eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (schwartzConj f) z.1))
      p (positiveTimeMeasure n) =
    eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
      p (negativeTimeMeasure n) := by
  have heq : weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (schwartzConj f) z.1) =
      conj (fun z : Space n × ℝ ↦ weightedTimeFunction M
        (fun q : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral q.2 f q.1) (z.1, -z.2)) := by
    funext z
    change (1 + |z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (fun y ↦ conj (f y)) z.1 = _
    rw [halfWaveIntegral_conj]
    simp [weightedTimeFunction, Complex.real_smul]
  rw [heq, eLpNorm_conj, eLpNorm_time_reflect _
    (continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)).measurable]

theorem localSmoothing_negative_weighted (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (negativeTimeMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hχ' : ContDiff ℝ ∞ (fun ξ : Space n ↦ χ (-ξ)) := hχ.comp contDiff_neg
  have hc' : HasCompactSupport (fun ξ : Space n ↦ χ (-ξ)) := by
    simpa only [neg_one_smul] using hc.comp_smul (show (-1 : ℝ) ≠ 0 by norm_num)
  have hz' : (0 : Space n) ∉ tsupport (fun ξ : Space n ↦ χ (-ξ)) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have H := (notMem_tsupport_iff_eventuallyEq.mp hzero).comp_tendsto
      (show Filter.Tendsto (fun ξ : Space n ↦ -ξ) (𝓝 0) (𝓝 0) by
        simpa only [neg_zero] using continuous_neg.tendsto (0 : Space n))
    exact H
  obtain ⟨C, hC, hb⟩ := localSmoothing_positive_weighted hls hn hχ' hc' hz' hp hε hM
  refine ⟨C, hC, ?_⟩
  intro h hh hone f hcut
  have hcut' : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (schwartzConj f) ξ ≠ 0 → χ (-(h • ξ)) = 1 := by
    intro ξ hξ
    have hfξ : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (-ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ conj (f x)) ξ = 0
      rw [angularFourier_conj, hz, map_zero]
    simpa only [smul_neg] using hcut (-ξ) hfξ
  have H := hb h hh hone (schwartzConj f) hcut'
  rwa [eLpNorm_weighted_schwartzConj, eLpNorm_schwartzConj] at H

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem eLpNorm_add_measure_le_real {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f (μ + ν))
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm f (ENNReal.ofReal p) (μ + ν) ≤
      eLpNorm f (ENNReal.ofReal p) μ + eLpNorm f (ENNReal.ofReal p) ν := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm := hf.mono_measure (Measure.le_add_right (le_refl μ))
  have hn := hf.mono_measure (Measure.le_add_left (le_refl ν))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one hp0).mpr hp)

theorem positiveTimeMeasure_add_negativeTimeMeasure (n : ℕ) :
    positiveTimeMeasure n + negativeTimeMeasure n =
      (volume : Measure (Space n)).prod (volume : Measure ℝ) := by
  unfold positiveTimeMeasure negativeTimeMeasure
  rw [← Measure.prod_add, restrict_Iio_eq_restrict_Iic]
  simpa only [Set.compl_Ioi] using congrArg ((volume : Measure (Space n)).prod)
    (Measure.restrict_add_restrict_compl (μ := (volume : Measure ℝ)) measurableSet_Ioi)

/-- Positive-loss local smoothing gives the weighted all-time annular estimate.
The time decay exponent only needs to exceed the Sobolev loss plus `1/p`. -/
theorem localSmoothing_weighted_all_time (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      MemLp (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_positive_weighted hls hn hχ hc hzero hp hε hM
  obtain ⟨B, hB, hb⟩ := localSmoothing_negative_weighted hls hn hχ hc hzero hp hε hM
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro h hh hone f hcut
  have hF := continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)
  have H : eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
      (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal ((A + B) * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    rw [← positiveTimeMeasure_add_negativeTimeMeasure n]
    refine (eLpNorm_add_measure_le_real hF.aestronglyMeasurable (by linarith : 1 ≤ p)).trans ?_
    refine (add_le_add (ha h hh hone f hcut) (hb h hh hone f hcut)).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hA.le (Real.rpow_nonneg hh.le _))
      (mul_nonneg hB.le (Real.rpow_nonneg hh.le _)), ← add_mul]
  refine ⟨⟨hF.aestronglyMeasurable, ?_⟩, H⟩
  exact H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem continuous_radiusSuperposition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) {R : X → ℝ}
    (hR : Measurable R) {a : X → ℂ} (ha : Integrable a μ) :
    Continuous (OAI.Analysis.Fourier.SquareFunction.radiusSuperposition μ φ δ R a) := by
  let B := SchwartzMap.seminorm ℝ 0 0 φ
  have hm (s : ℝ) : AEStronglyMeasurable (fun ξ ↦ φ ((s - R ξ) / δ) * a ξ) μ :=
    (φ.continuous.measurable.comp ((measurable_const.sub hR).div_const δ)).aestronglyMeasurable.mul
      ha.aestronglyMeasurable
  have hb (s : ℝ) (ξ : X) : ‖φ ((s - R ξ) / δ) * a ξ‖ ≤ B * ‖a ξ‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ B * ‖a ξ‖)
  · exact Filter.Eventually.of_forall hm
  · exact Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall (hb t)
  · exact ha.norm.const_mul B
  · exact Filter.Eventually.of_forall fun ξ ↦
      ((φ.continuous.comp ((continuous_id.sub continuous_const).div_const δ)).mul
        continuous_const).tendsto s

theorem norm_halfWaveIntegral_le_fourierL1 {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    (t : ℝ) (x : Space n) :
    ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ≤ ∫ ξ : Space n, ‖(𝓕 f) ξ‖ := by
  rw [OAI.Analysis.Fourier.SquareFunction.halfWaveIntegral_eq_spatialPhase]
  apply norm_integral_le_of_norm_le (𝓕 f).integrable.norm
  exact Filter.Eventually.of_forall fun ξ ↦ by
    simp [OAI.Analysis.Fourier.SquareFunction.radiusPhase, OAI.Analysis.Fourier.SquareFunction.spatialPhase, Complex.norm_exp]

theorem integrable_fourierCutoff_dilate (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ ↦ (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)) := by
  simpa only [sub_zero, div_inv_eq_mul, mul_comm] using
    OAI.Analysis.Fourier.SquareFunction.integrable_radius_shift_dilate (𝓕 φ : SchwartzMap ℝ ℂ).integrable 0 (inv_ne_zero hδ.ne')

theorem continuous_time_halfWave {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Continuous (fun t : ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hc : Continuous (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral (n := n) f
  have hg : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
  have H := hc.comp hg
  simpa only [Function.comp_def] using H

theorem integrable_time_weight_mul_halfWave {n : ℕ} {a : ℝ → ℂ} (ha : Integrable a)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (fun t : ℝ ↦ a t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ a t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) volume :=
    ha.aestronglyMeasurable.mul (continuous_time_halfWave f x).aestronglyMeasurable
  apply (ha.norm.mul_const (∫ ξ : Space n, ‖(𝓕 f : SchwartzMap (Space n) ℂ) ξ‖)).mono' hm
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_halfWaveIntegral_le_fourierL1 (n := n) f t x) (norm_nonneg _)

theorem integrable_fourierCutoff_mul_halfWave {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (fun t : ℝ ↦ (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) :=
  integrable_time_weight_mul_halfWave (integrable_fourierCutoff_dilate φ hδ) f x

theorem continuous_fourierInv_of_integrable {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have he : 𝓕⁻ g = (fun x : Space n ↦ 𝓕 g (-x)) :=
    funext (Real.fourierInv_eq_fourier_neg g)
  rw [he]
  have H := hc.comp (continuous_neg : Continuous (fun x : Space n ↦ -x))
  simpa only [Function.comp_def] using H

theorem integrable_thinShellCycles_symbol {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (s : ℝ) :
    Integrable (fun ξ : Space n ↦ φ ((s - ‖ξ‖) / δ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  have hc : Continuous (fun ξ : Space n ↦ φ ((s - ‖ξ‖) / δ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
    fun_prop
  apply ((𝓕 f : SchwartzMap (Space n) ℂ).integrable.norm.const_mul
    (SchwartzMap.seminorm ℝ 0 0 φ)).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)

theorem continuous_thinShellCycles_space {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (s : ℝ) :
    Continuous (fun x : Space n ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s) :=
  continuous_fourierInv_of_integrable (integrable_thinShellCycles_symbol φ δ f s)

/-- An exact wave-superposition formula for a thin radial multiplier.
The radius and the temporal variable use the cycles Fourier convention. -/
theorem thinShellCycles_eq_wave_integral {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) (s : ℝ) :
    OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s =
      ∫ t : ℝ, Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I) *
        ((δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hc : Continuous (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x) := by
    rw [OAI.Analysis.Fourier.SquareFunction.thinShellCycles_eq_radiusSuperposition]
    exact continuous_radiusSuperposition volume φ δ continuous_norm.measurable
      (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_mul x (𝓕 f).integrable)
  have hfour : 𝓕 (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x) =
      fun t : ℝ ↦ (δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x :=
    funext (OAI.Analysis.Fourier.SquareFunction.fourier_thinShellCycles φ hδ f x)
  have hi : Integrable (𝓕 (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x)) := by
    rw [hfour]
    simpa only [mul_assoc] using
      (integrable_fourierCutoff_mul_halfWave φ hδ f x).const_mul (δ : ℂ)
  rw [← (OAI.Analysis.Fourier.SquareFunction.integrable_thinShellCycles φ hδ f x).fourierInv_fourier_eq hi hc.continuousAt,
    hfour, Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The actual mixed spatial-Lᵖ/radius-L² norm of the thin shell. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The mixed thin-shell bound obtained from Euclidean local smoothing. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem measurable_weightedTime_slice {n : ℕ} (f : SchwartzMap (Space n) ℂ) (M : ℝ)
    (x : Space n) : Measurable (fun t : ℝ ↦
      weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) (x, t)) := by
  have hc := continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral (n := n) f)
  have hg : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
  have H := hc.comp hg
  simpa only [Function.comp_def] using H.measurable

theorem enorm_weightedTimeFunction {n : ℕ} (M : ℝ) (F : Space n × ℝ → ℂ)
    (x : Space n) (t : ℝ) :
    ‖weightedTimeFunction M F (x, t)‖ₑ =
      ENNReal.ofReal ((1 + |t|) ^ (-M)) * ‖F (x, t)‖ₑ := by
  have hw : 0 ≤ (1 + |t|) ^ (-M) := Real.rpow_nonneg (by positivity) _
  simp only [weightedTimeFunction, enorm_smul, Real.enorm_eq_ofReal hw]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- A smooth annular cutoff, applied in the manuscript's angular-frequency convention. -/
def annularProject {n : ℕ} (χ : Space n → ℂ) (h : ℝ) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ))) f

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

theorem annularProject_support_cutoff {n : ℕ} {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (hψ : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1) :
    ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (annularProject χ h f) ξ ≠ 0 → ψ (h • ξ) = 1 := by
  intro ξ hξ
  rw [angularFourier_annularProject hχ hc hh f] at hξ
  exact hψ (h • ξ) (mul_ne_zero_iff.mp hξ).1

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! A smooth annular projection makes the mixed thin-shell estimate apply
to every Schwartz input, with no Fourier-support condition on that input. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Exact Plancherel energy for the thin-shell square function. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The concrete radius Hilbert space on `[1,2]`, with its unnormalized
Lebesgue measure. Continuous radius functions map into it contractively. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

abbrev RadiusInterval := Icc (1 : ℝ) 2

noncomputable def radiusMeasure : Measure RadiusInterval :=
  (volume : Measure ℝ).comap Subtype.val

theorem radiusMeasure_univ : radiusMeasure univ = 1 := by
  let := Measure.Subtype.measureSpace (p := fun r : ℝ => r ∈ Icc (1 : ℝ) 2)
  change (volume : Measure RadiusInterval) univ = 1
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  norm_num

instance radiusMeasure_isFinite : IsFiniteMeasure radiusMeasure where
  measure_univ_lt_top := by rw [radiusMeasure_univ]; exact ENNReal.one_lt_top

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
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

/-- Tonelli evaluation of the weighted integral of truncated first moments. -/
theorem lintegral_weighted_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {q : ℝ} (hq : -1 < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (1 / (q + 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ (q + 2) ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | z.2 < f z.1}.indicator
    (fun z => ENNReal.ofReal (f z.1) * ENNReal.ofReal z.2 ^ q)
  have hF : Measurable F :=
    ((hf.comp measurable_fst).ennreal_ofReal.mul
      (measurable_snd.ennreal_ofReal.pow_const q)).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ q := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ q) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ hf.ennreal_ofReal]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (q + 1)) * ENNReal.ofReal (f x) ^ (q + 2) := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
      (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ q) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_power_Ioo (hfn x) hq]
    have hq1 : 0 < q + 1 := by linarith
    have hq2 : 0 ≤ q + 2 := by linarith
    rw [ENNReal.ofReal_div_of_pos hq1, ← ENNReal.ofReal_rpow_of_nonneg (hfn x) hq1.le,
      ENNReal.ofReal_div_of_pos hq1, ENNReal.ofReal_one]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have he : ENNReal.ofReal (f x) ^ (q + 2) =
        ENNReal.ofReal (f x) ^ (q + 1) * ENNReal.ofReal (f x) := by
      simpa only [show q + 1 + 1 = q + 2 by ring, ENNReal.rpow_one] using
        (ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (f x))
          (q + 1) 1 hq1.le zero_le_one)
    rw [he, one_mul]
    ac_rfl
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x, t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const _)

/-- The strong-type conclusion from the truncated weak estimate.  This is the
layer-cake step for the Hardy--Littlewood maximal operator; the geometric
covering argument is deliberately not included among this lemma's conclusions. -/
theorem power_moment_le_of_truncated_weak_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {u f : X → ℝ} (hu : Measurable u) (hf : Measurable f)
    (hun : ∀ x, 0 ≤ u x) (hfn : ∀ x, 0 ≤ f x)
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hweak : ∀ t > 0, μ {x | t < u x} ≤
      ENNReal.ofReal C / ENNReal.ofReal t *
        ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      ENNReal.ofReal (C * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < u x} *
        ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) :=
      lintegral_power_layercake μ hu hun hp0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal C * ENNReal.ofReal p) *
        ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) *
          ENNReal.ofReal t ^ (p - 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have he : ENNReal.ofReal t ^ (p - 2) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t := by
        simpa only [show p - 1 - 1 = p - 2 by ring, ENNReal.rpow_one] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 1
            (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
      calc
        _ ≤ (ENNReal.ofReal C / ENNReal.ofReal t *
              ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) *
              ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) :=
          by gcongr; exact hweak t ht
        _ = _ := by rw [he]; simp only [div_eq_mul_inv]; ac_rfl
    _ = (ENNReal.ofReal C * ENNReal.ofReal p) *
        (ENNReal.ofReal (1 / (p - 1)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        lintegral_weighted_tail μ hf hfn (by linarith : -1 < p - 2)]
      simp only [show p - 2 + 1 = p - 1 by ring, show p - 2 + 2 = p by ring]
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_mul (mul_nonneg hC hp0.le)]
      congr 2
      ring

/-- The geometric weak-type estimate.  Vitali's disjoint subfamily controls the
union of any bounded-radius family of balls by their integral averages. -/
theorem measure_ball_union_le_of_integral
    {X I : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (s : Set I) (c : I → X) (r : I → ℝ)
    (R : ℝ) (hr0 : ∀ i ∈ s, 0 < r i) (hrR : ∀ i ∈ s, r i ≤ R)
    {D a : ℝ≥0∞}
    (hdbl : ∀ i ∈ s, μ (Metric.ball (c i) (5 * r i)) ≤ D * μ (Metric.ball (c i) (r i)))
    (havg : ∀ i ∈ s, μ (Metric.ball (c i) (r i)) ≤
      a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) :
    μ (⋃ i ∈ s, Metric.ball (c i) (r i)) ≤ D * a * ∫⁻ x, f x ∂μ := by
  obtain ⟨u, hus, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      s c r R hrR 5 (by norm_num)
  have huc : u.Countable := hdisj.countable_of_isOpen
    (fun i hi => Metric.isOpen_ball)
    (fun i hi => ⟨c i, Metric.mem_ball_self (hr0 i (hus hi))⟩)
  let : Countable u := huc.to_subtype
  have hsub : (⋃ i ∈ s, Metric.ball (c i) (r i)) ⊆
      ⋃ i : u, Metric.ball (c i) (5 * r i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, hij⟩ := hcover i hi
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hxi⟩
  calc
    _ ≤ μ (⋃ i : u, Metric.ball (c i) (5 * r i)) := measure_mono hsub
    _ ≤ ∑' i : u, μ (Metric.ball (c i) (5 * r i)) := measure_iUnion_le _
    _ ≤ ∑' i : u, D * (a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply (hdbl i (hus i.property)).trans
      gcongr
      exact havg i (hus i.property)
    _ = D * a * (∑' i : u, ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) := by
      simp_rw [← mul_assoc]
      exact ENNReal.tsum_mul_left
    _ = D * a * ∫⁻ x in ⋃ i : u, Metric.ball (c i) (r i), f x ∂μ := by
      rw [lintegral_iUnion (fun i => Metric.isOpen_ball.measurableSet) (hdisj.subtype _ _) f]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- Removing the radius bound by continuity of measure from below. -/
theorem measure_ball_union_le_of_integral_unbounded
    {X I : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (s : Set I) (c : I → X) (r : I → ℝ)
    (hr0 : ∀ i ∈ s, 0 < r i) {D a : ℝ≥0∞}
    (hdbl : ∀ i ∈ s, μ (Metric.ball (c i) (5 * r i)) ≤ D * μ (Metric.ball (c i) (r i)))
    (havg : ∀ i ∈ s, μ (Metric.ball (c i) (r i)) ≤
      a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) :
    μ (⋃ i ∈ s, Metric.ball (c i) (r i)) ≤ D * a * ∫⁻ x, f x ∂μ := by
  let U : ℕ → Set X := fun N => ⋃ i ∈ {i ∈ s | r i ≤ (N : ℝ)}, Metric.ball (c i) (r i)
  have hmono : Monotone U := by
    intro N M hNM
    apply iUnion₂_mono'
    intro i hi
    exact ⟨i, ⟨hi.1, hi.2.trans (by exact_mod_cast hNM)⟩, Subset.rfl⟩
  have hU : (⋃ i ∈ s, Metric.ball (c i) (r i)) = ⋃ N, U N := by
    ext x
    simp only [U, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hxi⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (r i)
      exact ⟨N, i, ⟨hi, hN⟩, hxi⟩
    · rintro ⟨N, i, ⟨hi, hN⟩, hxi⟩
      exact ⟨i, hi, hxi⟩
  rw [hU, hmono.measure_iUnion]
  apply iSup_le
  intro N
  exact measure_ball_union_le_of_integral μ f {i ∈ s | r i ≤ (N : ℝ)} c r N
    (fun i hi => hr0 i hi.1) (fun i hi => hi.2)
    (fun i hi => hdbl i hi.1) (fun i hi => havg i hi.1)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The actual uncentered Hardy--Littlewood maximal operator used in the
combining-dilates argument, with its weak bound proved by Vitali covering. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Ball averages of a nonnegative function. -/
noncomputable def ballAverage (μ : Measure X) (f : X → ℝ≥0∞) (z : X × ℝ) : ℝ≥0∞ :=
  (∫⁻ y in ball z.1 z.2, f y ∂μ) / μ (ball z.1 z.2)

/-- Uncentered Hardy--Littlewood maximal function, over all open metric balls. -/
noncomputable def ballMaximal (μ : Measure X) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ z : X × ℝ, ⨆ (_ : x ∈ ball z.1 z.2), ballAverage μ f z

omit [BorelSpace X] in
theorem ballMaximal_superlevel (μ : Measure X) (f : X → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < ballMaximal μ f x} =
      ⋃ z ∈ {z : X × ℝ | 0 < z.2 ∧ t < ballAverage μ f z}, ball z.1 z.2 := by
  ext x
  simp only [Set.mem_ofPred_eq, ballMaximal, lt_iSup_iff, mem_iUnion]
  constructor
  · rintro ⟨z, hx, hz⟩
    exact ⟨z, ⟨nonempty_ball.mp ⟨x, hx⟩, hz⟩, hx⟩
  · rintro ⟨z, ⟨hr, hz⟩, hx⟩
    exact ⟨z, hx, hz⟩

/-- Arbitrary ball suprema are measurable here because their superlevel sets are open. -/
theorem measurable_ballMaximal (μ : Measure X) (f : X → ℝ≥0∞) :
    Measurable (ballMaximal μ f) := by
  apply measurable_of_Ioi
  intro t
  change MeasurableSet {x | t < ballMaximal μ f x}
  rw [ballMaximal_superlevel]
  exact (isOpen_iUnion fun z => isOpen_iUnion fun hz => isOpen_ball).measurableSet

/-- The weak `(1,1)` bound for the actual maximal operator.  `D` is the
five-fold ball-volume ratio; in Euclidean dimension `n`, it is `5^n`. -/
theorem ballMaximal_weak [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) {D : ℝ≥0∞}
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ D * μ (ball x r))
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) :
    μ {x | t < ballMaximal μ f x} ≤ D * t⁻¹ * ∫⁻ x, f x ∂μ := by
  rw [ballMaximal_superlevel]
  apply measure_ball_union_le_of_integral_unbounded μ f
    {z : X × ℝ | 0 < z.2 ∧ t < ballAverage μ f z} Prod.fst Prod.snd
    (fun z hz => hz.1) (fun z hz => hdbl z.1 z.2 hz.1)
  intro z hz
  have hb := hball z.1 z.2 hz.1
  have hi : t * μ (ball z.1 z.2) < ∫⁻ y in ball z.1 z.2, f y ∂μ :=
    (ENNReal.lt_div_iff_mul_lt (.inl hb.1) (.inl hb.2)).mp hz.2
  rw [mul_comm t⁻¹, ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (.inl ht0) (.inl httop)).mpr
  simpa only [mul_comm] using hi.le

omit [BorelSpace X] in
theorem ballMaximal_mono (μ : Measure X) {f g : X → ℝ≥0∞} (hfg : f ≤ g) :
    ballMaximal μ f ≤ ballMaximal μ g := by
  intro x
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  apply le_iSup_of_le z
  apply le_iSup_of_le hx
  exact ENNReal.div_le_div_right (lintegral_mono hfg) _

omit [BorelSpace X] in
theorem ballMaximal_add_le (μ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (_ : Measurable g) (x : X) :
    ballMaximal μ (fun y => f y + g y) x ≤ ballMaximal μ f x + ballMaximal μ g x := by
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  change ((∫⁻ y in ball z.1 z.2, f y + g y ∂μ) / μ (ball z.1 z.2)) ≤ _
  rw [lintegral_add_left hf, ENNReal.add_div]
  exact add_le_add (le_iSup_of_le z (le_iSup_of_le hx le_rfl))
    (le_iSup_of_le z (le_iSup_of_le hx le_rfl))

omit [BorelSpace X] in
theorem ballMaximal_const_le (μ : Measure X) (a : ℝ≥0∞)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    ballMaximal μ (fun _ => a) x ≤ a := by
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  have hb := hball z.1 z.2 (nonempty_ball.mp ⟨x, hx⟩)
  simp only [ballAverage, setLIntegral_const]
  rw [mul_div_assoc, ENNReal.div_self hb.1 hb.2, mul_one]

/-- Truncating the input sharpens weak `(1,1)` to the tail estimate needed for
strong `(p,p)`, without assuming that the maximal function is integrable. -/
theorem ballMaximal_truncated_weak [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) {D : ℝ≥0∞}
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ D * μ (ball x r))
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) :
    μ {x | t + t < ballMaximal μ f x} ≤
      D * t⁻¹ * ∫⁻ x in {x | t < f x}, f x ∂μ := by
  let g := {x | t < f x}.indicator f
  have hg : Measurable g := hf.indicator (measurableSet_lt measurable_const hf)
  have hfg : f ≤ fun x => t + g x := by
    intro x
    by_cases hx : t < f x
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, ite_eq_left hx]
      exact le_add_left le_rfl
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, ite_eq_right hx, add_zero]
      exact le_of_not_gt hx
  have hsub : {x | t + t < ballMaximal μ f x} ⊆ {x | t < ballMaximal μ g x} := by
    intro x hx
    have h := (ballMaximal_mono μ hfg x).trans
      (ballMaximal_add_le μ measurable_const hg x)
    have hbound : ballMaximal μ f x ≤ t + ballMaximal μ g x :=
      h.trans (add_le_add (ballMaximal_const_le μ t hball x) le_rfl)
    by_contra hnot
    exact (not_lt_of_ge (hbound.trans (add_le_add le_rfl (le_of_not_gt hnot)))) hx
  have hw := (measure_mono hsub).trans (ballMaximal_weak μ g hball hdbl ht0 httop)
  simpa only [g, lintegral_indicator (measurableSet_lt measurable_const hf)] using hw

/-- Strong `(p,p)` for the genuine all-balls maximal operator.  The factor two
is placed on the left to keep the constant transparent.  No finiteness of the
maximal function, nor even finiteness of the input moment, is assumed. -/
theorem ballMaximal_strong_scaled [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    (∫⁻ x, (ballMaximal μ (fun y => ENNReal.ofReal (f y)) x / 2) ^ p ∂μ) ≤
      ENNReal.ofReal (D * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let M := ballMaximal μ (fun y => ENNReal.ofReal (f y))
  let U : ℕ → X → ℝ≥0∞ := fun N x => min (M x / 2) N
  have hp0 : 0 < p := by linarith
  have hM : Measurable M := measurable_ballMaximal μ _
  have hU (N : ℕ) : Measurable (U N) := (hM.div_const 2).min measurable_const
  have hUtop (N : ℕ) (x : X) : U N x ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  have hN (N : ℕ) : (∫⁻ x, U N x ^ p ∂μ) ≤
      ENNReal.ofReal (D * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
    have hu : Measurable (fun x => (U N x).toReal) := (hU N).ennreal_toReal
    have hw (t : ℝ) (ht : 0 < t) : μ {x | t < (U N x).toReal} ≤
        ENNReal.ofReal D / ENNReal.ofReal t *
          ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ := by
      have hsub : {x | t < (U N x).toReal} ⊆
          {x | ENNReal.ofReal t + ENNReal.ofReal t < M x} := by
        intro x hx
        have htU : ENNReal.ofReal t < U N x := by
          rw [← ENNReal.ofReal_toReal (hUtop N x)]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hx
        have htM := htU.trans_le (min_le_left (M x / 2) (N : ℝ≥0∞))
        have htM' := (ENNReal.lt_div_iff_mul_lt
          (b := (2 : ℝ≥0∞)) (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp htM
        change ENNReal.ofReal t + ENNReal.ofReal t < M x
        simpa only [mul_two] using htM'
      have hw' := (measure_mono hsub).trans
        (ballMaximal_truncated_weak μ hf.ennreal_ofReal hball hdbl
          (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top)
      have hs : {x | ENNReal.ofReal t < ENNReal.ofReal (f x)} = {x | t < f x} := by
        ext x
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
      simpa only [hs, div_eq_mul_inv] using hw'
    have h := power_moment_le_of_truncated_weak_bound μ hu hf
      (fun x => ENNReal.toReal_nonneg) hfn hp hD hw
    simpa only [ENNReal.ofReal_toReal (hUtop N _)] using h
  have hlim (x : X) : (⨆ N, U N x ^ p) = (M x / 2) ^ p := by
    have hh := (ENNReal.orderIsoRpow p hp0).map_iSup (fun N => U N x)
    change (⨆ N, U N x) ^ p = ⨆ N, U N x ^ p at hh
    rw [← hh]
    change (⨆ N : ℕ, (M x / 2) ⊓ (N : ℝ≥0∞)) ^ p = _
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    _ = ∫⁻ x, ⨆ N, U N x ^ p ∂μ := by simp_rw [hlim]; rfl
    _ = ⨆ N, ∫⁻ x, U N x ^ p ∂μ := by
      apply lintegral_iSup (fun N => (hU N).pow_const p)
      intro N K hNK x
      apply ENNReal.rpow_le_rpow _ hp0.le
      exact min_le_min le_rfl (by exact_mod_cast hNK)
    _ ≤ _ := iSup_le hN

theorem ballMaximal_strong_moment [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    (∫⁻ x, ballMaximal μ (fun y => ENNReal.ofReal (f y)) x ^ p ∂μ) ≤
      (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (D * p / (p - 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  have he (a : ℝ≥0∞) : a ^ p = (2 : ℝ≥0∞) ^ p * (a / 2) ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  conv_lhs => arg 2; ext x; rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (by norm_num))]
  have h := ballMaximal_strong_scaled μ hf hfn hp hD hball hdbl
  calc
    _ ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (D * p / (p - 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

/-- Strong `Lᵖ` operator bound for all ball averages. -/
theorem eLpNorm_ballMaximal_le [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    eLpNorm (ballMaximal μ (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) μ ≤
      (2 * ENNReal.ofReal (D * p / (p - 1)) ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le]
  simp_rw [Real.enorm_eq_ofReal (hfn _)]
  have h := ENNReal.rpow_le_rpow (ballMaximal_strong_moment μ hf hfn hp hD hball hdbl) hq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul, show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one] at h
  exact h

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Euclidean specialization of the strong Hardy--Littlewood maximal theorem,
with the geometric constant supplied by Haar scaling, not an extra assumption. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Metric
open scoped ENNReal

theorem euclidean_ball_finite_pos {n : ℕ} (x : Space n) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) ≠ 0 ∧ volume (ball x r) ≠ ∞ :=
  ⟨(measure_ball_pos volume x hr).ne', measure_ball_lt_top.ne⟩

theorem euclidean_ball_five {n : ℕ} (x : Space n) (r : ℝ) :
    volume (ball x (5 * r)) = ENNReal.ofReal ((5 : ℝ) ^ n) * volume (ball x r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume x (by norm_num : (0 : ℝ) < 5) r,
    Measure.addHaar_ball_center volume x r]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin]

/-- The all-balls maximal estimate used twice in the combining-dilates proof,
at exponents `p` and `p/2`. -/
theorem eLpNorm_euclidean_ballMaximal_le {n : ℕ} {f : Space n → ℝ}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p) :
    eLpNorm (ballMaximal volume (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) volume ≤
      (2 * ENNReal.ofReal ((5 : ℝ) ^ n * p / (p - 1)) ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  exact eLpNorm_ballMaximal_le volume hf hfn hp (by positivity)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r hr => (euclidean_ball_five x r).le)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Domination of radial decreasing kernels by the actual ball maximal function.
Writing a radial kernel as an integral of balls makes the domination a Tonelli
identity followed by the definition of the maximal function. -/

namespace OAI.Analysis.Fourier.Radial

open _root_.MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- The integral of a nonnegative function over a ball is controlled by its
uncentered maximal function at the center. -/
theorem ball_integral_le_maximal_mul_measure (μ : Measure X) (f : X → ℝ≥0∞)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (x : X) (r : ℝ) :
    (∫⁻ y in ball x r, f y ∂μ) ≤ OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * μ (ball x r) := by
  by_cases hr : 0 < r
  · have h : OAI.Analysis.Fourier.SquareFunction.ballAverage μ f (x, r) ≤ OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x :=
      le_iSup_of_le (x, r) (le_iSup_of_le (mem_ball_self hr) le_rfl)
    exact (ENNReal.div_le_iff_le_mul (.inl (hball x r hr).1) (.inl (hball x r hr).2)).mp h
  · simp [ball_eq_empty.mpr (le_of_not_gt hr)]

/-- Exact Tonelli formula expressing a radial tail kernel as weighted ball integrals. -/
theorem integral_radial_tail_eq_ball_integrals
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) =
      ∫⁻ r : ℝ, k r * (∫⁻ y in ball x r, f y ∂μ) := by
  let F : X × ℝ → ℝ≥0∞ := {z | dist z.1 x < z.2}.indicator (fun z => f z.1 * k z.2)
  have hF : Measurable F := ((hf.comp measurable_fst).mul (hk.comp measurable_snd)).indicator
    (measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp measurable_fst)
      measurable_snd)
  have hleft (y : X) : (∫⁻ r : ℝ, F (y, r)) = f y * ∫⁻ r in Ioi (dist y x), k r := by
    change (∫⁻ r : ℝ, (Ioi (dist y x)).indicator (fun r => f y * k r) r) = _
    rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hk]
  have hright (r : ℝ) : (∫⁻ y, F (y, r) ∂μ) = k r * ∫⁻ y in ball x r, f y ∂μ := by
    change (∫⁻ y, (ball x r).indicator (fun y => f y * k r) y ∂μ) = _
    rw [lintegral_indicator isOpen_ball.measurableSet, lintegral_mul_const _ hf, mul_comm]
  calc
    _ = ∫⁻ y, (∫⁻ r : ℝ, F (y, r)) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ r : ℝ, ∫⁻ y, F (y, r) ∂μ :=
      lintegral_lintegral_swap (μ := μ) (ν := volume) (f := fun y r => F (y, r)) hF.aemeasurable
    _ = _ := by simp_rw [hright]

/-- A radial kernel assembled from nonnegative ball weights is dominated by
the maximal function times the kernel's mass. -/
theorem integral_radial_tail_le_maximal
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ r : ℝ, k r * μ (ball x r) := by
  rw [integral_radial_tail_eq_ball_integrals μ hf hk x]
  have hm : Measurable (fun r : ℝ => μ (ball x r)) :=
    (show Monotone (fun r : ℝ => μ (ball x r)) from
      fun r s hrs => measure_mono (ball_subset_ball hrs)).measurable
  calc
    _ ≤ ∫⁻ r : ℝ, k r * (OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * μ (ball x r)) := by
      apply lintegral_mono
      intro r
      exact mul_le_mul_right (ball_integral_le_maximal_mul_measure μ f hball x r) _
    _ = ∫⁻ r : ℝ, OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * (k r * μ (ball x r)) := by
      apply lintegral_congr
      intro r
      ac_rfl
    _ = _ := lintegral_const_mul _ (hk.mul hm)

/-- The maximal domination in terms of the actual mass of the radial kernel. -/
theorem integral_radial_tail_le_maximal_mul_mass
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ y, (∫⁻ r in Ioi (dist y x), k r) ∂μ := by
  have he := integral_radial_tail_eq_ball_integrals μ (f := fun _ => 1) measurable_const hk x
  simp only [one_mul, setLIntegral_one] at he
  rw [he]
  exact integral_radial_tail_le_maximal μ hf hk hball x

theorem polynomial_radial_tail_scaled {q d a : ℝ}
    (hq : 0 < q) (hd : 0 ≤ d) (ha : 0 < a) :
    (∫⁻ r in Ioi d, ENNReal.ofReal (a * q * (a * r + 1) ^ (-q - 1))) =
      ENNReal.ofReal ((a * d + 1) ^ (-q)) := by
  have hder : ∀ r ∈ Ici d, HasDerivAt (fun t : ℝ => -(a * t + 1) ^ (-q))
      (a * q * (a * r + 1) ^ (-q - 1)) r := by
    intro r hr
    have hr' : d ≤ r := hr
    have hbase : a * r + 1 ≠ 0 := ne_of_gt (by nlinarith : 0 < a * r + 1)
    convert! (((hasDerivAt_id r).const_mul a |>.add_const 1).rpow_const
      (p := -q) (Or.inl hbase)).neg using 1 ; simp only [id_eq] <;> ring
  have ht : Filter.Tendsto (fun t : ℝ => -(a * t + 1) ^ (-q)) Filter.atTop (nhds 0) := by
    simpa only [neg_zero, Function.comp_def, id_eq] using ((tendsto_rpow_neg_atTop hq).comp
      (Filter.tendsto_atTop_add_const_right _ 1 (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id))).neg
  have hn : ∀ r ∈ Ioi d, 0 ≤ a * q * (a * r + 1) ^ (-q - 1) := by
    intro r hr
    have hr' : d < r := hr
    exact mul_nonneg (mul_nonneg ha.le hq.le) (Real.rpow_nonneg (by nlinarith) _)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hder hn ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hn r hr)]
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hder hi ht
  simpa only [zero_sub, neg_neg] using congrArg ENNReal.ofReal he

theorem integral_scaled_polynomial_kernel_le_maximal
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (x : X) :
    (∫⁻ y, f y * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ y, ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) ∂μ := by
  have hk : Measurable (fun r : ℝ => ENNReal.ofReal (a * q * (a * r + 1) ^ (-q - 1))) :=
    (measurable_const.mul (((measurable_const.mul measurable_id).add_const 1).pow_const _)).ennreal_ofReal
  have h := integral_radial_tail_le_maximal_mul_mass μ hf hk hball x
  simpa only [polynomial_radial_tail_scaled hq dist_nonneg ha] using h

end OAI.Analysis.Fourier.Radial
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Uniform-in-scale maximal domination for the polynomial kernel bounds used
in the low- and high-frequency parts of the combining-dilates lemma. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

noncomputable def polynomialKernelMass (n : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Space n, ENNReal.ofReal ((‖z‖ + 1) ^ (-q))

theorem polynomialKernelMass_lt_top {n : ℕ} {q : ℝ} (hq : (n : ℝ) < q) :
    polynomialKernelMass n q < ∞ := by
  have hi : Integrable (fun z : Space n => (‖z‖ + 1) ^ (-q)) := by
    simpa only [Space, finrank_euclideanSpace, Fintype.card_fin, add_comm] using
      (integrable_one_add_norm (E := Space n) (r := q) (by simpa [Space] using hq))
  have h := hi.hasFiniteIntegral
  change (∫⁻ z : Space n, ‖(‖z‖ + 1) ^ (-q)‖ₑ) < ∞ at h
  simpa only [polynomialKernelMass, Real.enorm_eq_ofReal
    (Real.rpow_nonneg (by positivity : 0 ≤ ‖(_ : Space n)‖ + 1) (-q))] using h

theorem polynomial_kernel_mass_scaling {n : ℕ} {a : ℝ} (ha : 0 < a)
    (q : ℝ) (x : Space n) :
    (∫⁻ y : Space n, ENNReal.ofReal ((a * dist y x + 1) ^ (-q))) =
      ENNReal.ofReal ((a ^ n)⁻¹) * polynomialKernelMass n q := by
  let F : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal ((‖z‖ + 1) ^ (-q))
  have hF : Measurable F :=
    ((continuous_norm.measurable.add_const 1).pow_const _).ennreal_ofReal
  calc
    _ = ∫⁻ z : Space n, ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q)) := by
      simpa only [dist_eq_norm] using
        lintegral_sub_right_eq_self (μ := volume)
          (fun z : Space n => ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q))) x
    _ = ∫⁻ z : Space n, F (a • z) := by
      simp only [F, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    _ = ∫⁻ z : Space n, F z ∂Measure.map (fun z : Space n => a • z) volume :=
      (lintegral_map hF (measurable_const_smul a)).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure]
      simp only [Space, finrank_euclideanSpace, Fintype.card_fin,
        abs_of_pos (inv_pos.mpr (pow_pos ha n)), smul_eq_mul]
      rfl

/-- Normalizing the dilated kernel cancels its change of volume exactly. -/
theorem normalized_polynomial_kernel_le_maximal {n : ℕ} {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) {f : Space n → ℝ≥0∞} (hf : Measurable f) (x : Space n) :
    (∫⁻ y, f y * (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) ≤
      polynomialKernelMass n q * ballMaximal volume f x := by
  have h := OAI.Analysis.Fourier.Radial.integral_scaled_polynomial_kernel_le_maximal volume hf
    (fun x r hr => euclidean_ball_finite_pos x hr) hq ha x
  rw [polynomial_kernel_mass_scaling ha q x] at h
  calc
    _ = ENNReal.ofReal (a ^ n) *
        ∫⁻ y, f y * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      ac_rfl
    _ ≤ ENNReal.ofReal (a ^ n) *
        (ballMaximal volume f x * (ENNReal.ofReal ((a ^ n)⁻¹) * polynomialKernelMass n q)) :=
      mul_le_mul_right h _
    _ = _ := by
      have h0 : ENNReal.ofReal (a ^ n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ha n)
      rw [ENNReal.ofReal_inv_of_pos (pow_pos ha n)]
      calc
        _ = (ENNReal.ofReal (a ^ n) * (ENNReal.ofReal (a ^ n))⁻¹) *
            (polynomialKernelMass n q * ballMaximal volume f x) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-- A Hilbert-valued (indeed, Banach-valued) convolution kernel with the source's
normalized polynomial majorant is controlled pointwise by the scalar maximal
function. The estimate is uniform in the dilation parameter `a`. -/
theorem enorm_kernel_convolution_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 < q)
    {K : Space n → H} {f : Space n → ℂ} (hf : Measurable f)
    (hK : ∀ z, ‖K z‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q)))) (x : Space n) :
    ‖∫ y, f y • K (x - y)‖ₑ ≤
      ENNReal.ofReal C * (polynomialKernelMass n q *
        ballMaximal volume (fun y => ‖f y‖ₑ) x) := by
  calc
    _ ≤ ∫⁻ y, ‖f y • K (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ := by
      apply lintegral_congr
      intro y
      exact enorm_smul _ _
    _ ≤ ∫⁻ y, ENNReal.ofReal C * (‖f y‖ₑ *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) := by
      apply lintegral_mono
      intro y
      calc
        _ ≤ ‖f y‖ₑ * (ENNReal.ofReal C *
            (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖x - y‖ + 1) ^ (-q)))) :=
          mul_le_mul_right (hK (x - y)) _
        _ = _ := by rw [norm_sub_rev x y, ← dist_eq_norm]; ac_rfl
    _ = ENNReal.ofReal C * (∫⁻ y, ‖f y‖ₑ *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (normalized_polynomial_kernel_le_maximal ha hq hf.enorm x) _

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The disjoint stopping-cube argument for finite dyadic families.
The combinatorial results are stated for measurable laminar set families, so
they apply to dyadic cubes without depending on a coordinate convention. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

/-- Dyadic cubes are either nested or disjoint. -/
def IsLaminar {X : Type*} (s : Finset (Set X)) : Prop :=
  ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

noncomputable def maximalSets {X : Type*} (s : Finset (Set X)) : Finset (Set X) := by
  classical
  exact s.filter (fun A => Maximal (· ∈ s) A)

theorem mem_maximalSets {X : Type*} {s : Finset (Set X)} {A : Set X} :
    A ∈ maximalSets s ↔ Maximal (· ∈ s) A := by
  classical
  simp only [maximalSets, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

theorem maximalSets_subset {X : Type*} (s : Finset (Set X)) : maximalSets s ⊆ s := by
  intro A hA
  exact (mem_maximalSets.mp hA).1

/-- Stopping at maximal members does not change the union. -/
theorem iUnion_maximalSets {X : Type*} (s : Finset (Set X)) :
    (⋃ A ∈ maximalSets s, A) = ⋃ A ∈ s, A := by
  apply Subset.antisymm
  · exact iUnion₂_mono' (fun A hA => ⟨A, maximalSets_subset s hA, Subset.rfl⟩)
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨A, hA, hxA⟩
    obtain ⟨B, hAB, hB⟩ := s.exists_le_maximal hA
    exact mem_iUnion₂.mpr ⟨B, mem_maximalSets.mpr hB, hAB hxA⟩

/-- The stopping members of a dyadic family are pairwise disjoint. -/
theorem maximalSets_pairwiseDisjoint {X : Type*} {s : Finset (Set X)}
    (hs : IsLaminar s) : (maximalSets s : Set (Set X)).PairwiseDisjoint id := by
  intro A hA B hB hne
  have hA' := mem_maximalSets.mp hA
  have hB' := mem_maximalSets.mp hB
  rcases hs A hA'.1 B hB'.1 with hAB | hBA | hd
  · exact (hne (Subset.antisymm hAB (hA'.2 hB'.1 hAB))).elim
  · exact (hne (Subset.antisymm (hB'.2 hA'.1 hBA) hBA)).elim
  · exact hd

theorem IsLaminar.mono {X : Type*} {s t : Finset (Set X)}
    (hs : IsLaminar s) (ht : t ⊆ s) : IsLaminar t :=
  fun A hA B hB => hs A (ht hA) B (ht hB)

/-- The exact weak `(1,1)` stopping-cube inequality, including the localization
of its right-hand side to the selected union. -/
theorem laminar_weak_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Finset (Set X)} (hs : IsLaminar s)
    (hm : ∀ A ∈ s, MeasurableSet A) (f : X → ℝ≥0∞) (t : ℝ≥0∞)
    (hhigh : ∀ A ∈ s, t * μ A ≤ ∫⁻ x in A, f x ∂μ) :
    t * μ (⋃ A ∈ s, A) ≤ ∫⁻ x in ⋃ A ∈ s, A, f x ∂μ := by
  let u := maximalSets s
  have hu : (u : Set (Set X)).PairwiseDisjoint id := maximalSets_pairwiseDisjoint hs
  have hum : ∀ A ∈ u, MeasurableSet A := fun A hA => hm A (maximalSets_subset s hA)
  rw [← iUnion_maximalSets s]
  change t * μ (⋃ A ∈ u, A) ≤ ∫⁻ x in ⋃ A ∈ u, A, f x ∂μ
  have hmeasure : μ (⋃ A ∈ u, A) = ∑ A ∈ u, μ A := by
    simpa only [id_eq] using measure_biUnion_finset (μ := μ) hu hum
  have hintegral : (∫⁻ x in ⋃ A ∈ u, A, f x ∂μ) = ∑ A ∈ u, ∫⁻ x in A, f x ∂μ := by
    simpa only [id_eq] using lintegral_biUnion_finset (μ := μ) hu hum f
  rw [hmeasure, hintegral, Finset.mul_sum]
  exact Finset.sum_le_sum (fun A hA => hhigh A (maximalSets_subset s hA))

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Actual averages, oscillations, and localized weak estimates for the dyadic
sharp-function argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

noncomputable def positiveSetMean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) : ℝ≥0∞ :=
  (∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ) / μ Q

noncomputable def setOscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) : ℝ≥0∞ :=
  (∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ) / μ Q

noncomputable def familySup {X : Type*} (s : Finset (Set X))
    (a : Set X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ Q : s, Q.val.indicator (fun _ => a Q.val) x

theorem familySup_superlevel {X : Type*} (s : Finset (Set X))
    (a : Set X → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < familySup s a x} = ⋃ Q ∈ s.filter (fun Q => t < a Q), Q := by
  classical
  ext x
  simp only [familySup, Set.mem_ofPred_eq, lt_iSup_iff, mem_iUnion, Finset.mem_filter]
  constructor
  · rintro ⟨Q, hQ⟩
    have hx : x ∈ Q.val := by
      by_contra h
      simp [Set.indicator_of_notMem h] at hQ
    exact ⟨Q.val, ⟨Q.property, by simpa [Set.indicator_of_mem hx] using hQ⟩, hx⟩
  · rintro ⟨Q, ⟨hQ, ht⟩, hx⟩
    exact ⟨⟨Q, hQ⟩, by simpa [Set.indicator_of_mem hx] using ht⟩

theorem measurable_familySup {X : Type*} [MeasurableSpace X]
    (s : Finset (Set X)) (hm : ∀ Q ∈ s, MeasurableSet Q)
    (a : Set X → ℝ≥0∞) : Measurable (familySup s a) := by
  classical
  exact Measurable.iSup fun Q : s => measurable_const.indicator (hm Q.val Q.property)

theorem le_familySup_of_mem {X : Type*} {s : Finset (Set X)} {a : Set X → ℝ≥0∞}
    {Q : Set X} (hQ : Q ∈ s) {x : X} (hx : x ∈ Q) : a Q ≤ familySup s a x := by
  classical
  exact (by simpa only [familySup, Set.indicator_of_mem hx] using
    (le_iSup (fun R : s => R.val.indicator (fun _ => a R.val) x) ⟨Q, hQ⟩))

theorem familySup_le_sum {X : Type*} (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (x : X) : familySup s a x ≤ ∑ Q ∈ s, a Q := by
  classical
  apply iSup_le
  intro Q
  exact (Set.indicator_le_self Q.val (fun _ => a Q.val) x).trans
    (Finset.single_le_sum (fun R _ => bot_le) Q.property)

theorem familySup_mono {X : Type*} {s t : Finset (Set X)} (hst : s ⊆ t)
    (a : Set X → ℝ≥0∞) (x : X) : familySup s a x ≤ familySup t a x := by
  apply iSup_le
  intro Q
  exact le_iSup (fun R : t => R.val.indicator (fun _ => a R.val) x) ⟨Q.val, hst Q.property⟩

theorem familySup_ne_top {X : Type*} (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (ha : ∀ Q ∈ s, a Q ≠ ∞) (x : X) : familySup s a x ≠ ∞ := by
  classical
  have hsum : (∑ Q ∈ s, a Q) ≠ ∞ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert Q s hQ ih =>
      rw [Finset.sum_insert hQ]
      exact ENNReal.add_ne_top.mpr ⟨ha Q (Finset.mem_insert_self Q s),
        ih (fun R hR => ha R (Finset.mem_insert_of_mem hR))⟩
  exact ne_top_of_le_ne_top hsum (familySup_le_sum s a x)

theorem familySup_power_integral_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (ha : ∀ Q ∈ s, a Q ≠ ∞) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ x, familySup s a x ^ p ∂μ) < ∞ := by
  classical
  have hsum : (∑ Q ∈ s, a Q) ≠ ∞ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert Q s hQ ih =>
      rw [Finset.sum_insert hQ]
      exact ENNReal.add_ne_top.mpr ⟨ha Q (Finset.mem_insert_self Q s),
        ih (fun R hR => ha R (Finset.mem_insert_of_mem hR))⟩
  have hb : (∫⁻ x, familySup s a x ^ p ∂μ) ≤
      (∑ Q ∈ s, a Q) ^ p * μ univ := by
    calc
      _ ≤ ∫⁻ _ : X, (∑ Q ∈ s, a Q) ^ p ∂μ :=
        lintegral_mono (fun x => ENNReal.rpow_le_rpow (familySup_le_sum s a x) hp)
      _ = _ := lintegral_const _
  exact hb.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp hsum)
    (measure_lt_top μ univ))

theorem positiveSetMean_ne_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f Q μ) (hQ0 : μ Q ≠ 0) : positiveSetMean μ f Q ≠ ∞ := by
  have hi := hf.hasFiniteIntegral
  change (∫⁻ x in Q, ‖f x‖ₑ ∂μ) < ∞ at hi
  simp only [Real.enorm_eq_ofReal (hfn _)] at hi
  exact ENNReal.div_ne_top hi.ne hQ0

theorem setOscillation_ne_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X)
    (hf : IntegrableOn f Q μ) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    setOscillation μ f Q ≠ ∞ := by
  have hc : IntegrableOn (fun _ : X => (positiveSetMean μ f Q).toReal) Q μ :=
    integrableOn_const (by simpa using hQtop)
  have hi := (hf.sub hc).hasFiniteIntegral
  change (∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ) < ∞ at hi
  exact ENNReal.div_ne_top hi.ne hQ0

theorem positiveSetMean_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    positiveSetMean μ f Q * μ Q = ∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ := by
  rw [positiveSetMean, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hQ0 hQtop, mul_one]

theorem setOscillation_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    setOscillation μ f Q * μ Q =
      ∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ := by
  rw [setOscillation, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hQ0 hQtop, mul_one]

/-- Integrating the triangle inequality around an arbitrary finite center. -/
theorem lintegral_le_oscillation_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (R : Set X) (hfn : ∀ x, 0 ≤ f x)
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (∫⁻ x in R, ENNReal.ofReal (f x) ∂μ) ≤
      (∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ) + c * μ R := by
  calc
    _ ≤ ∫⁻ x in R, ‖f x - c.toReal‖ₑ + c ∂μ := by
      apply lintegral_mono
      intro x
      have h := enorm_add_le (f x - c.toReal) c.toReal
      simpa only [sub_add_cancel, Real.enorm_eq_ofReal (hfn x),
        Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc] using h
    _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]

/-- A large mean relative to a finite center forces a large mean oscillation. -/
theorem mean_gap_le_oscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (R : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hR0 : μ R ≠ 0) (hRtop : μ R ≠ ∞)
    {c t : ℝ≥0∞} (hc : c ≠ ∞) (hgap : c + t ≤ positiveSetMean μ f R) :
    t * μ R ≤ ∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ := by
  have h : c * μ R + t * μ R ≤
      c * μ R + ∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ := by
    calc
      _ = (c + t) * μ R := (add_mul _ _ _).symm
      _ ≤ positiveSetMean μ f R * μ R := mul_le_mul_left hgap _
      _ = _ := positiveSetMean_mul_measure μ f R hR0 hRtop
      _ ≤ _ := by simpa only [add_comm] using lintegral_le_oscillation_add μ f R hfn hc
  exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top hc hRtop) h

/-- Localized weak estimate for descendants whose means exceed a fixed center.
This is the oscillation estimate used inside each stopping cube. -/
theorem laminar_mean_gap_weak {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    {s : Finset (Set X)} (hs : IsLaminar s)
    (hm : ∀ R ∈ s, MeasurableSet R) (hR0 : ∀ R ∈ s, μ R ≠ 0)
    (hRtop : ∀ R ∈ s, μ R ≠ ∞) {Q : Set X} (hsub : ∀ R ∈ s, R ⊆ Q)
    {c t : ℝ≥0∞} (hc : c ≠ ∞)
    (hgap : ∀ R ∈ s, c + t ≤ positiveSetMean μ f R) :
    t * μ (⋃ R ∈ s, R) ≤ ∫⁻ x in Q, ‖f x - c.toReal‖ₑ ∂μ := by
  refine (laminar_weak_bound μ hs hm (fun x => ‖f x - c.toReal‖ₑ) t
    (fun R hR => mean_gap_le_oscillation μ f R hfn (hR0 R hR) (hRtop R hR) hc
      (hgap R hR))).trans ?_
  exact lintegral_mono_set (iUnion₂_subset hsub)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The layer-cake and absorption step of the dyadic sharp-function argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

/-- Distribution-function inequalities add with exactly the same constants
after taking positive moments. -/
theorem power_moment_le_of_superlevel_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u v w : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hun : ∀ x, 0 ≤ u x) (hvn : ∀ x, 0 ≤ v x) (hwn : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 0 < p) (c : ℝ≥0∞)
    (h : ∀ t > 0, μ {x | t < u x} ≤ μ {x | t < v x} + c * μ {x | t < w x}) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (v x) ^ p ∂μ) +
        c * ∫⁻ x, ENNReal.ofReal (w x) ^ p ∂μ := by
  have hm (f : X → ℝ) : Measurable (fun t : ℝ => μ {x | t < f x} *
      ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1)) := by
    have hmono : Antitone (fun t : ℝ => μ {x | t < f x}) :=
      fun _ _ hst => measure_mono (fun _ hx => lt_of_le_of_lt hst hx)
    exact (hmono.measurable.mul measurable_const).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  rw [lintegral_power_layercake μ hu hun hp,
    lintegral_power_layercake μ hv hvn hp, lintegral_power_layercake μ hw hwn hp]
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (μ {x | t < v x} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1)) + c *
        (μ {x | t < w x} * ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      calc
        _ ≤ (μ {x | t < v x} + c * μ {x | t < w x}) *
            ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
          gcongr
          exact h t ht
        _ = _ := by ring
    _ = _ := by rw [lintegral_add_left (hm v), lintegral_const_mul c (hm w)]

/-- The small same-side term in a good-lambda estimate can be absorbed when
the left moment is finite. This is why the source first works with finite
families whose square function already belongs to `Lᵖ`. -/
theorem ennreal_absorb {U V : ℝ≥0∞} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hU : U < ∞)
    (h : U ≤ V + ENNReal.ofReal θ * U) :
    U ≤ ENNReal.ofReal (1 / (1 - θ)) * V := by
  have hs : 0 < 1 - θ := sub_pos.mpr hθ1
  have hc : 0 < (1 : ℝ) / (1 - θ) := div_pos zero_lt_one hs
  by_cases hV : V = ∞
  · rw [hV, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)]
    exact le_top
  have hmul : ENNReal.ofReal θ * U ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.ne
  have hr := (ENNReal.toReal_le_toReal hU.ne (ENNReal.add_ne_top.mpr ⟨hV, hmul⟩)).mpr h
  rw [ENNReal.toReal_add hV hmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ] at hr
  apply (ENNReal.toReal_le_toReal hU.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  calc
    U.toReal ≤ V.toReal / (1 - θ) := (le_div_iff₀ hs).mpr (by nlinarith)
    _ = (1 / (1 - θ)) * V.toReal := by ring

/-- A good-lambda distribution inequality yields the corresponding strong
positive-moment estimate, with its explicit absorption constant. -/
theorem power_moment_le_of_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hun : ∀ x, 0 ≤ u x) (hvn : ∀ x, 0 ≤ v x)
    {p a η : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hsmall : η * a ^ p < 1)
    (hfin : (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) < ∞)
    (hgood : ∀ t > 0, μ {x | t < u x} ≤ μ {x | t < v x} +
      ENNReal.ofReal η * μ {x | t < a * u x}) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - η * a ^ p)) *
        ∫⁻ x, ENNReal.ofReal (v x) ^ p ∂μ := by
  have hscale : (∫⁻ x, ENNReal.ofReal (a * u x) ^ p ∂μ) =
      ENNReal.ofReal (a ^ p) * ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ := by
    simp_rw [ENNReal.ofReal_mul ha, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg ha hp.le]
    exact lintegral_const_mul _ (hu.ennreal_ofReal.pow_const p)
  have h := power_moment_le_of_superlevel_add μ hu hv (hu.const_mul a)
    hun hvn (fun x => mul_nonneg ha (hun x)) hp (ENNReal.ofReal η) hgood
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hη] at h
  exact ennreal_absorb (mul_nonneg hη (Real.rpow_nonneg ha _)) hsmall hfin h

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The actual good-lambda estimate for finite dyadic averaging families. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

/-- A stopping cube has mean at most the parent/child volume ratio times the
stopping level. No analytic maximal estimate is assumed here. -/
theorem stoppingMean_le_of_parent {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (s : Finset (Set X)) (root : Set X)
    (hQ0 : ∀ Q ∈ s, μ Q ≠ 0) (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    {D t : ℝ≥0∞} (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q)
    {Q : Set X} (hQ : Q ∈ maximalSets (s.filter (fun Q => t < positiveSetMean μ f Q))) :
    positiveSetMean μ f Q ≤ D * t := by
  classical
  have hmax := mem_maximalSets.mp hQ
  obtain ⟨hQs, hQhigh⟩ := Finset.mem_filter.mp hmax.1
  have hQroot : Q ≠ root := by
    intro he
    subst Q
    exact (not_lt_of_ge hroot) hQhigh
  obtain ⟨P, hPs, hQP, hvol⟩ := hparent Q hQs hQroot
  have hPmean : positiveSetMean μ f P ≤ t := by
    by_contra! hP
    have hPQ := hmax.2 (Finset.mem_filter.mpr ⟨hPs, hP⟩) hQP.1
    exact hQP.2 hPQ
  have hbound : positiveSetMean μ f Q * μ Q ≤ (D * t) * μ Q := by
    calc
      _ = ∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ :=
        positiveSetMean_mul_measure μ f Q (hQ0 Q hQs) (hQtop Q hQs)
      _ ≤ ∫⁻ x in P, ENNReal.ofReal (f x) ∂μ := lintegral_mono_set hQP.1
      _ = positiveSetMean μ f P * μ P :=
        (positiveSetMean_mul_measure μ f P (hQ0 P hPs) (hQtop P hPs)).symm
      _ ≤ t * (D * μ Q) := mul_le_mul hPmean hvol bot_le bot_le
      _ = _ := by ac_rfl
  calc
    _ = (positiveSetMean μ f Q * μ Q) * (μ Q)⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel (hQ0 Q hQs) (hQtop Q hQs), mul_one]
    _ ≤ ((D * t) * μ Q) * (μ Q)⁻¹ := mul_le_mul_left hbound _
    _ = D * t := by rw [mul_assoc, ENNReal.mul_inv_cancel (hQ0 Q hQs) (hQtop Q hQs), mul_one]

/-- On each stopping cube, the weak estimate for the oscillation controls the
part where the maximal function is large and the sharp function is small.
The stopping-mean hypothesis is supplied by the dyadic parent-volume ratio. -/
theorem finite_family_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    {t β γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) (htβ : t ≤ β)
    (hstop : ∀ Q ∈ maximalSets (s.filter (fun Q => t < positiveSetMean μ f Q)),
      positiveSetMean μ f Q + t ≤ β) :
    μ {x | β < familySup s (positiveSetMean μ f) x ∧
      familySup s (setOscillation μ f) x ≤ γ * t} ≤
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  classical
  let low := s.filter (fun Q => t < positiveSetMean μ f Q)
  let stop := maximalSets low
  let E := {x | β < familySup s (positiveSetMean μ f) x ∧
    familySup s (setOscillation μ f) x ≤ γ * t}
  have hlow : low ⊆ s := Finset.filter_subset _ _
  have hstopS : stop ⊆ s := (maximalSets_subset low).trans hlow
  have hcover : E ⊆ ⋃ Q ∈ stop, E ∩ Q := by
    intro x hx
    have hxlow : x ∈ {x | t < familySup s (positiveSetMean μ f) x} :=
      htβ.trans_lt hx.1
    rw [familySup_superlevel, ← iUnion_maximalSets] at hxlow
    rcases mem_iUnion₂.mp hxlow with ⟨Q, hQ, hxQ⟩
    exact mem_iUnion₂.mpr ⟨Q, hQ, hx, hxQ⟩
  have hlocal (Q : Set X) (hQ : Q ∈ stop) : μ (E ∩ Q) ≤ γ * μ Q := by
    by_cases hE : (E ∩ Q).Nonempty
    · obtain ⟨z, hzE, hzQ⟩ := hE
      let r := s.filter (fun R => R ⊆ Q ∧ β < positiveSetMean μ f R)
      have hrs : r ⊆ s := Finset.filter_subset _ _
      have hQr : E ∩ Q ⊆ ⋃ R ∈ r, R := by
        intro x hx
        have hxhigh : x ∈ {x | β < familySup s (positiveSetMean μ f) x} := hx.1.1
        rw [familySup_superlevel] at hxhigh
        rcases mem_iUnion₂.mp hxhigh with ⟨R, hR, hxR⟩
        obtain ⟨hRs, hRhigh⟩ := Finset.mem_filter.mp hR
        have hRlow : R ∈ low := Finset.mem_filter.mpr ⟨hRs, htβ.trans_lt hRhigh⟩
        have hRQ : R ⊆ Q := by
          rcases hs R hRs Q (hstopS hQ) with h | h | h
          · exact h
          · exact (mem_maximalSets.mp hQ).2 hRlow h
          · exact (Set.disjoint_left.mp h hxR hx.2).elim
        exact mem_iUnion₂.mpr ⟨R, Finset.mem_filter.mpr ⟨hRs, hRQ, hRhigh⟩, hxR⟩
      have hweak : t * μ (⋃ R ∈ r, R) ≤
          ∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ :=
        laminar_mean_gap_weak μ f hfn (hs.mono hrs)
          (fun R hR => hm R (hrs hR)) (fun R hR => hQ0 R (hrs hR))
          (fun R hR => hQtop R (hrs hR))
          (fun R hR => (Finset.mem_filter.mp hR).2.1) (hmean Q (hstopS hQ))
          (fun R hR => (hstop Q hQ).trans (Finset.mem_filter.mp hR).2.2.le)
      have hsharp : setOscillation μ f Q ≤ γ * t :=
        (le_familySup_of_mem (hstopS hQ) hzQ).trans hzE.2
      have hbound : t * μ (E ∩ Q) ≤ t * (γ * μ Q) := by
        calc
          _ ≤ t * μ (⋃ R ∈ r, R) := mul_le_mul_right (measure_mono hQr) _
          _ ≤ _ := hweak
          _ = setOscillation μ f Q * μ Q :=
            (setOscillation_mul_measure μ f Q (hQ0 Q (hstopS hQ)) (hQtop Q (hstopS hQ))).symm
          _ ≤ (γ * t) * μ Q := mul_le_mul_left hsharp _
          _ = _ := by ac_rfl
      calc
        μ (E ∩ Q) = t⁻¹ * (t * μ (E ∩ Q)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
        _ ≤ t⁻¹ * (t * (γ * μ Q)) := mul_le_mul_right hbound _
        _ = γ * μ Q := by rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
    · simp [Set.not_nonempty_iff_eq_empty.mp hE]
  have hdisj := maximalSets_pairwiseDisjoint (hs.mono hlow)
  have hmeas (Q : Set X) (hQ : Q ∈ stop) := hm Q (hstopS hQ)
  have hsum : (∑ Q ∈ stop, μ Q) = μ (⋃ Q ∈ stop, Q) := by
    simpa only [id_eq] using (measure_biUnion_finset (μ := μ) hdisj hmeas).symm
  change μ E ≤ _
  calc
    μ E ≤ μ (⋃ Q ∈ stop, E ∩ Q) := measure_mono hcover
    _ ≤ ∑ Q ∈ stop, μ (E ∩ Q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ Q ∈ stop, γ * μ Q := Finset.sum_le_sum hlocal
    _ = γ * μ (⋃ Q ∈ stop, Q) := by rw [← Finset.mul_sum, hsum]
    _ = _ := by rw [iUnion_maximalSets, ← familySup_superlevel]

/-- The good-lambda inequality for an actual finite dyadic-type family, using
only its elementary geometric parent-volume bound. -/
theorem finite_dyadic_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    (root : Set X) {D t γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞)
    (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q) :
    μ {x | D * t + t < familySup s (positiveSetMean μ f) x ∧
      familySup s (setOscillation μ f) x ≤ γ * t} ≤
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  apply finite_family_good_lambda μ f hfn s hs hm hQ0 hQtop hmean ht0 httop
  · exact (zero_add t).symm.trans_le (add_le_add bot_le le_rfl)
  · intro Q hQ
    exact add_le_add (stoppingMean_le_of_parent μ f s root hQ0 hQtop hroot hparent hQ) le_rfl

theorem finite_dyadic_distribution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    (root : Set X) {D t γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞)
    (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q) :
    μ {x | D * t + t < familySup s (positiveSetMean μ f) x} ≤
      μ {x | γ * t < familySup s (setOscillation μ f) x} +
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  have hsub : {x | D * t + t < familySup s (positiveSetMean μ f) x} ⊆
      {x | γ * t < familySup s (setOscillation μ f) x} ∪
        {x | D * t + t < familySup s (positiveSetMean μ f) x ∧
          familySup s (setOscillation μ f) x ≤ γ * t} := by
    intro x hx
    by_cases hh : γ * t < familySup s (setOscillation μ f) x
    · exact Or.inl hh
    · exact Or.inr ⟨hx, le_of_not_gt hh⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add le_rfl (finite_dyadic_good_lambda μ f hfn s hs hm hQ0 hQtop hmean
    root ht0 httop hroot hparent)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Actual dyadic boxes obtained by repeated bisection in every coordinate. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral
open scoped ENNReal

noncomputable def dyadicBox {ι : Type*} (I : Box ι) : List (Set ι) → Box ι
  | [] => I
  | s :: l => dyadicBox (I.splitCenterBox s) l

theorem dyadicBox_le {ι : Type*} (I : Box ι) (l : List (Set ι)) : dyadicBox I l ≤ I := by
  induction l generalizing I with
  | nil => exact le_rfl
  | cons s l ih => exact (ih (I.splitCenterBox s)).trans (I.splitCenterBox_le s)

theorem dyadicBox_append {ι : Type*} (I : Box ι) (l m : List (Set ι)) :
    dyadicBox I (l ++ m) = dyadicBox (dyadicBox I l) m := by
  induction l generalizing I with
  | nil => rfl
  | cons s l ih => exact ih (I.splitCenterBox s)

/-- Any two descendants of the same box are nested or disjoint. -/
theorem dyadicBox_laminar {ι : Type*} (I : Box ι) (l m : List (Set ι)) :
    (dyadicBox I l : Set (ι → ℝ)) ⊆ dyadicBox I m ∨
      (dyadicBox I m : Set (ι → ℝ)) ⊆ dyadicBox I l ∨
        Disjoint (dyadicBox I l : Set (ι → ℝ)) (dyadicBox I m) := by
  induction l generalizing I m with
  | nil => exact Or.inr (Or.inl (dyadicBox_le I m))
  | cons s l ih =>
    cases m with
    | nil => exact Or.inl (dyadicBox_le I (s :: l))
    | cons t m =>
      by_cases h : s = t
      · subst t
        exact ih (I.splitCenterBox s) m
      · exact Or.inr (Or.inr ((I.disjoint_splitCenterBox h).mono
          (dyadicBox_le (I.splitCenterBox s) l) (dyadicBox_le (I.splitCenterBox t) m)))

noncomputable def dyadicFamily {ι : Type*} [Fintype ι] (I : Box ι) : ℕ → Finset (Set (ι → ℝ)) := by
  classical
  exact fun N => match N with
    | 0 => {(I : Set (ι → ℝ))}
    | N + 1 => insert (I : Set (ι → ℝ))
        (Finset.univ.biUnion fun s : Set ι => dyadicFamily (I.splitCenterBox s) N)

theorem exists_word_of_mem_dyadicFamily {ι : Type*} [Fintype ι]
    (I : Box ι) {N : ℕ} {A : Set (ι → ℝ)} (hA : A ∈ dyadicFamily I N) :
    ∃ l : List (Set ι), l.length ≤ N ∧ A = (dyadicBox I l : Set (ι → ℝ)) := by
  classical
  induction N generalizing I with
  | zero =>
    have h : A = (I : Set (ι → ℝ)) := by simpa [dyadicFamily] using hA
    exact ⟨[], by simp, h⟩
  | succ N ih =>
    simp only [dyadicFamily, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hA
    rcases hA with h | ⟨s, hs⟩
    · exact ⟨[], by simp, h⟩
    · obtain ⟨l, hl, rfl⟩ := ih (I.splitCenterBox s) hs
      exact ⟨s :: l, by simpa using Nat.succ_le_succ hl, rfl⟩

theorem dyadicBox_mem_dyadicFamily {ι : Type*} [Fintype ι]
    (I : Box ι) (l : List (Set ι)) {N : ℕ} (hl : l.length ≤ N) :
    (dyadicBox I l : Set (ι → ℝ)) ∈ dyadicFamily I N := by
  classical
  induction N generalizing I l with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    simp [dyadicBox, dyadicFamily]
  | succ N ih =>
    cases l with
    | nil => simp [dyadicBox, dyadicFamily]
    | cons s l =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      exact ⟨s, Finset.mem_univ s, ih (I.splitCenterBox s) l (Nat.succ_le_succ_iff.mp hl)⟩

theorem dyadicFamily_laminar {ι : Type*} [Fintype ι] (I : Box ι) (N : ℕ) :
    IsLaminar (dyadicFamily I N) := by
  intro A hA B hB
  obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hA
  obtain ⟨m, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hB
  exact dyadicBox_laminar I l m

theorem dyadicFamily_mono {ι : Type*} [Fintype ι] (I : Box ι) : Monotone (dyadicFamily I) := by
  intro N M hNM Q hQ
  obtain ⟨l, hl, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
  exact dyadicBox_mem_dyadicFamily I l (hl.trans hNM)

theorem dyadicFamily_measurable {ι : Type*} [Fintype ι] (I : Box ι) (N : ℕ)
    {A : Set (ι → ℝ)} (hA : A ∈ dyadicFamily I N) : MeasurableSet A := by
  obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hA
  exact (dyadicBox I l).measurableSet_coe

/-- Exact dyadic parent/child volume ratio. -/
theorem volume_splitCenterBox {ι : Type*} [Fintype ι] (I : Box ι) (s : Set ι) :
    volume (I.splitCenterBox s : Set (ι → ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹ * volume (I : Set (ι → ℝ)) := by
  simp only [Box.coe_eq_pi, Real.volume_pi_Ioc, Box.upper_sub_lower_splitCenterBox]
  simp_rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, ← inv_pow]
  simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  exact mul_comm _ _

theorem volume_box_ne_zero {ι : Type*} [Fintype ι] (I : Box ι) :
    volume (I : Set (ι → ℝ)) ≠ 0 := by
  rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (I.lower_lt_upper i))

theorem volume_parent_eq_mul_child {ι : Type*} [Fintype ι] (I : Box ι) (s : Set ι) :
    volume (I : Set (ι → ℝ)) = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) *
      volume (I.splitCenterBox s : Set (ι → ℝ)) := by
  rw [volume_splitCenterBox, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity :
    0 ≤ (2 : ℝ) ^ Fintype.card ι), mul_inv_cancel₀ (by positivity :
    (2 : ℝ) ^ Fintype.card ι ≠ 0), ENNReal.ofReal_one, one_mul]

theorem splitCenterBox_ssubset {ι : Type*} [Nonempty ι] (I : Box ι) (s : Set ι) :
    (I.splitCenterBox s : Set (ι → ℝ)) ⊂ (I : Set (ι → ℝ)) := by
  classical
  have hs : s ≠ sᶜ := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    by_cases hi : i ∈ s
    · exact (h ▸ hi : i ∈ sᶜ) hi
    · exact hi (h.symm ▸ (hi : i ∈ sᶜ))
  refine ⟨I.splitCenterBox_le s, ?_⟩
  intro hback
  obtain ⟨x, hx⟩ := (I.splitCenterBox sᶜ).nonempty_coe
  exact Set.disjoint_left.mp (I.disjoint_splitCenterBox hs)
    (hback (I.splitCenterBox_le sᶜ hx)) hx

/-- Every non-root member has a strict dyadic parent in the same finite family,
and the parent's volume is exactly `2^n` times the child's. -/
theorem dyadicFamily_parent {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Box ι) (N : ℕ) {Q : Set (ι → ℝ)} (hQ : Q ∈ dyadicFamily I N)
    (hroot : Q ≠ (I : Set (ι → ℝ))) :
    ∃ P ∈ dyadicFamily I N, Q ⊂ P ∧
      volume P = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) * volume Q := by
  obtain ⟨l, hl, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
  have hl0 : l ≠ [] := by
    intro h
    subst l
    exact hroot rfl
  have he : l = l.dropLast ++ [l.getLast hl0] := (List.dropLast_append_getLast hl0).symm
  have hb : dyadicBox I l = (dyadicBox I l.dropLast).splitCenterBox (l.getLast hl0) := by
    calc
      _ = dyadicBox I (l.dropLast ++ [l.getLast hl0]) := congrArg (dyadicBox I) he
      _ = _ := dyadicBox_append I l.dropLast [l.getLast hl0]
  refine ⟨(dyadicBox I l.dropLast : Set (ι → ℝ)),
    dyadicBox_mem_dyadicFamily I l.dropLast ?_, ?_, ?_⟩
  · simp only [List.length_dropLast]
    omega
  · rw [hb]
    exact splitCenterBox_ssubset (dyadicBox I l.dropLast) (l.getLast hl0)
  · rw [hb]
    exact volume_parent_eq_mul_child (dyadicBox I l.dropLast) (l.getLast hl0)

/-- The same coordinate box as a subset of the Euclidean Fourier space. -/
def euclideanBox {n : ℕ} (I : Box (Fin n)) : Set (Space n) :=
  WithLp.ofLp ⁻¹' (I : Set (Fin n → ℝ))

theorem measurable_euclideanBox {n : ℕ} (I : Box (Fin n)) : MeasurableSet (euclideanBox I) :=
  I.measurableSet_coe.preimage (PiLp.volume_preserving_ofLp (Fin n)).measurable

theorem volume_euclideanBox {n : ℕ} (I : Box (Fin n)) :
    volume (euclideanBox I) = volume (I : Set (Fin n → ℝ)) :=
  (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage I.measurableSet_coe.nullMeasurableSet

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Finite-level dyadic sharp-function estimates, with the root-average term
kept explicitly for subsequent passage to the whole space. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

private theorem ofReal_lt_finite_iff {r : ℝ} (hr : 0 ≤ r) {a : ℝ≥0∞} (ha : a ≠ ∞) :
    ENNReal.ofReal r < a ↔ r < a.toReal := by
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ha, ENNReal.toReal_ofReal hr]

/-- The finite-level sharp estimate. Its constants do not depend on the number
of scales. Only the root average remains in addition to the sharp function. -/
theorem finite_dyadic_sharp_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    (hosc : ∀ Q ∈ s, setOscillation μ f Q ≠ ∞)
    (root : Set X) (hrootfin : positiveSetMean μ f root ≠ ∞)
    {D p γ : ℝ} (hD : 0 ≤ D) (hp : 0 < p) (hγ : 0 < γ)
    (hsmall : γ * (D + 1) ^ p < 1)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ ENNReal.ofReal D * μ Q) :
    (∫⁻ x, familySup s (positiveSetMean μ f) x ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - γ * (D + 1) ^ p)) *
        ∫⁻ x, ENNReal.ofReal (max
          ((D + 1) * ((familySup s (setOscillation μ f) x).toReal / γ))
          ((D + 1) * (positiveSetMean μ f root).toReal)) ^ p ∂μ := by
  let A := D + 1
  have hA : 0 < A := by dsimp [A] <;> linarith
  let M := familySup s (positiveSetMean μ f)
  let S := familySup s (setOscillation μ f)
  let u : X → ℝ := fun x => (M x).toReal
  let v : X → ℝ := fun x => max (A * ((S x).toReal / γ))
    (A * (positiveSetMean μ f root).toReal)
  have hMfin : ∀ x, M x ≠ ∞ := familySup_ne_top s _ hmean
  have hSfin : ∀ x, S x ≠ ∞ := familySup_ne_top s _ hosc
  have hu : Measurable u := (measurable_familySup s hm _).ennreal_toReal
  have hv : Measurable v :=
    (measurable_const.mul ((measurable_familySup s hm _).ennreal_toReal.div_const γ)).max
      measurable_const
  have hun : ∀ x, 0 ≤ u x := fun _ => ENNReal.toReal_nonneg
  have hvn : ∀ x, 0 ≤ v x := fun x => (mul_nonneg hA.le
    (div_nonneg ENNReal.toReal_nonneg hγ.le)).trans (le_max_left _ _)
  have hgood (t : ℝ) (ht : 0 < t) : μ {x | t < u x} ≤
      μ {x | t < v x} + ENNReal.ofReal γ * μ {x | t < A * u x} := by
    let r := t / A
    have hr : 0 < r := div_pos ht hA
    have htr : A * r = t := mul_div_cancel₀ t hA.ne'
    by_cases hroot : positiveSetMean μ f root ≤ ENNReal.ofReal r
    · have hd := finite_dyadic_distribution μ f hfn s hs hm hQ0
        (fun Q _ => measure_ne_top μ Q) hmean root
        (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top hroot hparent
        (γ := ENNReal.ofReal γ)
      have hβ : ENNReal.ofReal D * ENNReal.ofReal r + ENNReal.ofReal r =
          ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_add (mul_nonneg hD hr.le) hr.le]
        congr 1
        dsimp [A] at htr
        nlinarith
      have hhigh : {x | ENNReal.ofReal D * ENNReal.ofReal r + ENNReal.ofReal r < M x} =
          {x | t < u x} := by
        ext x
        rw [hβ]
        exact ofReal_lt_finite_iff ht.le (hMfin x)
      have hlow : {x | ENNReal.ofReal r < M x} = {x | t < A * u x} := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ofReal_lt_finite_iff hr.le (hMfin x)]
        change r < u x ↔ t < A * u x
        rw [← htr, mul_lt_mul_iff_right₀ hA]
      have hsharp : {x | ENNReal.ofReal γ * ENNReal.ofReal r < S x} ⊆
          {x | t < v x} := by
        intro x hx
        rw [← ENNReal.ofReal_mul hγ.le] at hx
        have hx' := (ofReal_lt_finite_iff (mul_nonneg hγ.le hr.le) (hSfin x)).mp hx
        have hdiv : r < (S x).toReal / γ := (lt_div_iff₀ hγ).mpr (by simpa [mul_comm] using hx')
        have hh : t < A * ((S x).toReal / γ) := by
          rw [← htr]
          exact mul_lt_mul_of_pos_left hdiv hA
        exact hh.trans_le (le_max_left _ _)
      change μ {x | ENNReal.ofReal D * ENNReal.ofReal r + ENNReal.ofReal r < M x} ≤
        μ {x | ENNReal.ofReal γ * ENNReal.ofReal r < S x} +
          ENNReal.ofReal γ * μ {x | ENNReal.ofReal r < M x} at hd
      rw [hhigh, hlow] at hd
      exact hd.trans (add_le_add (measure_mono hsharp) le_rfl)
    · have hh : r < (positiveSetMean μ f root).toReal :=
        (ofReal_lt_finite_iff hr.le hrootfin).mp (lt_of_not_ge hroot)
      have htroot : t < A * (positiveSetMean μ f root).toReal := by
        rw [← htr]
        exact mul_lt_mul_of_pos_left hh hA
      have hsub : {x | t < u x} ⊆ {x | t < v x} :=
        fun _ _ => htroot.trans_le (le_max_right _ _)
      exact (measure_mono hsub).trans (le_add_of_nonneg_right bot_le)
  have hfin : (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) < ∞ := by
    simp_rw [show ∀ x, ENNReal.ofReal (u x) = M x from fun x => ENNReal.ofReal_toReal (hMfin x)]
    exact familySup_power_integral_lt_top μ s _ hmean hp.le
  have h := power_moment_le_of_good_lambda μ hu hv hun hvn hp hA.le hγ.le hsmall hfin hgood
  simpa only [show ∀ x, ENNReal.ofReal (u x) = M x from fun x => ENNReal.ofReal_toReal (hMfin x)] using h

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Shrinking dyadic boxes recover continuous functions from their averages. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral Filter
open scoped ENNReal Topology

theorem dyadicBox_edge {ι : Type*} (I : Box ι) (l : List (Set ι)) (i : ι) :
    (dyadicBox I l).upper i - (dyadicBox I l).lower i =
      (I.upper i - I.lower i) * (1 / 2 : ℝ) ^ l.length := by
  induction l generalizing I with
  | nil => simp [dyadicBox]
  | cons s l ih =>
    change (dyadicBox (I.splitCenterBox s) l).upper i -
      (dyadicBox (I.splitCenterBox s) l).lower i = _
    rw [ih, I.upper_sub_lower_splitCenterBox]
    simp only [List.length_cons, pow_succ]
    ring

theorem exists_dyadic_word_containing {ι : Type*} (I : Box ι) {x : ι → ℝ}
    (hx : x ∈ I) (N : ℕ) :
    ∃ l : List (Set ι), l.length = N ∧ x ∈ dyadicBox I l := by
  induction N generalizing I with
  | zero => exact ⟨[], rfl, hx⟩
  | succ N ih =>
    obtain ⟨s, hs⟩ := I.exists_mem_splitCenterBox.mpr hx
    obtain ⟨l, hl, hx⟩ := ih (I.splitCenterBox s) hs
    exact ⟨s :: l, by simp [hl], hx⟩

theorem dist_le_dyadic_mesh {ι : Type*} [Fintype ι] (I : Box ι)
    (l : List (Set ι)) {x y : ι → ℝ} (hx : x ∈ dyadicBox I l) (hy : y ∈ dyadicBox I l) :
    dist x y ≤ dist I.upper I.lower * (1 / 2 : ℝ) ^ l.length := by
  apply (dist_pi_le_iff (mul_nonneg dist_nonneg (pow_nonneg (by norm_num) _))).mpr
  intro i
  have hxi := (dyadicBox I l).mem_def.mp hx i
  have hyi := (dyadicBox I l).mem_def.mp hy i
  have hcoord : dist (x i) (y i) ≤
      (dyadicBox I l).upper i - (dyadicBox I l).lower i := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hxi.1, hxi.2, hyi.1, hyi.2],
      by linarith [hxi.1, hxi.2, hyi.1, hyi.2]⟩
  have hwidth : I.upper i - I.lower i ≤ dist I.upper I.lower := by
    simpa only [Real.dist_eq, abs_of_pos (sub_pos.mpr (I.lower_lt_upper i))] using
      dist_le_pi_dist I.upper I.lower i
  exact hcoord.trans (by rw [dyadicBox_edge]; exact mul_le_mul_of_nonneg_right hwidth (by positivity))

/-- At every point of a box, sufficiently fine dyadic descendants fit in any
prescribed neighborhood of that point. -/
theorem exists_dyadic_subbox_in_ball {ι : Type*} [Fintype ι] (I : Box ι)
    {x : ι → ℝ} (hx : x ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (Q : Set (ι → ℝ)), Q ∈ dyadicFamily I N ∧ x ∈ Q ∧ Q ⊆ Metric.ball x ε := by
  have ht : Tendsto (fun N : ℕ => dist I.upper I.lower * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1))
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨l, hl, hxl⟩ := exists_dyadic_word_containing I hx N
  refine ⟨N, (dyadicBox I l : Set (ι → ℝ)), dyadicBox_mem_dyadicFamily I l hl.le, hxl, ?_⟩
  intro y hy
  exact (dist_le_dyadic_mesh I l hy hxl).trans_lt (by simpa [hl] using hN)

/-- Lower bounds on a function give the same lower bound on its true average. -/
theorem le_positiveSetMean_of_pointwise {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hQm : MeasurableSet Q)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞)
    {c : ℝ} (hc : ∀ x ∈ Q, c ≤ f x) : ENNReal.ofReal c ≤ positiveSetMean μ f Q := by
  have hmul : ENNReal.ofReal c * μ Q ≤ positiveSetMean μ f Q * μ Q := by
    rw [positiveSetMean_mul_measure μ f Q hQ0 hQtop]
    calc
      _ = ∫⁻ _ in Q, ENNReal.ofReal c ∂μ := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' hQm (fun x hx => ENNReal.ofReal_le_ofReal (hc x hx))
  calc
    _ = (ENNReal.ofReal c * μ Q) * (μ Q)⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hQ0 hQtop, mul_one]
    _ ≤ (positiveSetMean μ f Q * μ Q) * (μ Q)⁻¹ := mul_le_mul_left hmul _
    _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hQ0 hQtop, mul_one]

/-- Continuous functions are recovered pointwise from their dyadic averages.
The statement also applies to volume restricted to the root box. -/
theorem continuousAt_le_iSup_dyadic_means {ι : Type*} [Fintype ι]
    (I : Box ι) (μ : Measure (ι → ℝ)) (f : (ι → ℝ) → ℝ)
    {x : ι → ℝ} (hx : x ∈ I) (hf : ContinuousAt f x) (hfx : 0 ≤ f x)
    (hQ0 : ∀ N Q, Q ∈ dyadicFamily I N → μ Q ≠ 0)
    (hQtop : ∀ N Q, Q ∈ dyadicFamily I N → μ Q ≠ ∞) :
    ENNReal.ofReal (f x) ≤ ⨆ N : ℕ, familySup (dyadicFamily I N) (positiveSetMean μ f) x := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  have hbfin : b ≠ ∞ := (hb.trans ENNReal.ofReal_lt_top).ne
  have hbf : b.toReal < f x := by
    simpa only [ENNReal.toReal_ofReal hfx] using
      (ENNReal.toReal_lt_toReal hbfin ENNReal.ofReal_ne_top).mpr hb
  have hnb : {y | b.toReal < f y} ∈ 𝓝 x := hf.preimage_mem_nhds (Ioi_mem_nhds hbf)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnb
  obtain ⟨N, Q, hQ, hxQ, hQball⟩ := exists_dyadic_subbox_in_ball I hx hε
  have hm := le_positiveSetMean_of_pointwise μ f Q (dyadicFamily_measurable I N hQ)
    (hQ0 N Q hQ) (hQtop N Q hQ) (fun y hy => (hball (hQball hy)).le)
  rw [ENNReal.ofReal_toReal hbfin] at hm
  exact hm.trans ((le_familySup_of_mem hQ hxQ).trans (le_iSup
    (fun N : ℕ => familySup (dyadicFamily I N) (positiveSetMean μ f) x) N))

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The finite sharp-function theorem specialized to actual dyadic boxes. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral
open scoped ENNReal

/-- Actual dyadic descendants of a coordinate box satisfy the scale-uniform
sharp estimate. All analytic and parent-geometry hypotheses are discharged. -/
theorem dyadic_box_sharp_moment {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Box ι) (N : ℕ) (f : (ι → ℝ) → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (I : Set (ι → ℝ)))
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p < 1) :
    let μ := volume.restrict (I : Set (ι → ℝ))
    let s := dyadicFamily I N
    (∫⁻ x, familySup s (positiveSetMean μ f) x ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p)) *
        ∫⁻ x, ENNReal.ofReal (max
          (((2 : ℝ) ^ Fintype.card ι + 1) * ((familySup s (setOscillation μ f) x).toReal / γ))
          (((2 : ℝ) ^ Fintype.card ι + 1) * (positiveSetMean μ f I).toReal)) ^ p ∂μ := by
  let μ := volume.restrict (I : Set (ι → ℝ))
  let s := dyadicFamily I N
  have : IsFiniteMeasure μ := ⟨by
    change volume.restrict (I : Set (ι → ℝ)) univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact I.measure_coe_lt_top volume⟩
  have hmeas (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : MeasurableSet Q :=
    dyadicFamily_measurable I N hQ
  have hμQ (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : μ Q = volume Q := by
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    change volume.restrict (I : Set (ι → ℝ)) (dyadicBox I l : Set (ι → ℝ)) = _
    rw [Measure.restrict_apply (dyadicBox I l).measurableSet_coe]
    exact congrArg volume (inter_eq_left.mpr (dyadicBox_le I l))
  have hQ0 (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : μ Q ≠ 0 := by
    rw [hμQ Q hQ]
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    exact volume_box_ne_zero _
  have hfi : Integrable f μ := hf
  have hmean (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : positiveSetMean μ f Q ≠ ∞ :=
    positiveSetMean_ne_top μ f Q hfn hfi.integrableOn (hQ0 Q hQ)
  have hosc (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : setOscillation μ f Q ≠ ∞ :=
    setOscillation_ne_top μ f Q hfi.integrableOn (hQ0 Q hQ) (measure_ne_top μ Q)
  have hI : (I : Set (ι → ℝ)) ∈ s := dyadicBox_mem_dyadicFamily I [] (by simp)
  apply finite_dyadic_sharp_moment μ f hfn s (dyadicFamily_laminar I N) hmeas hQ0
    hmean hosc (I : Set (ι → ℝ)) (hmean _ hI) (by positivity) hp hγ hsmall
  intro Q hQ hroot
  obtain ⟨P, hP, hQP, hvol⟩ := dyadicFamily_parent I N hQ hroot
  refine ⟨P, hP, hQP, ?_⟩
  rw [hμQ P hP, hμQ Q hQ]
  exact hvol.le

/-- Removing the finite-depth restriction: a pointwise bound for the mean
oscillations of a continuous function controls its full local positive moment.
The root-average term is retained explicitly. -/
theorem local_oscillation_moment_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Box ι) (f G : (ι → ℝ) → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : IntegrableOn f (I : Set (ι → ℝ)))
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p < 1)
    (hosc : ∀ N Q, Q ∈ dyadicFamily I N → ∀ x ∈ Q,
      setOscillation (volume.restrict (I : Set (ι → ℝ))) f Q ≤ ENNReal.ofReal (G x)) :
    let μ := volume.restrict (I : Set (ι → ℝ))
    (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p)) *
        ∫⁻ x, ENNReal.ofReal (max
          (((2 : ℝ) ^ Fintype.card ι + 1) * (G x / γ))
          (((2 : ℝ) ^ Fintype.card ι + 1) * (positiveSetMean μ f I).toReal)) ^ p ∂μ := by
  let μ := volume.restrict (I : Set (ι → ℝ))
  let A : ℝ := (2 : ℝ) ^ Fintype.card ι + 1
  let C := ENNReal.ofReal (1 / (1 - γ * A ^ p))
  let M : ℕ → (ι → ℝ) → ℝ≥0∞ := fun N => familySup (dyadicFamily I N) (positiveSetMean μ f)
  let V : (ι → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal
    (max (A * (G x / γ)) (A * (positiveSetMean μ f I).toReal)) ^ p
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hμQ (N : ℕ) (Q : Set (ι → ℝ)) (hQ : Q ∈ dyadicFamily I N) : μ Q = volume Q := by
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    change volume.restrict (I : Set (ι → ℝ)) (dyadicBox I l : Set (ι → ℝ)) = _
    rw [Measure.restrict_apply (dyadicBox I l).measurableSet_coe]
    exact congrArg volume (inter_eq_left.mpr (dyadicBox_le I l))
  have hQ0 (N : ℕ) (Q : Set (ι → ℝ)) (hQ : Q ∈ dyadicFamily I N) : μ Q ≠ 0 := by
    rw [hμQ N Q hQ]
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    exact volume_box_ne_zero _
  have hQtop (N : ℕ) (Q : Set (ι → ℝ)) (hQ : Q ∈ dyadicFamily I N) : μ Q ≠ ∞ := by
    rw [hμQ N Q hQ]
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    exact (dyadicBox I l).measure_coe_lt_top volume |>.ne
  have hN (N : ℕ) : (∫⁻ x, M N x ^ p ∂μ) ≤ C * ∫⁻ x, V x ∂μ := by
    have h := dyadic_box_sharp_moment I N f hfn hf hp hγ hsmall
    refine h.trans (mul_le_mul_right (lintegral_mono (fun x => ?_)) C)
    have hS : familySup (dyadicFamily I N) (setOscillation μ f) x ≤ ENNReal.ofReal (G x) := by
      apply iSup_le
      intro Q
      by_cases hx : x ∈ Q.val
      · simpa only [Set.indicator_of_mem hx] using hosc N Q.val Q.property x hx
      · simp only [Set.indicator_of_notMem hx]
        exact bot_le
    have hSr : (familySup (dyadicFamily I N) (setOscillation μ f) x).toReal ≤ G x := by
      simpa only [ENNReal.toReal_ofReal (hGn x)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    apply ENNReal.rpow_le_rpow _ hp.le
    apply ENNReal.ofReal_le_ofReal
    exact max_le_max (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSr hγ.le) hA) le_rfl
  have hmeas (N : ℕ) : Measurable (M N) :=
    measurable_familySup _ (fun Q hQ => dyadicFamily_measurable I N hQ) _
  have hmono : Monotone M := fun N K hNK x =>
    familySup_mono (dyadicFamily_mono I hNK) _ x
  change (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) ≤ C * ∫⁻ x, V x ∂μ
  calc
    _ ≤ ∫⁻ x, (⨆ N, M N x) ^ p ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem I.measurableSet_coe] with x hx
      exact ENNReal.rpow_le_rpow
        (continuousAt_le_iSup_dyadic_means I μ f hx hfc.continuousAt (hfn x) hQ0 hQtop) hp.le
    _ = ∫⁻ x, ⨆ N, M N x ^ p ∂μ := by
      apply lintegral_congr
      intro x
      exact (ENNReal.orderIsoRpow p hp).map_iSup (fun N => M N x)
    _ = ⨆ N, ∫⁻ x, M N x ^ p ∂μ :=
      lintegral_iSup (fun N => (hmeas N).pow_const p)
        (fun N K hNK x => ENNReal.rpow_le_rpow (hmono hNK x) hp.le)
    _ ≤ _ := iSup_le hN

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Separating and controlling the root-average error in the sharp estimate. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral
open scoped ENNReal

theorem positiveSetMean_restrict_of_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {Q I : Set X} (hQ : MeasurableSet Q) (hQI : Q ⊆ I) :
    positiveSetMean (μ.restrict I) f Q = positiveSetMean μ f Q := by
  simp only [positiveSetMean, Measure.restrict_restrict_of_subset hQI,
    Measure.restrict_apply hQ, inter_eq_left.mpr hQI]

theorem setOscillation_restrict_of_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {Q I : Set X} (hQ : MeasurableSet Q) (hQI : Q ⊆ I) :
    setOscillation (μ.restrict I) f Q = setOscillation μ f Q := by
  simp only [setOscillation, positiveSetMean_restrict_of_subset μ f hQ hQI,
    Measure.restrict_restrict_of_subset hQI, Measure.restrict_apply hQ,
    inter_eq_left.mpr hQI]

/-- The root mean contributes an error proportional to the negative power
`measure(root)^(1-p)`, with the global first moment as coefficient. -/
theorem positiveSetMean_root_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) {p : ℝ} (hp : 0 ≤ p) :
    positiveSetMean μ f Q ^ p * μ Q ≤
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ p * μ Q ^ (1 - p) := by
  calc
    _ ≤ ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) / μ Q) ^ p * μ Q := by
      apply mul_le_mul_left
      apply ENNReal.rpow_le_rpow _ hp
      exact ENNReal.div_le_div_right (setLIntegral_le_lintegral Q _) (μ Q)
    _ = _ := by
      rw [ENNReal.div_rpow_of_nonneg _ _ hp, ENNReal.rpow_sub _ _ hQ0 hQtop,
        ENNReal.rpow_one]
      simp only [div_eq_mul_inv]
      ac_rfl

/-- Splitting the maximum in the local sharp estimate leaves a multiple of
the oscillation majorant's moment and the explicit root-average error. -/
theorem lintegral_max_scaled {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : X → ℝ) (_ : ∀ x, 0 ≤ G x)
    {A b γ p : ℝ} (hA : 0 ≤ A) (_ : 0 ≤ b) (hγ : 0 < γ) (hp : 0 ≤ p) :
    (∫⁻ x, ENNReal.ofReal (max (A * (G x / γ)) (A * b)) ^ p ∂μ) ≤
      ENNReal.ofReal (A / γ) ^ p * (∫⁻ x, ENNReal.ofReal (G x) ^ p ∂μ) +
        (ENNReal.ofReal A ^ p * ENNReal.ofReal b ^ p) * μ univ := by
  have hc (x : X) : ENNReal.ofReal (A * (G x / γ)) ^ p =
      ENNReal.ofReal (A / γ) ^ p * ENNReal.ofReal (G x) ^ p := by
    rw [show A * (G x / γ) = (A / γ) * G x by ring,
      ENNReal.ofReal_mul (div_nonneg hA hγ.le), ENNReal.mul_rpow_of_nonneg _ _ hp]
  have hb' : ENNReal.ofReal (A * b) ^ p =
      ENNReal.ofReal A ^ p * ENNReal.ofReal b ^ p := by
    rw [ENNReal.ofReal_mul hA, ENNReal.mul_rpow_of_nonneg _ _ hp]
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal (A / γ) ^ p * ENNReal.ofReal (G x) ^ p) +
        (ENNReal.ofReal A ^ p * ENNReal.ofReal b ^ p) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rcases le_total (A * (G x / γ)) (A * b) with h | h
      · rw [max_eq_right h, hb']
        exact le_add_of_nonneg_left bot_le
      · rw [max_eq_left h, hc]
        exact le_add_of_nonneg_right bot_le
    _ = _ := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top),
        lintegral_const]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Cube geometry and exhaustion used to remove the root-average term. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral Filter
open scoped ENNReal Topology

def IsCubeBox {ι : Type*} (I : Box ι) : Prop :=
  ∀ i j, I.upper i - I.lower i = I.upper j - I.lower j

theorem IsCubeBox.dyadicBox {ι : Type*} {I : Box ι} (hI : IsCubeBox I)
    (l : List (Set ι)) : IsCubeBox (dyadicBox I l) := by
  intro i j
  rw [dyadicBox_edge, dyadicBox_edge, hI i j]

def expandingCube (ι : Type*) (N : ℕ) : Box ι where
  lower := fun _ => -((N : ℝ) + 1)
  upper := fun _ => (N : ℝ) + 1
  lower_lt_upper := fun _ => by linarith [Nat.cast_nonneg (α := ℝ) N]

theorem expandingCube_isCube (ι : Type*) (N : ℕ) : IsCubeBox (expandingCube ι N) :=
  fun _ _ => rfl

theorem expandingCube_mono (ι : Type*) : Monotone (fun N => (expandingCube ι N : Set (ι → ℝ))) := by
  intro N M hNM x hx i
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hi := hx i
  change -((N : ℝ) + 1) < x i ∧ x i ≤ (N : ℝ) + 1 at hi
  change -((M : ℝ) + 1) < x i ∧ x i ≤ (M : ℝ) + 1
  constructor <;> linarith [hi.1, hi.2]

theorem iUnion_expandingCube (ι : Type*) [Fintype ι] :
    (⋃ N, (expandingCube ι N : Set (ι → ℝ))) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  apply mem_iUnion.mpr
  refine ⟨N, ?_⟩
  intro i
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  change -((N : ℝ) + 1) < x i ∧ x i ≤ (N : ℝ) + 1
  constructor <;> linarith [neg_abs_le (x i), le_abs_self (x i)]

theorem volume_univ_pi_real (ι : Type*) [Fintype ι] [Nonempty ι] :
    volume (univ : Set (ι → ℝ)) = ∞ := by
  simp [volume_pi]

theorem tendsto_volume_expandingCube (ι : Type*) [Fintype ι] [Nonempty ι] :
    Tendsto (fun N => volume (expandingCube ι N : Set (ι → ℝ))) atTop (𝓝 ∞) := by
  simpa only [Function.comp_def, iUnion_expandingCube, volume_univ_pi_real] using
    (tendsto_measure_iUnion_atTop (μ := volume) (expandingCube_mono ι))

theorem tendsto_volume_expandingCube_rpow (ι : Type*) [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N => volume (expandingCube ι N : Set (ι → ℝ)) ^ (1 - p)) atTop (𝓝 0) := by
  simpa only [ENNReal.top_rpow_of_neg (sub_neg.mpr hp)] using
    (tendsto_volume_expandingCube ι).ennrpow_const (1 - p)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The global sharp-function moment estimate, with the root term removed. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral Filter
open scoped ENNReal Topology

/-- Pointwise control of the actual mean oscillation on every cube controls
the global positive `p` moment. The first-moment hypothesis is used only to
remove the expanding-root error, not as a substitute for the conclusion. -/
theorem global_oscillation_moment_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (f G : (ι → ℝ) → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : Integrable f)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p < 1)
    (hosc : ∀ Q : Box ι, IsCubeBox Q → ∀ x ∈ Q,
      setOscillation volume f Q ≤ ENNReal.ofReal (G x)) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ p) ≤
      ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p)) *
        (ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι + 1) / γ) ^ p *
          ∫⁻ x, ENNReal.ofReal (G x) ^ p) := by
  let A : ℝ := (2 : ℝ) ^ Fintype.card ι + 1
  let C : ℝ≥0∞ := ENNReal.ofReal (1 / (1 - γ * A ^ p))
  let B : ℝ≥0∞ := ENNReal.ofReal (A / γ) ^ p
  let F : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (f x)
  let V : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (G x) ^ p
  let E : ℝ≥0∞ := ENNReal.ofReal A ^ p * F ^ p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hF : F ≠ ∞ := by
    have hi := hf.hasFiniteIntegral
    change (∫⁻ x, ‖f x‖ₑ) < ∞ at hi
    simpa only [Real.enorm_eq_ofReal (hfn _)] using hi.ne
  have hE : E ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hp0.le hF)
  have hlocal (I : Box ι) (hI : IsCubeBox I) :
      (∫⁻ x in (I : Set (ι → ℝ)), ENNReal.ofReal (f x) ^ p) ≤
        C * (B * V + E * volume (I : Set (ι → ℝ)) ^ (1 - p)) := by
    let μ := volume.restrict (I : Set (ι → ℝ))
    have hoscl : ∀ N Q, Q ∈ dyadicFamily I N → ∀ x ∈ Q,
        setOscillation μ f Q ≤ ENNReal.ofReal (G x) := by
      intro N Q hQ x hx
      obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
      exact (setOscillation_restrict_of_subset volume f (dyadicBox I l).measurableSet_coe
        (dyadicBox_le I l)).trans_le (hosc (dyadicBox I l) (hI.dyadicBox l) x hx)
    have hi := local_oscillation_moment_bound I f G hfn hGn hfc hf.integrableOn
      hp0 hγ hsmall hoscl
    have hsplit := lintegral_max_scaled μ G hGn hA
      (ENNReal.toReal_nonneg : 0 ≤ (positiveSetMean μ f I).toReal) hγ hp0.le
    have hmean : positiveSetMean volume f I ≠ ∞ :=
      positiveSetMean_ne_top volume f I hfn hf.integrableOn (volume_box_ne_zero I)
    have hr : positiveSetMean μ f I = positiveSetMean volume f I :=
      positiveSetMean_restrict_of_subset volume f I.measurableSet_coe le_rfl
    have hμ : μ univ = volume (I : Set (ι → ℝ)) := by simp [μ]
    conv at hsplit => rhs; rw [hr, ENNReal.ofReal_toReal hmean, hμ]
    refine hi.trans ((mul_le_mul_right hsplit C).trans ?_)
    apply mul_le_mul_right
    apply add_le_add
    · exact mul_le_mul_right (setLIntegral_le_lintegral (I : Set (ι → ℝ)) _) B
    · change (ENNReal.ofReal A ^ p * positiveSetMean volume f I ^ p) * volume (I : Set (ι → ℝ)) ≤
        (ENNReal.ofReal A ^ p * F ^ p) * volume (I : Set (ι → ℝ)) ^ (1 - p)
      simpa only [mul_assoc] using mul_le_mul_right
        (positiveSetMean_root_error volume f I (volume_box_ne_zero I)
          (I.measure_coe_lt_top volume).ne hp0.le) (ENNReal.ofReal A ^ p)
  have hsup : (⨆ N, ∫⁻ x in (expandingCube ι N : Set (ι → ℝ)), ENNReal.ofReal (f x) ^ p) =
      ∫⁻ x, ENNReal.ofReal (f x) ^ p := by
    rw [← setLIntegral_iUnion_of_directed _ (expandingCube_mono ι).directed_le,
      iUnion_expandingCube, Measure.restrict_univ]
  have hlimLeft : Tendsto
      (fun N => ∫⁻ x in (expandingCube ι N : Set (ι → ℝ)), ENNReal.ofReal (f x) ^ p)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ^ p)) := by
    rw [← hsup]
    apply tendsto_atTop_iSup
    intro N M hNM
    exact lintegral_mono' (Measure.restrict_mono_set volume ((expandingCube_mono ι) hNM)) le_rfl
  have hlimError : Tendsto
      (fun N => E * volume (expandingCube ι N : Set (ι → ℝ)) ^ (1 - p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (tendsto_volume_expandingCube_rpow ι hp) (Or.inr hE)
  have hlimRight : Tendsto
      (fun N => C * (B * V + E * volume (expandingCube ι N : Set (ι → ℝ)) ^ (1 - p)))
      atTop (𝓝 (C * (B * V))) := by
    simpa only [add_zero] using ENNReal.Tendsto.const_mul
      (tendsto_const_nhds.add hlimError) (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' hlimLeft hlimRight
    (fun N => hlocal (expandingCube ι N) (expandingCube_isCube ι N))

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Comparison constants and norm forms of the checked sharp inequality. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral Filter
open scoped ENNReal Topology

theorem positiveSetMean_toReal_eq_setAverage {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f Q μ) :
    (positiveSetMean μ f Q).toReal = ⨍ x in Q, f x ∂μ := by
  rw [positiveSetMean, ← ofReal_setAverage hf (Eventually.of_forall hfn),
    ENNReal.toReal_ofReal (show 0 ≤ ⨍ x in Q, f x ∂μ from integral_nonneg hfn)]

theorem enorm_setAverage_le {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (μ : Measure X) (f : X → H) (Q : Set X) :
    ‖⨍ x in Q, f x ∂μ‖ₑ ≤ (∫⁻ x in Q, ‖f x‖ₑ ∂μ) / μ Q := by
  rw [← setLAverage_eq]
  exact enorm_integral_le_lintegral_enorm f

/-- Passing from any comparison constant to the actual mean costs at most
two. This is the factor used after the low/middle/high decomposition. -/
theorem setOscillation_le_twice_centered {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f Q μ) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) (c : ℝ) :
    setOscillation μ f Q ≤ 2 * ((∫⁻ x in Q, ‖f x - c‖ₑ ∂μ) / μ Q) := by
  let a : ℝ := ⨍ x in Q, f x ∂μ
  let E : ℝ≥0∞ := ∫⁻ x in Q, ‖f x - c‖ₑ ∂μ
  have hc : IntegrableOn (fun _ : X => c) Q μ := integrableOn_const hQtop
  have hgap : ‖a - c‖ₑ ≤ E / μ Q := by
    have he : (⨍ x in Q, f x - c ∂μ) = a - c := by
      have h1 : (⨍ x in Q, f x - c ∂μ) = (⨍ x in Q, f x ∂μ) - ⨍ _x in Q, c ∂μ := by
        simp only [setAverage_eq]
        rw [integral_sub hf hc, smul_sub]
      rw [h1, setAverage_const hQ0 hQtop]
    rw [← he]
    exact enorm_setAverage_le μ (fun x => f x - c) Q
  rw [setOscillation, positiveSetMean_toReal_eq_setAverage μ f Q hfn hf]
  calc
    _ ≤ (E + ‖a - c‖ₑ * μ Q) / μ Q := by
      apply ENNReal.div_le_div_right
      calc
        _ ≤ ∫⁻ x in Q, ‖f x - c‖ₑ + ‖a - c‖ₑ ∂μ := by
          apply lintegral_mono
          intro x
          change ‖f x - a‖ₑ ≤ ‖f x - c‖ₑ + ‖a - c‖ₑ
          rw [show f x - a = (f x - c) - (a - c) by ring]
          exact enorm_sub_le
        _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ (E + (E / μ Q) * μ Q) / μ Q :=
      ENNReal.div_le_div_right (add_le_add le_rfl (mul_le_mul_left hgap (μ Q))) (μ Q)
    _ = _ := by
      rw [ENNReal.div_mul_cancel hQ0 hQtop, ← two_mul]
      simp only [E, div_eq_mul_inv, mul_assoc]

/-- Norm form of the global cube-oscillation estimate. -/
theorem eLpNorm_le_of_cube_oscillation {ι : Type*} [Fintype ι] [Nonempty ι]
    (f G : (ι → ℝ) → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : Integrable f) (hG : AEStronglyMeasurable G)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p < 1)
    (hosc : ∀ Q : Box ι, IsCubeBox Q → ∀ x ∈ Q,
      setOscillation volume f Q ≤ ENNReal.ofReal (G x)) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι + 1) / γ) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp0.le, Real.enorm_eq_ofReal (hfn _),
    Real.enorm_eq_ofReal (hGn _)]
  have h := ENNReal.rpow_le_rpow
    (global_oscillation_moment_bound f G hfn hGn hfc hf hp hγ hsmall hosc)
    (one_div_pos.mpr hp0).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h
  simpa only [mul_assoc] using h

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Transport of the sharp inequality to the Euclidean Fourier space. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral
open scoped ENNReal

theorem setLIntegral_euclideanBox {n : ℕ} (g : Space n → ℝ≥0∞) (Q : Box (Fin n)) :
    (∫⁻ x in euclideanBox Q, g x) =
      ∫⁻ x in (Q : Set (Fin n → ℝ)), g (WithLp.toLp 2 x) := by
  simpa only [euclideanBox, WithLp.toLp_ofLp] using
    (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      (fun x => g (WithLp.toLp 2 x)) (Q : Set (Fin n → ℝ))

theorem positiveSetMean_euclideanBox {n : ℕ} (f : Space n → ℝ) (Q : Box (Fin n)) :
    positiveSetMean volume f (euclideanBox Q) =
      positiveSetMean volume (fun x => f (WithLp.toLp 2 x)) Q := by
  rw [positiveSetMean, positiveSetMean, setLIntegral_euclideanBox, volume_euclideanBox]

theorem setOscillation_euclideanBox {n : ℕ} (f : Space n → ℝ) (Q : Box (Fin n)) :
    setOscillation volume f (euclideanBox Q) =
      setOscillation volume (fun x => f (WithLp.toLp 2 x)) Q := by
  rw [setOscillation, setOscillation, positiveSetMean_euclideanBox,
    setLIntegral_euclideanBox, volume_euclideanBox]

/-- The global cube-oscillation norm estimate for the actual Euclidean space
on which the Fourier operators act. -/
theorem eLpNorm_le_of_euclidean_cube_oscillation {n : ℕ} [NeZero n]
    (f G : Space n → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : Integrable f) (hG : AEStronglyMeasurable G)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ n + 1) ^ p < 1)
    (hosc : ∀ Q : Box (Fin n), IsCubeBox Q → ∀ x ∈ euclideanBox Q,
      setOscillation volume f (euclideanBox Q) ≤ ENNReal.ofReal (G x)) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ n + 1) / γ) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have h := eLpNorm_le_of_cube_oscillation
    (f ∘ WithLp.toLp 2) (G ∘ WithLp.toLp 2)
    (fun x => hfn _) (fun x => hGn _)
    (hfc.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)))
    ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_of_integrable hf)
    (hG.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin n)))
    hp hγ (by simpa only [Fintype.card_fin] using hsmall) ?_
  · rw [eLpNorm_comp_measurePreserving hfc.aestronglyMeasurable (PiLp.volume_preserving_toLp (Fin n)),
      eLpNorm_comp_measurePreserving hG (PiLp.volume_preserving_toLp (Fin n))] at h
    simpa only [Fintype.card_fin] using h
  · intro Q hQ x hx
    change setOscillation volume (fun x => f (WithLp.toLp 2 x)) Q ≤ _
    rw [← setOscillation_euclideanBox]
    exact hosc Q hQ (WithLp.toLp 2 x) hx

/-- The form used by the convolution decomposition: the comparison constant
may depend on the cube, and need not be the mean of the function. -/
theorem eLpNorm_le_of_euclidean_centered_oscillation {n : ℕ} [NeZero n]
    (f G : Space n → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : Integrable f) (hG : AEStronglyMeasurable G)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ n + 1) ^ p < 1)
    (hosc : ∀ Q : Box (Fin n), IsCubeBox Q → ∃ c : ℝ, ∀ x ∈ euclideanBox Q,
      (∫⁻ y in euclideanBox Q, ‖f y - c‖ₑ) / volume (euclideanBox Q) ≤ ENNReal.ofReal (G x)) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      2 * ((ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ n + 1) / γ)) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have h := eLpNorm_le_of_euclidean_cube_oscillation f (fun x => 2 * G x) hfn
    (fun x => mul_nonneg (by norm_num) (hGn x)) hfc hf (hG.const_mul 2)
    hp hγ hsmall ?_
  · have he : eLpNorm (fun x => 2 * G x) (ENNReal.ofReal p) volume =
        2 * eLpNorm G (ENNReal.ofReal p) volume := by
      change eLpNorm ((2 : ℝ) • G) (ENNReal.ofReal p) volume = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [he] at h
    convert h using 1 <;> first | (with_reducible_and_instances rfl) | (ac_rfl)
  · intro Q hQ x hx
    obtain ⟨c, hc⟩ := hosc Q hQ
    have hQ0 : volume (euclideanBox Q) ≠ 0 := by
      rw [volume_euclideanBox]
      exact volume_box_ne_zero Q
    have hQtop : volume (euclideanBox Q) ≠ ∞ := by
      rw [volume_euclideanBox]
      exact (Q.measure_coe_lt_top volume).ne
    have h := (setOscillation_le_twice_centered volume f (euclideanBox Q) hfn
      hf.integrableOn hQ0 hQtop c).trans (mul_le_mul_right (hc x hx) 2)
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Mean-value and maximal-function bounds for the low-frequency group. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Metric
open scoped ENNReal

/-- Polynomial decay changes by a bounded factor within one rescaled unit. -/
theorem polynomial_decay_nearby {E : Type*} [NormedAddCommGroup E]
    {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) {u v : E}
    (huv : a * dist u v ≤ 1) :
    (a * ‖u‖ + 1) ^ (-q) ≤ (2 : ℝ) ^ q * (a * ‖v‖ + 1) ^ (-q) := by
  have htri : ‖v‖ ≤ ‖u‖ + dist u v := by
    simpa only [dist_eq_norm, norm_sub_rev u v] using norm_le_insert' v u
  have hb : (a * ‖v‖ + 1) / 2 ≤ a * ‖u‖ + 1 := by
    have h := mul_le_mul_of_nonneg_left htri ha
    nlinarith [norm_nonneg u, mul_nonneg ha (norm_nonneg u)]
  calc
    _ ≤ ((a * ‖v‖ + 1) / 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hq)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num) (-q),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      ring

/-- A decaying derivative controls oscillation between two points lying
within one rescaled unit of an arbitrary comparison point. -/
theorem kernel_variation_of_deriv {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hC : 0 ≤ C)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    {x c z : Space n} (hx : a * dist x z ≤ 1) (hc : a * dist c z ≤ 1) :
    ‖K x - K c‖ ≤ (C * 2 ^ q * a * dist x c) *
      (a ^ n * (a * ‖z‖ + 1) ^ (-q)) := by
  have hxb : x ∈ closedBall z (1 / a) := (mem_closedBall).2 ((le_div_iff₀ ha).2 (by nlinarith [hx]))
  have hcb : c ∈ closedBall z (1 / a) := (mem_closedBall).2 ((le_div_iff₀ ha).2 (by nlinarith [hc]))
  have hb (u : Space n) (hu : u ∈ closedBall z (1 / a)) :
      ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (2 ^ q * (a * ‖z‖ + 1) ^ (-q)) := by
    apply (hK u).trans
    apply mul_le_mul_of_nonneg_left
    · apply polynomial_decay_nearby hq ha.le
      have hu' := (le_div_iff₀ ha).1 (mem_closedBall.mp hu)
      nlinarith
    · positivity
  have h := (convex_closedBall z (1 / a)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hKd u) hb hcb hxb
  calc
    _ ≤ (C * (a ^ n * a) * (2 ^ q * (a * ‖z‖ + 1) ^ (-q))) * ‖x - c‖ := h
    _ = _ := by rw [dist_eq_norm]; ring

/-- Actual convolution oscillation, bounded by the scalar maximal function
at any nearby point. This supplies the small factor `a * dist x c`. -/
theorem convolution_variation_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 < q) (hC : 0 ≤ C)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f) {x c z : Space n}
    (hx : a * dist x z ≤ 1) (hc : a * dist c z ≤ 1)
    (hix : Integrable (fun y => f y • K (x - y)))
    (hic : Integrable (fun y => f y • K (c - y))) :
    ‖(∫ y, f y • K (x - y)) - ∫ y, f y • K (c - y)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * a * dist x c) *
        (polynomialKernelMass n q * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let D : Space n → H := fun w => K (w + (x - z)) - K (w + (c - z))
  have hD (w : Space n) : ‖D w‖ₑ ≤ ENNReal.ofReal (C * 2 ^ q * a * dist x c) *
      (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖w‖ + 1) ^ (-q))) := by
    have h := kernel_variation_of_deriv ha hq.le hC hKd hK
      (x := w + (x - z)) (c := w + (c - z)) (z := w)
      (by simpa only [dist_eq_norm, add_sub_cancel_left] using hx)
      (by simpa only [dist_eq_norm, add_sub_cancel_left] using hc)
    have hd : dist (w + (x - z)) (w + (c - z)) = dist x c := by
      simp only [dist_eq_norm]
      congr 1
      abel
    rw [hd] at h
    simpa only [D, ofReal_norm, ENNReal.ofReal_mul (by positivity : 0 ≤ C * 2 ^ q * a * dist x c),
      ENNReal.ofReal_mul (pow_nonneg ha.le n)] using ENNReal.ofReal_le_ofReal h
  have h := enorm_kernel_convolution_le_maximal ha hq hf hD z
  rw [← integral_sub hix hic]
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  dsimp [D]
  rw [smul_sub]
  congr 2 <;> abel_nf

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Off-diagonal decay for the high-frequency group. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Metric
open scoped ENNReal

theorem polynomial_decay_tail {a R q r t : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hqr : r ≤ q) (ht : R ≤ t) :
    (a * t + 1) ^ (-q) ≤ (a * R) ^ (r - q) * (a * t + 1) ^ (-r) := by
  have ht0 : 0 < t := hR.trans_le ht
  have hb : 0 < a * t + 1 := by positivity
  have hpow : (a * t + 1) ^ (r - q) ≤ (a * R) ^ (r - q) := by
    apply Real.rpow_le_rpow_of_nonpos (mul_pos ha hR) _ (sub_nonpos.mpr hqr)
    nlinarith
  calc
    _ = (a * t + 1) ^ (r - q) * (a * t + 1) ^ (-r) := by
      rw [← Real.rpow_add hb]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hb.le _)

theorem polynomial_decay_of_half_shift {E : Type*} [NormedAddCommGroup E]
    {a q R : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    {w v : E} (hw : R ≤ ‖w‖) (hv : ‖v‖ ≤ R / 2) :
    (a * ‖w + v‖ + 1) ^ (-q) ≤ 2 ^ q * (a * ‖w‖ + 1) ^ (-q) := by
  have htri : ‖w‖ ≤ ‖w + v‖ + ‖v‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (w + v) v
  have hrel : ‖w‖ ≤ 2 * ‖w + v‖ := by linarith
  have hb : (a * ‖w‖ + 1) / 2 ≤ a * ‖w + v‖ + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hrel ha]
  calc
    _ ≤ ((a * ‖w‖ + 1) / 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hq)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num) (-q),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      ring

/-- A polynomial tail may be traded for a small scale factor while retaining
an integrable polynomial kernel. The exponents `q > r > n` can be chosen
once and for all; with `q=n+3`, taking `r=n+1` gives quadratic tail gain. -/
theorem enorm_truncated_shifted_kernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a R q r C : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hq : 0 ≤ q) (hqr : r ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {v : Space n} (hv : ‖v‖ ≤ R / 2) (w : Space n) :
    ‖(if R ≤ ‖w‖ then K (w + v) else 0)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * R) ^ (r - q)) *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖w‖ + 1) ^ (-r))) := by
  split_ifs with hw
  · have h : ‖K (w + v)‖ ≤ (C * 2 ^ q * (a * R) ^ (r - q)) *
        (a ^ n * (a * ‖w‖ + 1) ^ (-r)) := by
      calc
        _ ≤ C * a ^ n * (2 ^ q * (a * ‖w‖ + 1) ^ (-q)) :=
          (hK _).trans (mul_le_mul_of_nonneg_left
            (polynomial_decay_of_half_shift ha.le hq hw hv) (by positivity))
        _ ≤ C * a ^ n * (2 ^ q * ((a * R) ^ (r - q) * (a * ‖w‖ + 1) ^ (-r))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (polynomial_decay_tail ha hR hqr hw) (by positivity)
        _ = _ := by ring
    simpa only [ofReal_norm, ENNReal.ofReal_mul
      (by positivity : 0 ≤ C * 2 ^ q * (a * R) ^ (r - q)),
      ENNReal.ofReal_mul (pow_nonneg ha.le n)] using ENNReal.ofReal_le_ofReal h
  · simp only [enorm_zero]
    exact bot_le

/-- Off-diagonal convolutions enjoy the tail scale gain uniformly in the
center and the displacement of the output point. -/
theorem tail_convolution_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a R q r C : ℝ} (ha : 0 < a) (hR : 0 < R) (hr : 0 < r)
    (hqr : r ≤ q) (hC : 0 ≤ C) {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f) {x z : Space n}
    (hx : dist x z ≤ R / 2)
    (hfzero : ∀ y, dist y z < R → f y = 0) :
    ‖∫ y, f y • K (x - y)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * R) ^ (r - q)) *
        (polynomialKernelMass n r * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let D : Space n → H := fun w => if R ≤ ‖w‖ then K (w + (x - z)) else 0
  have hD := enorm_truncated_shifted_kernel ha hR (hr.le.trans hqr) hqr hC hK
    (v := x - z) (by simpa only [dist_eq_norm] using hx)
  have h := enorm_kernel_convolution_le_maximal ha hr hf hD z
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  split_ifs with hy
  · congr 2
    abel
  · have hf0 := hfzero y (by simpa only [dist_eq_norm, norm_sub_rev y z] using lt_of_not_ge hy)
    simp only [hf0, zero_smul, smul_zero]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Regularity of the actual convolutions entering the finite-vector sharp
argument. In particular its `L¹` hypothesis follows from kernel decay. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal Convolution

noncomputable def convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) : H :=
  ∫ y, f y • K (x - y)

theorem integrable_convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f) (hK : Integrable K) :
    Integrable (convolveKernel K f) :=
  hf.integrable_convolution (L := ContinuousLinearMap.lsmul ℂ ℂ) hK

theorem continuous_convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖)) :
    Continuous (convolveKernel K f) :=
  hB.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.lsmul ℂ ℂ) hf hK

theorem integrable_convolveKernel_integrand {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖)) (x : Space n) :
    Integrable (fun y => f y • K (x - y)) := by
  have hb : BddAbove ((fun i => ‖K i‖) '' ((fun t => x - t) ⁻¹' univ)) := by
    simpa only [preimage_univ, image_univ] using hB
  exact hb.convolutionExistsAt (L := ContinuousLinearMap.lsmul ℂ ℂ) MeasurableSet.univ
    (subset_univ _) hf.integrableOn hK.aestronglyMeasurable

theorem norm_convolveKernel_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) {B : ℝ} (hB : ∀ x, ‖K x‖ ≤ B) (x : Space n) :
    ‖convolveKernel K f x‖ ≤ (∫ y, ‖f y‖) * B := by
  have hbi : BddAbove (range fun x => ‖K x‖) := ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  calc
    _ ≤ ∫ y, ‖f y • K (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f y‖ * B := by
      apply integral_mono (integrable_convolveKernel_integrand hf hK hbi x).norm (hf.norm.mul_const B)
      intro y
      dsimp only
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

/-- Polynomial kernel decay supplies the global first moment required to
remove the root-average error in the sharp-function argument. -/
theorem integrable_of_polynomial_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a q C : ℝ} (ha : 0 < a) (hq : (n : ℝ) < q)
    {K : Space n → H} (hKm : AEStronglyMeasurable K)
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q)) :
    Integrable K := by
  refine ⟨hKm, ?_⟩
  change (∫⁻ u, ‖K u‖ₑ) < ∞
  have hmass : (∫⁻ u : Space n, ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q))) < ∞ := by
    have h := polynomial_kernel_mass_scaling ha q (0 : Space n)
    simp only [dist_zero_right] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (polynomialKernelMass_lt_top hq)
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (C * a ^ n) * ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q)) := by
      apply lintegral_mono
      intro u
      have h := ENNReal.ofReal_le_ofReal (hK u)
      rw [ofReal_norm, ENNReal.ofReal_mul' (Real.rpow_nonneg (by positivity) _)] at h
      exact h
    _ = ENNReal.ofReal (C * a ^ n) * ∫⁻ u : Space n, ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass

theorem bounded_of_polynomial_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a q C : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q)) :
    ∀ u, ‖K u‖ ≤ C * a ^ n := by
  intro u
  calc
    _ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q) := hK u
    _ ≤ C * a ^ n * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_nonneg ha (norm_nonneg u)])
        (neg_nonpos.mpr hq)) (mul_nonneg hC (pow_nonneg ha _))
    _ = _ := mul_one _

/-- Exact local/tail splitting of the actual convolution, justified by
integrability of both summands. -/
theorem convolveKernel_indicator_add_compl {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖))
    {P : Set (Space n)} (hP : MeasurableSet P) (x : Space n) :
    convolveKernel K f x = convolveKernel K (P.indicator f) x +
      convolveKernel K (Pᶜ.indicator f) x := by
  rw [convolveKernel, convolveKernel, convolveKernel, ← integral_add
    (integrable_convolveKernel_integrand (hf.indicator hP) hK hB x)
    (integrable_convolveKernel_integrand (hf.indicator hP.compl) hK hB x)]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ P <;> simp [hy]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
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
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Fourier inversion and convolution for an integrable Banach-valued symbol.
The interchange is justified on the full product space. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform

theorem spatialPhase_sub {n : ℕ} (x y ξ : Space n) :
    spatialPhase x ξ * spatialPhase (-y) ξ = spatialPhase (x - y) ξ := by
  unfold spatialPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_neg_right, inner_sub_right]
  push_cast
  ring

theorem fourier_eq_negative_spatialPhase {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    𝓕 f ξ = ∫ y, spatialPhase (-y) ξ * f y := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [spatialPhase, inner_neg_right, smul_eq_mul]
    congr 2
    push_cast
    rw [real_inner_comm ξ y]
    ring

theorem inverseFourier_smul_eq_convolve {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : Space n → E} {f : Space n → ℂ} (hm : Integrable m) (hf : Integrable f)
    (x : Space n) :
    Integrable (fun y => f y • 𝓕⁻ m (x - y)) ∧
      𝓕⁻ (fun ξ => 𝓕 f ξ • m ξ) x = convolveKernel (𝓕⁻ m) f x := by
  let G : Space n × Space n → E := fun z =>
    spatialPhase (x - z.2) z.1 • (f z.2 • m z.1)
  have hphase : Continuous (fun z : Space n × Space n => spatialPhase (x - z.2) z.1) := by
    unfold spatialPhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hm.norm.mul_prod hf.norm).mono
      (hphase.aestronglyMeasurable.smul
        (hf.aestronglyMeasurable.comp_snd.smul hm.aestronglyMeasurable.comp_fst))
    exact Filter.Eventually.of_forall fun z => by
      change ‖spatialPhase (x - z.2) z.1 • (f z.2 • m z.1)‖ ≤ ‖‖m z.1‖ * ‖f z.2‖‖
      simp only [norm_smul, norm_spatialPhase, Real.norm_eq_abs,
        abs_mul, abs_norm, mul_comm, mul_one, le_refl]
  have hinner (y : Space n) : (∫ ξ, G (ξ, y)) = f y • 𝓕⁻ m (x - y) := by
    rw [fourierInv_eq_spatialPhase_smul]
    simp_rw [G, smul_comm (spatialPhase (x - y) _) (f y)]
    exact integral_smul _ _
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · rw [fourierInv_eq_spatialPhase_smul]
    trans ∫ ξ, ∫ y, G (ξ, y)
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        dsimp only
        rw [fourier_eq_negative_spatialPhase, ← integral_smul_const, ← integral_smul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          dsimp only [G]
          rw [mul_smul, ← smul_assoc, smul_eq_mul, spatialPhase_sub]
    · rw [integral_integral_swap hG]
      exact integral_congr_ae (Filter.Eventually.of_forall hinner)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Finite-vector estimates for the middle-frequency term in the
combining-dilates lemma from `stein_square.tex`. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

theorem sum_rpow_le_rpow_sum {I : Type*} (s : Finset I) (a : I → ℝ≥0∞)
    {q : ℝ} (hq : 1 ≤ q) : ∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hq)

/-- Maximal functions of the squares, summed in `ℓ^(p/2)`, are controlled by
the input square envelope. This is the maximal estimate for the source's
middle group of scales; the number of scales occurs only in Holder above. -/
theorem maximal_squares_sum_moment {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have he (i : I) (hi : i ∈ s) (x : Space n) :
      ENNReal.ofReal ((b i x) ^ 2) ^ (p / 2) = ENNReal.ofReal (b i x) ^ p := by
    rw [ENNReal.ofReal_pow (hbn i hi x), ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    congr 1
    ring
  calc
    _ = ∑ i ∈ s, ∫⁻ x,
        ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2) :=
      lintegral_finsetSum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)
    _ ≤ ∑ i ∈ s, ((2 : ℝ≥0∞) ^ (p / 2) *
        ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, ENNReal.ofReal (b i x) ^ p := by
      apply Finset.sum_le_sum
      intro i hi
      have h := ballMaximal_strong_moment volume ((hb i hi).pow_const 2)
        (fun x => sq_nonneg (b i x)) (by linarith : 1 < p / 2)
        (D := (5 : ℝ) ^ n) (by positivity)
        (fun x r hr => euclidean_ball_finite_pos x hr)
        (fun x r hr => (euclidean_ball_five x r).le)
      simpa only [he i hi] using h
    _ = ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, ∑ i ∈ s, ENNReal.ofReal (b i x) ^ p := by
      rw [lintegral_finsetSum s (fun i hi => (hb i hi).ennreal_ofReal.pow_const p), Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro x
      have h := sum_rpow_le_rpow_sum s (fun i => ENNReal.ofReal (b i x) ^ (2 : ℝ))
        (by linarith : 1 ≤ p / 2)
      simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h

/-- The `Lᵖ` estimate for the global envelope of the middle-scale terms. -/
theorem eLpNorm_maximal_squares_envelope_le {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    eLpNorm (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p))
      (ENNReal.ofReal p) volume ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) *
        eLpNorm (fun x => (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hm : Measurable (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hw : Measurable (fun x => (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
    (Finset.measurable_sum s (fun i hi => (hb i hi).ennreal_ofReal.pow_const _)).pow_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ne_of_gt hp0), ENNReal.rpow_one,
    show (1 / 2 : ℝ) * p = p / 2 by ring]
  have h := ENNReal.rpow_le_rpow (maximal_squares_sum_moment s b hb hbn hp)
    (one_div_pos.mpr hp0).le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le] at h

theorem eLpNorm_rpow_eq_moment {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) {f : X → E} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem moment_le_of_eLpNorm_le {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : Measure X) {f : X → E} {g : X → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≤ B ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  have hh := ENNReal.rpow_le_rpow h hp.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    eLpNorm_rpow_eq_moment μ hf hp, eLpNorm_rpow_eq_moment μ hg hp] at hh

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Finite-vector inequalities and normalized Cauchy--Schwarz for oscillation. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

theorem laverage_le_square_root {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f)
    (hμ0 : μ Set.univ ≠ 0) (hμtop : μ Set.univ ≠ ∞) :
    (⨍⁻ x, f x ∂μ) ≤ (⨍⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  let ν : Measure X := (μ Set.univ)⁻¹ • μ
  have hν : ν Set.univ = 1 := by
    simp only [ν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ0 hμtop]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := f) (g := fun _ => 1) hf.aemeasurable measurable_const.aemeasurable
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, hν,
    laverage, ν] using h

theorem set_average_le_square_root {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f) (Q : Set X)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    (∫⁻ x in Q, f x ∂μ) / μ Q ≤
      ((∫⁻ x in Q, f x ^ (2 : ℝ) ∂μ) / μ Q) ^ (1 / 2 : ℝ) := by
  rw [← setLAverage_eq, ← setLAverage_eq]
  exact laverage_le_square_root (μ.restrict Q) f hf (by simpa) (by simpa)

noncomputable def vectorNorm {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : ℝ := ‖(WithLp.toLp 2 v : PiLp 2 (fun _ : I => H))‖

theorem vectorNorm_eq_sqrt {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v = Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  exact PiLp.norm_eq_of_L2 _

theorem vectorNorm_nonneg {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : 0 ≤ vectorNorm v := norm_nonneg _

theorem vectorNorm_sq {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : I => H) _

theorem abs_vectorNorm_sub_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v w : I → H) : |vectorNorm v - vectorNorm w| ≤ vectorNorm (fun i => v i - w i) := by
  exact abs_norm_sub_norm_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

theorem vectorNorm_add_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v w : I → H) : vectorNorm (fun i => v i + w i) ≤ vectorNorm v + vectorNorm w := by
  exact norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

/-- Componentwise geometric gains combine in their `ℓ²` norm, without a
factor depending on the number of scales. -/
theorem vectorNorm_le_weighted {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) (a : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, ‖v i‖ ≤ a i * c) :
    vectorNorm v ≤ Real.sqrt (∑ i, a i ^ 2) * c := by
  rw [vectorNorm_eq_sqrt]
  calc
    _ ≤ Real.sqrt (∑ i, (a i * c) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (ha i) hc)).mpr (hv i))
    _ = Real.sqrt ((∑ i, a i ^ 2) * c ^ 2) := by
      congr 1
      simp only [mul_pow, Finset.sum_mul]
    _ = _ := by
      rw [Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))), Real.sqrt_sq hc]

theorem vectorNorm_le_sum_norm {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v ≤ ∑ i, ‖v i‖ := by
  rw [vectorNorm_eq_sqrt]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => norm_nonneg (v i)))).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg (fun i _ => norm_nonneg (v i))))

theorem continuous_vectorNorm {X I H : Type*} [TopologicalSpace X] [Fintype I]
    [SeminormedAddCommGroup H] (v : I → X → H) (hv : ∀ i, Continuous (v i)) :
    Continuous (fun x => vectorNorm (fun i => v i x)) := by
  simp only [vectorNorm_eq_sqrt]
  exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ (fun i _ => (hv i).norm.pow 2))

theorem integrable_vectorNorm {X I H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype I] [NormedAddCommGroup H]
    (μ : Measure X) (v : I → X → H) (hvc : ∀ i, Continuous (v i)) (hv : ∀ i, Integrable (v i) μ) :
    Integrable (fun x => vectorNorm (fun i => v i x)) μ := by
  apply (integrable_finsetSum Finset.univ (fun i _ => (hv i).norm)).mono'
    (continuous_vectorNorm v hvc).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)]
  exact vectorNorm_le_sum_norm _

theorem vectorNorm_mono {I H G : Type*} [Fintype I]
    [SeminormedAddCommGroup H] [SeminormedAddCommGroup G]
    (v : I → H) (w : I → G) (h : ∀ i, ‖v i‖ ≤ ‖w i‖) :
    vectorNorm v ≤ vectorNorm w := by
  rw [vectorNorm_eq_sqrt, vectorNorm_eq_sqrt]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h i))

theorem vectorNorm_four_add_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (a b c d : I → H) :
    vectorNorm (fun i => a i + b i + c i + d i) ≤
      vectorNorm a + vectorNorm b + vectorNorm c + vectorNorm d := by
  have hab := vectorNorm_add_le a b
  have habc := vectorNorm_add_le (fun i => a i + b i) c
  have habcd := vectorNorm_add_le (fun i => a i + b i + c i) d
  exact habcd.trans (add_le_add (habc.trans (add_le_add hab le_rfl)) le_rfl)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Elementary, quantitative comparison between the actual coordinate cubes
used by the sharp-function proof and Euclidean balls. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory BoxIntegral Metric
open scoped ENNReal

noncomputable def cubeCorner {n : ℕ} (Q : Box (Fin n)) : Space n := WithLp.toLp 2 Q.upper

theorem dist_cubeCorner_le {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (_ : 0 ≤ s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {x : Space n} (hx : x ∈ euclideanBox Q) :
    dist x (cubeCorner Q) ≤ (n : ℝ) * s := by
  have hd (i : Fin n) : ‖x i - Q.upper i‖ ≤ s := by
    have hi := hx i
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi.2)]
    linarith [hi.1, hside i]
  calc
    _ = vectorNorm (fun i => x i - Q.upper i) := by rfl
    _ ≤ ∑ i, ‖x i - Q.upper i‖ := vectorNorm_le_sum_norm _
    _ ≤ ∑ _i : Fin n, s := Finset.sum_le_sum (fun i _ => hd i)
    _ = _ := by simp

theorem euclideanBox_subset_ball {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s) :
    euclideanBox Q ⊆ ball (cubeCorner Q) (((n : ℝ) + 1) * s) := by
  intro x hx
  exact (dist_cubeCorner_le Q hs.le hside hx).trans_lt (by nlinarith)

theorem dist_le_cube_diameter {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 ≤ s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    dist x z ≤ 2 * (n : ℝ) * s := by
  calc
    _ ≤ dist x (cubeCorner Q) + dist (cubeCorner Q) z := dist_triangle _ _ _
    _ = dist x (cubeCorner Q) + dist z (cubeCorner Q) := by rw [dist_comm (cubeCorner Q)]
    _ ≤ (n : ℝ) * s + (n : ℝ) * s :=
      add_le_add (dist_cubeCorner_le Q hs hside hx) (dist_cubeCorner_le Q hs hside hz)
    _ = _ := by ring

theorem volume_euclideanCube {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hside : ∀ i, Q.upper i - Q.lower i = s) :
    volume (euclideanBox Q) = ENNReal.ofReal s ^ n := by
  rw [volume_euclideanBox, Box.coe_eq_pi, Real.volume_pi_Ioc]
  simp only [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem volume_enlarged_cube_ball {n : ℕ} (Q : Box (Fin n)) {s a : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hside : ∀ i, Q.upper i - Q.lower i = s) :
    volume (ball (cubeCorner Q) (a * s)) =
      (ENNReal.ofReal (a ^ n) * volume (ball (0 : Space n) 1)) * volume (euclideanBox Q) := by
  rw [show a * s = (a * s) * 1 by ring,
    Measure.addHaar_ball_mul_of_pos volume (cubeCorner Q) (mul_pos ha hs) 1,
    volume_euclideanCube Q hside]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin, mul_pow]
  rw [ENNReal.ofReal_mul (pow_nonneg ha.le _), ENNReal.ofReal_pow hs.le]
  ac_rfl

/-- Removing a sufficiently enlarged cube kills the input on a ball about
every point of the original cube, as required by the off-diagonal kernel bound. -/
theorem complement_enlarged_ball_vanishes {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {z : Space n} (hz : z ∈ euclideanBox Q) (f : Space n → ℂ)
    {y : Space n} (hy : dist y z < 4 * (((n : ℝ) + 1) * s)) :
    (ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))ᶜ.indicator f y = 0 := by
  have hzball := euclideanBox_subset_ball Q hs hside hz
  have hr : 0 < ((n : ℝ) + 1) * s := by positivity
  have hyball : y ∈ ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)) := by
    calc
      dist y (cubeCorner Q) ≤ dist y z + dist z (cubeCorner Q) := dist_triangle _ _ _
      _ < 4 * (((n : ℝ) + 1) * s) + (((n : ℝ) + 1) * s) := add_lt_add hy hzball
      _ < _ := by linarith
  exact Set.indicator_of_notMem (by simpa using hyball) f

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The low and off-diagonal high estimates on the actual cubes used in the
sharp-function argument. All geometry is discharged here. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set Metric
open scoped ENNReal

theorem low_convolution_on_cube {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Q : BoxIntegral.Box (Fin n)) {s a q C : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    (ha : 0 < a) (hq : 0 < q) (hC : 0 ≤ C)
    (has : a * (2 * (n : ℝ) * s) ≤ 1)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    (hB : BddAbove (range fun x => ‖K x‖))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    ‖convolveKernel K f x - convolveKernel K f (cubeCorner Q)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * a * ((n : ℝ) * s)) *
        (polynomialKernelMass n q * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  have hxz : a * dist x z ≤ 1 :=
    (mul_le_mul_of_nonneg_left (dist_le_cube_diameter Q hs.le hside hx hz) ha.le).trans has
  have hcz : a * dist (cubeCorner Q) z ≤ 1 := by
    rw [dist_comm]
    apply (mul_le_mul_of_nonneg_left (dist_cubeCorner_le Q hs.le hside hz) ha.le).trans
    have hns : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg n) hs.le
    nlinarith
  have h := convolution_variation_le_maximal ha hq hC hKd hK hfm hxz hcz
    (integrable_convolveKernel_integrand hfi hKd.continuous hB x)
    (integrable_convolveKernel_integrand hfi hKd.continuous hB (cubeCorner Q))
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_left (dist_cubeCorner_le Q hs.le hside hx) (by positivity)

theorem tail_convolution_on_cube {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Q : BoxIntegral.Box (Fin n)) {s a q r C : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    (ha : 0 < a) (hr : 0 < r) (hqr : r ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    ‖convolveKernel K ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))ᶜ.indicator f) x‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * (4 * (((n : ℝ) + 1) * s))) ^ (r - q)) *
        (polynomialKernelMass n r * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s))
  have hP : MeasurableSet P := isOpen_ball.measurableSet
  have hxz : dist x z ≤ (4 * (((n : ℝ) + 1) * s)) / 2 :=
    (dist_le_cube_diameter Q hs.le hside hx hz).trans (by nlinarith)
  have h := tail_convolution_le_maximal ha (by positivity : 0 < 4 * (((n : ℝ) + 1) * s))
    hr hqr hC hK (hf.indicator hP.compl) hxz
    (fun y hy => complement_enlarged_ball_vanishes Q hs hside hz f hy)
  apply h.trans
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply ballMaximal_mono
  intro y
  by_cases hy : y ∈ Pᶜ
  · simp only [indicator_of_mem hy]
    exact le_rfl
  · simp only [indicator_of_notMem hy, enorm_zero]
    exact bot_le

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Uniform finite geometric sums for the low and high scale ranges. -/

namespace OAI.Analysis.Fourier.SquareFunction

open scoped BigOperators

theorem finite_geometric_lower {s : Finset ℤ} {b : ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hb : ∀ k ∈ s, k ≤ b) :
    ∑ k ∈ s, t ^ (b - k) ≤ (1 - t)⁻¹ := by
  classical
  have hinj : Set.InjOn (fun k : ℤ => (b - k).toNat) (s : Set ℤ) := by
    intro k hk l hl he
    have hek := Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))
    have hel := Int.toNat_of_nonneg (sub_nonneg.mpr (hb l hl))
    have he' := congrArg (fun m : ℕ => (m : ℤ)) he
    rw [hek, hel] at he'
    omega
  have hs : ∑ k ∈ s, t ^ (b - k) = ∑ m ∈ s.image (fun k => (b - k).toNat), t ^ m := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))]
  rw [hs]
  exact ((summable_geometric_of_lt_one ht0 ht1).sum_le_tsum _
    (fun m _ => pow_nonneg ht0 m)).trans_eq (tsum_geometric_of_lt_one ht0 ht1)

theorem finite_geometric_upper {s : Finset ℤ} {b : ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hb : ∀ k ∈ s, b ≤ k) :
    ∑ k ∈ s, t ^ (k - b) ≤ (1 - t)⁻¹ := by
  classical
  have hinj : Set.InjOn (fun k : ℤ => (k - b).toNat) (s : Set ℤ) := by
    intro k hk l hl he
    have hek := Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))
    have hel := Int.toNat_of_nonneg (sub_nonneg.mpr (hb l hl))
    have he' := congrArg (fun m : ℕ => (m : ℤ)) he
    rw [hek, hel] at he'
    omega
  have hs : ∑ k ∈ s, t ^ (k - b) = ∑ m ∈ s.image (fun k => (k - b).toNat), t ^ m := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))]
  rw [hs]
  exact ((summable_geometric_of_lt_one ht0 ht1).sum_le_tsum _
    (fun m _ => pow_nonneg ht0 m)).trans_eq (tsum_geometric_of_lt_one ht0 ht1)

theorem low_scale_square_sum {s : Finset ℤ} {j L : ℤ}
    (hs : ∀ k ∈ s, k ≤ j - L) :
    ∑ k ∈ s, ((2 : ℝ) ^ (k - j)) ^ 2 ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
  have he (k : ℤ) : ((2 : ℝ) ^ (k - j)) ^ 2 =
      ((2 : ℝ) ^ (-L)) ^ 2 * (1 / 4 : ℝ) ^ ((j - L) - k) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (finite_geometric_lower (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hs)
    (sq_nonneg ((2 : ℝ) ^ (-L)))
  simpa only [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num, mul_comm] using h

theorem high_scale_square_sum {s : Finset ℤ} {j L : ℤ}
    (hs : ∀ k ∈ s, j + L ≤ k) :
    ∑ k ∈ s, ((2 : ℝ) ^ (-(k - j))) ^ 2 ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
  have he (k : ℤ) : ((2 : ℝ) ^ (-(k - j))) ^ 2 =
      ((2 : ℝ) ^ (-L)) ^ 2 * (1 / 4 : ℝ) ^ (k - (j + L)) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (finite_geometric_upper (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hs)
    (sq_nonneg ((2 : ℝ) ^ (-L)))
  simpa only [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num, mul_comm] using h

/-- Every positive spatial radius has a dyadic reference scale with bounded
distortion. This avoids restricting the sharp argument to a particular grid. -/
theorem exists_dyadic_reference {r : ℝ} (hr : 0 < r) :
    ∃ j : ℤ, 1 / 2 < (2 : ℝ) ^ j * r ∧ (2 : ℝ) ^ j * r ≤ 1 := by
  obtain ⟨k, hklo, hkhi⟩ := exists_mem_Ico_zpow (inv_pos.mpr hr) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_, ?_⟩
  · have h := (mul_lt_mul_iff_of_pos_right hr).mpr hkhi
    rw [inv_mul_cancel₀ hr.ne', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h
    nlinarith
  · have h := (mul_le_mul_iff_of_pos_right hr).mpr hklo
    rwa [inv_mul_cancel₀ hr.ne'] at h

theorem dyadic_scale_identity (k j : ℤ) (r : ℝ) :
    (2 : ℝ) ^ k * r = (2 : ℝ) ^ (k - j) * ((2 : ℝ) ^ j * r) := by
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  omega

theorem reference_scale_upper {j : ℤ} {r : ℝ}
    (hj : (2 : ℝ) ^ j * r ≤ 1) (k : ℤ) :
    (2 : ℝ) ^ k * r ≤ (2 : ℝ) ^ (k - j) := by
  rw [dyadic_scale_identity k j r]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hj
    (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k - j))

theorem reference_scale_unit {k j : ℤ} {r : ℝ}
    (hj : (2 : ℝ) ^ j * r ≤ 1) (hk : k ≤ j) :
    (2 : ℝ) ^ k * r ≤ 1 := by
  apply (reference_scale_upper hj k).trans
  simpa only [zpow_zero] using zpow_le_zpow_right₀
    (by norm_num : (1 : ℝ) ≤ 2) (show k - j ≤ 0 by omega)

theorem reference_tail_inverse {j : ℤ} {r : ℝ}
    (hj : 1 / 2 < (2 : ℝ) ^ j * r) (k : ℤ) :
    ((2 : ℝ) ^ k * (2 * r))⁻¹ ≤ (2 : ℝ) ^ (-(k - j)) := by
  have hpos : 0 < (2 : ℝ) ^ (k - j) := zpow_pos (by norm_num) _
  have h : (2 : ℝ) ^ (k - j) ≤ (2 : ℝ) ^ k * (2 * r) := by
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * ((2 : ℝ) ^ j * r) by linarith) hpos.le
    calc
      _ ≤ (2 : ℝ) ^ (k - j) * (2 * ((2 : ℝ) ^ j * r)) := by simpa only [mul_one] using hh
      _ = _ := by rw [dyadic_scale_identity k j (2 * r)]; ring
  rw [zpow_neg]
  exact inv_anti₀ hpos h

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Geometric scale gains in the actual finite Hilbert-space vector norm. -/

namespace OAI.Analysis.Fourier.SquareFunction

theorem sum_mask_over_subtype {s : Finset ℤ} (P : ℤ → Prop) [DecidablePred P]
    (F : ℤ → ℝ) : (∑ i : s, if P i.val then F i.val else 0) = ∑ k ∈ s.filter P, F k := by
  classical
  rw [Finset.sum_filter]
  exact Finset.sum_attach s (fun k => if P k then F k else 0)

theorem low_scale_vector_le {H : Type*} [SeminormedAddCommGroup H]
    (s : Finset ℤ) (v : s → H) {j L : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, ‖v i‖ ≤ (if i.val ≤ j - L then (2 : ℝ) ^ (i.val - j) else 0) * C) :
    vectorNorm v ≤ Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * C := by
  classical
  let a : s → ℝ := fun i => if i.val ≤ j - L then (2 : ℝ) ^ (i.val - j) else 0
  have ha : ∀ i, 0 ≤ a i := by intro i; dsimp [a]; split_ifs <;> positivity
  have hsum : (∑ i : s, a i ^ 2) ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
    have he : (∑ i : s, a i ^ 2) = ∑ k ∈ s.filter (fun k => k ≤ j - L), ((2 : ℝ) ^ (k - j)) ^ 2 := by
      calc
        _ = ∑ i : s, if i.val ≤ j - L then ((2 : ℝ) ^ (i.val - j)) ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [a]
          split_ifs <;> simp
        _ = _ := sum_mask_over_subtype (s := s) (fun k => k ≤ j - L)
          (fun k => ((2 : ℝ) ^ (k - j)) ^ 2)
    rw [he]
    exact low_scale_square_sum (fun k hk => (Finset.mem_filter.mp hk).2)
  have h := (vectorNorm_le_weighted v a hC ha hv).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) hC)
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
    Real.sqrt_sq (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-L)))] using h

theorem high_scale_vector_le {H : Type*} [SeminormedAddCommGroup H]
    (s : Finset ℤ) (v : s → H) {j L : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, ‖v i‖ ≤ (if j + L ≤ i.val then (2 : ℝ) ^ (-(i.val - j)) else 0) * C) :
    vectorNorm v ≤ Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * C := by
  classical
  let a : s → ℝ := fun i => if j + L ≤ i.val then (2 : ℝ) ^ (-(i.val - j)) else 0
  have ha : ∀ i, 0 ≤ a i := by intro i; dsimp [a]; split_ifs <;> positivity
  have hsum : (∑ i : s, a i ^ 2) ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
    have he : (∑ i : s, a i ^ 2) = ∑ k ∈ s.filter (fun k => j + L ≤ k), ((2 : ℝ) ^ (-(k - j))) ^ 2 := by
      calc
        _ = ∑ i : s, if j + L ≤ i.val then ((2 : ℝ) ^ (-(i.val - j))) ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [a]
          split_ifs <;> simp
        _ = _ := sum_mask_over_subtype (s := s) (fun k => j + L ≤ k)
          (fun k => ((2 : ℝ) ^ (-(k - j))) ^ 2)
    rw [he]
    exact high_scale_square_sum (fun k hk => (Finset.mem_filter.mp hk).2)
  have h := (vectorNorm_le_weighted v a hC ha hv).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) hC)
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
    Real.sqrt_sq (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-L)))] using h

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The localized high-frequency term in the combining-dilates argument.
Only the individual, global `L²` operator bounds are used; the vector bound
comes from finite summation, Cauchy--Schwarz, and actual ball averages. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set Metric
open scoped ENNReal

theorem enorm_vectorNorm_sq {I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (v : I → H) :
    ENNReal.ofReal (vectorNorm v) ^ (2 : ℝ) = ∑ i, ‖v i‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (vectorNorm_nonneg v), vectorNorm_sq,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖v i‖)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

theorem measurable_vectorNorm {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (v : I → X → H) (hv : ∀ i, Measurable (v i)) :
    Measurable (fun x => vectorNorm (fun i => v i x)) := by
  simp only [vectorNorm_eq_sqrt]
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum Finset.univ (fun i _ => (hv i).norm.pow_const 2))

theorem localized_vector_L2_moment {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure X) (u : I → X → H) (f : I → X → ℂ)
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hf : ∀ i, Measurable (f i))
    {P : Set X} (hP : MeasurableSet P) {B : ℝ≥0∞}
    (h2 : ∀ i, eLpNorm (u i) 2 μ ≤ B * eLpNorm (P.indicator (f i)) 2 μ) :
    (∫⁻ x, ∑ i, ‖u i x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      B ^ (2 : ℝ) * ∫⁻ x in P, ∑ i, ‖f i x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [lintegral_finsetSum' Finset.univ (fun i _ => (hu i).enorm.pow_const 2),
    lintegral_finsetSum Finset.univ (fun i _ => (hf i).enorm.pow_const 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := moment_le_of_eLpNorm_le μ (hu i) ((hf i).indicator hP).aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2) (by simpa using h2 i)
  have he : (fun x => ‖P.indicator (f i) x‖ₑ ^ (2 : ℝ)) =
      P.indicator (fun x => ‖f i x‖ₑ ^ (2 : ℝ)) := by
    ext x
    by_cases hx : x ∈ P <;> simp [hx]
  rw [he, lintegral_indicator hP] at h
  exact h

/-- An actual localized vector estimate for any ball containing the input
support and the comparison point. `D` records only the ball-to-cube volume
ratio, so the bound is independent of the number of vector components. -/
theorem localized_vector_average_le_maximal {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i))
    {Q P : Set (Space n)} (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    (hP : MeasurableSet P) {c z : Space n} {R : ℝ}
    (hPball : P ⊆ ball c R) (hz : z ∈ ball c R) {B D : ℝ≥0∞}
    (hvol : volume (ball c R) ≤ D * volume Q)
    (h2 : ∀ i, eLpNorm (u i) 2 volume ≤ B * eLpNorm (P.indicator (f i)) 2 volume) :
    (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) / volume Q ≤
      B * (D * ballMaximal volume (fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  let F : Space n → ℝ≥0∞ := fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)
  let M := ballMaximal volume F z
  have hball := euclidean_ball_finite_pos c (nonempty_ball.mp ⟨z, hz⟩)
  have havg : (∫⁻ x in ball c R, F x) ≤ M * volume (ball c R) := by
    apply (ENNReal.div_le_iff_le_mul (.inl hball.1) (.inl hball.2)).mp
    exact le_iSup_of_le (c, R) (le_iSup_of_le hz le_rfl)
  have hmoment : (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) ≤
      B ^ (2 : ℝ) * (M * (D * volume Q)) := by
    simp_rw [enorm_vectorNorm_sq]
    calc
      _ ≤ ∫⁻ x, ∑ i, ‖u i x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ B ^ (2 : ℝ) * ∫⁻ x in P, F x :=
        localized_vector_L2_moment volume u f (fun i => (hu i).aestronglyMeasurable) hf hP h2
      _ ≤ B ^ (2 : ℝ) * ∫⁻ x in ball c R, F x :=
        mul_le_mul_right (lintegral_mono' (Measure.restrict_mono_set _ hPball) le_rfl) _
      _ ≤ B ^ (2 : ℝ) * (M * volume (ball c R)) := mul_le_mul_right havg _
      _ ≤ _ := mul_le_mul_right (mul_le_mul_right hvol _) _
  calc
    _ ≤ ((∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) /
        volume Q) ^ (1 / 2 : ℝ) :=
      set_average_le_square_root volume _ (measurable_vectorNorm u hu).ennreal_ofReal Q hQ0 hQtop
    _ ≤ ((B ^ (2 : ℝ) * (M * (D * volume Q))) / volume Q) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hmoment _) (by positivity)
    _ = _ := by
      have he : B ^ (2 : ℝ) * (M * (D * volume Q)) =
          (B ^ (2 : ℝ) * (D * M)) * volume Q := by ac_rfl
      rw [he, ENNReal.mul_div_cancel_right hQ0 hQtop,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul]
      norm_num [M, F]

noncomputable def cubeBallRatio (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((8 * ((n : ℝ) + 1)) ^ n) * volume (ball (0 : Space n) 1)

theorem cubeBallRatio_lt_top (n : ℕ) : cubeBallRatio n < ∞ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- The localized high-frequency estimate on a genuine Euclidean cube, with
the dimensional volume constant fully supplied. -/
theorem localized_cube_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (Q : BoxIntegral.Box (Fin n)) {s : ℝ} (hs : 0 < s)
    (hside : ∀ i, Q.upper i - Q.lower i = s)
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i)) {B : ℝ≥0∞}
    (h2 : ∀ i, eLpNorm (u i) 2 volume ≤ B * eLpNorm
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s))).indicator (f i)) 2 volume)
    {z : Space n} (hz : z ∈ euclideanBox Q) :
    (∫⁻ x in euclideanBox Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) /
      volume (euclideanBox Q) ≤
      B * (cubeBallRatio n * ballMaximal volume
        (fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  have hzball : z ∈ ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)) := by
    have hz0 := euclideanBox_subset_ball Q hs hside hz
    have hr : 0 < ((n : ℝ) + 1) * s := by positivity
    exact mem_ball.mpr ((mem_ball.mp hz0).trans_le (by linarith))
  apply localized_vector_average_le_maximal u f hu hf
    (P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))
    (c := cubeCorner Q) (R := 8 * (((n : ℝ) + 1) * s))
    (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
    (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    isOpen_ball.measurableSet (Subset.refl _) hzball
  · exact (by simpa only [cubeBallRatio, mul_assoc] using
      (volume_enlarged_cube_ball Q hs (show 0 < 8 * ((n : ℝ) + 1) by positivity) hside).le)
  · exact h2

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The actual low/middle/high vector decomposition used for the cube
oscillation argument, and its integration with no loss in the vector length. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

theorem vector_oscillation_le_four {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (u w a b c d : I → H) (he : ∀ i, u i - w i = a i + b i + c i + d i) :
    |vectorNorm u - vectorNorm w| ≤
      vectorNorm a + vectorNorm b + vectorNorm c + vectorNorm d := by
  apply (abs_vectorNorm_sub_le u w).trans
  simpa only [funext he] using vectorNorm_four_add_le a b c d

theorem set_average_le_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) {f : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ x ∈ Q, f x ≤ C) : (∫⁻ x in Q, f x ∂μ) / μ Q ≤ C := by
  calc
    _ ≤ (∫⁻ _x in Q, C ∂μ) / μ Q := ENNReal.div_le_div_right
      (lintegral_mono_ae (by filter_upwards [ae_restrict_mem hQ] with x hx using hf x hx)) _
    _ = _ := by rw [setLIntegral_const, ENNReal.mul_div_cancel_right hQ0 hQtop]

theorem centered_vector_average_le_four {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (u a b c d : I → X → H) (w : I → H)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hc : ∀ i, Measurable (c i)) (_ : ∀ i, Measurable (d i))
    (he : ∀ x ∈ Q, ∀ i, u i x - w i = a i x + b i x + c i x + d i x) :
    (∫⁻ x in Q, ‖vectorNorm (fun i => u i x) - vectorNorm w‖ₑ ∂μ) / μ Q ≤
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => a i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => b i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => c i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => d i x)) ∂μ) / μ Q := by
  have hp (x : X) (hx : x ∈ Q) : ‖vectorNorm (fun i => u i x) - vectorNorm w‖ₑ ≤
      ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x)) +
      ENNReal.ofReal (vectorNorm (fun i => c i x)) +
      ENNReal.ofReal (vectorNorm (fun i => d i x)) := by
    have h := ENNReal.ofReal_le_ofReal (vector_oscillation_le_four
      (fun i => u i x) w (fun i => a i x) (fun i => b i x)
      (fun i => c i x) (fun i => d i x) (he x hx))
    simpa only [← Real.norm_eq_abs, ofReal_norm,
      ENNReal.ofReal_add (add_nonneg (add_nonneg (vectorNorm_nonneg _)
        (vectorNorm_nonneg _)) (vectorNorm_nonneg _)) (vectorNorm_nonneg _),
      ENNReal.ofReal_add (add_nonneg (vectorNorm_nonneg _) (vectorNorm_nonneg _)) (vectorNorm_nonneg _),
      ENNReal.ofReal_add (vectorNorm_nonneg _) (vectorNorm_nonneg _)] using h
  have h := ENNReal.div_le_div_right
    (lintegral_mono_ae (μ := μ.restrict Q)
      (by filter_upwards [ae_restrict_mem hQ] with x hx using hp x hx)) (μ Q)
  have hma := (measurable_vectorNorm a ha).ennreal_ofReal
  have hmb := (measurable_vectorNorm b hb).ennreal_ofReal
  have hmc := (measurable_vectorNorm c hc).ennreal_ofReal
  have hmab : Measurable (fun x => ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x))) := hma.add hmb
  have hmabc : Measurable (fun x => ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x)) +
      ENNReal.ofReal (vectorNorm (fun i => c i x))) := hmab.add hmc
  rw [lintegral_add_left hmabc,
    lintegral_add_left hmab, lintegral_add_left hma,
    ENNReal.add_div, ENNReal.add_div, ENNReal.add_div] at h
  exact h

noncomputable def lowScaleCenter {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if k i ≤ j - L then u i else 0

noncomputable def lowScaleDifference {I H : Type*} [Sub H] [Zero H]
    (k : I → ℤ) (j L : ℤ) (u v : I → H) : I → H :=
  fun i => if k i ≤ j - L then u i - v i else 0

noncomputable def highScaleTerm {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if j + L ≤ k i then u i else 0

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Extended-nonnegative envelopes for the cube sharp inequality. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set BoxIntegral Metric
open scoped ENNReal

theorem eLpNorm_toReal_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {G : X → ℝ≥0∞} (hG : Measurable G) (hGtop : ∀ x, G x ≠ ∞) (p : ℝ≥0∞) :
    eLpNorm (fun x => (G x).toReal) p μ = eLpNorm G p μ := by
  apply eLpNorm_congr_enorm_ae
  filter_upwards [] with x
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hGtop x), enorm_eq_self]

theorem eLpNorm_le_of_centered_envelope {n : ℕ} [NeZero n]
    (f : Space n → ℝ) (G : Space n → ℝ≥0∞) (hfn : ∀ x, 0 ≤ f x)
    (hfc : Continuous f) (hf : Integrable f) (hG : Measurable G) (hGtop : ∀ x, G x ≠ ∞)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ n + 1) ^ p < 1)
    (hosc : ∀ Q : Box (Fin n), IsCubeBox Q → ∃ c : ℝ, ∀ x ∈ euclideanBox Q,
      (∫⁻ y in euclideanBox Q, ‖f y - c‖ₑ) / volume (euclideanBox Q) ≤ G x) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      2 * ((ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ n + 1) / γ)) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have h := eLpNorm_le_of_euclidean_centered_oscillation f (fun x => (G x).toReal)
    hfn (fun _ => ENNReal.toReal_nonneg) hfc hf hG.ennreal_toReal.aestronglyMeasurable
    hp hγ hsmall ?_
  · rwa [eLpNorm_toReal_eq volume hG hGtop] at h
  · intro Q hQ
    obtain ⟨c, hc⟩ := hosc Q hQ
    refine ⟨c, fun x hx => ?_⟩
    simpa only [ENNReal.ofReal_toReal (hGtop x)] using hc x hx

theorem ballMaximal_ne_top_of_bounded {n : ℕ} {f : Space n → ℝ≥0∞}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hf : ∀ x, f x ≤ C) (x : Space n) :
    ballMaximal volume f x ≠ ∞ := by
  exact ne_top_of_le_ne_top hC ((ballMaximal_mono volume hf x).trans
    (ballMaximal_const_le volume C (fun x r hr => euclidean_ball_finite_pos x hr) x))

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The middle-scale term on a cube, with the exact finite-window Holder
exponent. The global bound for its maximal envelope is in SteinVectorMaximal. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set Metric
open scoped ENNReal

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The actual low and high convolution vectors on a cube. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set Metric
open scoped ENNReal

theorem norm_le_of_enorm_product {H : Type*} [NormedAddCommGroup H]
    {u : H} {A : ℝ} {B D : ℝ≥0∞} (hA : 0 ≤ A) (hB : B ≠ ∞) (hD : D ≠ ∞)
    (h : ‖u‖ₑ ≤ ENNReal.ofReal A * (B * D)) :
    ‖u‖ ≤ A * (B.toReal * D.toReal) := by
  have ht : ENNReal.ofReal A * (B * D) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hB hD)
  have hh := ENNReal.toReal_mono ht h
  simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] using hh

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The complete cube oscillation estimate in the combining-dilates lemma.
The hypotheses below are scalar operator bounds and pointwise bounds on the
actual kernels; there is no vector-valued or sharp-function hypothesis. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set Metric
open scoped ENNReal

noncomputable def scaleKernelConstant (n : ℕ) (q r C : ℝ) (L : ℤ) : ℝ :=
  Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * (C * 2 ^ q * (polynomialKernelMass n r).toReal)

theorem scaleKernelConstant_nonneg {n : ℕ} {q r C : ℝ} {L : ℤ} (hC : 0 ≤ C) :
    0 ≤ scaleKernelConstant n q r C L := by unfold scaleKernelConstant; positivity

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The global norms of the maximal envelopes in the combining-dilates
argument, including the square maximal function of the input. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

theorem eLpNorm_ofReal_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) (p : ℝ≥0∞) :
    eLpNorm (fun x => ENNReal.ofReal (f x)) p μ = eLpNorm f p μ := by
  apply eLpNorm_congr_enorm_ae
  filter_upwards [] with x
  rw [enorm_eq_self, Real.enorm_eq_ofReal (hfn x)]

theorem eLpNorm_square_maximal_le {n : ℕ} {W : Space n → ℝ}
    (hW : Measurable W) (hWn : ∀ x, 0 ≤ W x) {p : ℝ} (hp : 2 < p) :
    eLpNorm (fun x => ballMaximal volume (fun y => ENNReal.ofReal ((W y) ^ 2)) x ^ (1 / 2 : ℝ))
      (ENNReal.ofReal p) volume ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) *
        eLpNorm W (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have h := eLpNorm_maximal_squares_envelope_le ({()} : Finset Unit) (fun _ => W)
    (fun _ _ => hW) (fun _ _ => hWn) hp
  have he1 : p / 2 * (1 / p) = (1 / 2 : ℝ) := by field_simp
  have he2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  simp only [Finset.sum_singleton, ← ENNReal.rpow_mul, he1, he2, ENNReal.rpow_one] at h
  rwa [eLpNorm_ofReal_eq volume hW hWn] at h

theorem ballMaximal_ofReal_ne_top_of_bounded {n : ℕ} {f : Space n → ℝ}
    (hf : BddAbove (Set.range f)) (z : Space n) :
    ballMaximal volume (fun x => ENNReal.ofReal (f x)) z ≠ ∞ := by
  obtain ⟨b, hb⟩ := hf
  exact ballMaximal_ne_top_of_bounded ENNReal.ofReal_ne_top
    (fun x => ENNReal.ofReal_le_ofReal (hb ⟨x, rfl⟩)) z

theorem ballMaximal_enorm_sq_ne_top {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {f : Space n → H} (hf : BddAbove (Set.range fun x => ‖f x‖)) (z : Space n) :
    ballMaximal volume (fun x => ‖f x‖ₑ ^ (2 : ℝ)) z ≠ ∞ := by
  obtain ⟨b, hb⟩ := hf
  apply ballMaximal_ne_top_of_bounded (C := ENNReal.ofReal (max b 0) ^ (2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) _ z
  intro x
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hb ⟨x, rfl⟩).trans (le_max_left _ _))

theorem eLpNorm_ennreal_const_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) (C : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => C * f x) (ENNReal.ofReal p) μ = C * eLpNorm f (ENNReal.ofReal p) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.le, enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem eLpNorm_ennreal_four_add_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b c d : X → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => a x + b x + c x + d x) p μ ≤
      eLpNorm a p μ + eLpNorm b p μ + eLpNorm c p μ + eLpNorm d p μ := by
  have h₁ := eLpNorm_add_le (f := a) (g := b) (μ := μ) ha.aestronglyMeasurable
    hb.aestronglyMeasurable hp
  have h₂ := eLpNorm_add_le (f := fun x => a x + b x) (g := c) (μ := μ)
    (ha.add hb).aestronglyMeasurable hc.aestronglyMeasurable hp
  have h₃ := eLpNorm_add_le (f := fun x => a x + b x + c x) (g := d) (μ := μ)
    ((ha.add hb).add hc).aestronglyMeasurable hd.aestronglyMeasurable hp
  exact h₃.trans (add_le_add (h₂.trans (add_le_add h₁ le_rfl)) le_rfl)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Global bounds for the four actual envelopes in the combining-dilates
argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

noncomputable def maximalLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal ((5 : ℝ) ^ n * p / (p - 1)) ^ (1 / p)

noncomputable def squareMaximalLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)

theorem ofReal_norm_sq {H : Type*} [NormedAddCommGroup H] (v : H) :
    ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The finite combining-scales estimate, with all sharp-function and
maximal estimates discharged. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

noncomputable def sharpParameter (n : ℕ) (p : ℝ) : ℝ :=
  (2 * (((2 : ℝ) ^ n + 1) ^ p))⁻¹

noncomputable def sharpLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  2 * ((ENNReal.ofReal (1 / (1 - sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
    ENNReal.ofReal (((2 : ℝ) ^ n + 1) / sharpParameter n p))

theorem sharpParameter_pos (n : ℕ) (p : ℝ) : 0 < sharpParameter n p := by
  unfold sharpParameter
  positivity

theorem sharpParameter_small (n : ℕ) (p : ℝ) :
    sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p < 1 := by
  have ha : 0 < ((2 : ℝ) ^ n + 1) ^ p := by positivity
  have he : sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p = 1 / 2 := by
    unfold sharpParameter
    field_simp
  rw [he]
  norm_num

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Choosing the logarithmic width in the combining-dilates argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The geometric and logarithmic constants in combining dilates. -/

namespace OAI.Analysis.Fourier.SquareFunction

open scoped ENNReal
open _root_.MeasureTheory Set

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Actual normalized kernel dilations and their differential estimates. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

noncomputable def dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (a : ℝ) (x : Space n) : H :=
  ((a ^ n : ℝ) : ℂ) • K (a • x)

theorem differentiable_dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} (hK : Differentiable ℝ K) (a : ℝ) :
    Differentiable ℝ (dilatedKernel K a) :=
  (hK.comp (differentiable_id.const_smul a)).const_smul ((a ^ n : ℝ) : ℂ)

theorem dilatedKernel_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} {a q C : ℝ} (ha : 0 < a)
    (hK : ∀ u, ‖K u‖ ≤ C * (‖u‖ + 1) ^ (-q)) (x : Space n) :
    ‖dilatedKernel K a x‖ ≤ C * a ^ n * (a * ‖x‖ + 1) ^ (-q) := by
  unfold dilatedKernel
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
  have h := mul_le_mul_of_nonneg_left (hK (a • x)) (pow_nonneg ha.le n)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_left_comm, mul_assoc] using h

theorem dilatedKernel_derivative_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} {a q C : ℝ} (ha : 0 < a)
    (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (‖u‖ + 1) ^ (-q)) (x : Space n) :
    ‖fderiv ℝ (dilatedKernel K a) x‖ ≤ C * (a ^ n * a) * (a * ‖x‖ + 1) ^ (-q) := by
  let A : Space n →L[ℝ] Space n := a • ContinuousLinearMap.id ℝ (Space n)
  have hA : ‖A‖ ≤ a := by
    apply ContinuousLinearMap.opNorm_le_bound _ ha.le
    intro u
    simp only [A, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos ha, le_refl]
  have hd := ((hKd (a • x)).hasFDerivAt.comp x A.hasFDerivAt).const_smul ((a ^ n : ℝ) : ℂ)
  have hde : fderiv ℝ (dilatedKernel K a) x =
      ((a ^ n : ℝ) : ℂ) • ((fderiv ℝ K (a • x)).comp A) := hd.fderiv
  rw [hde, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
  calc
    _ ≤ a ^ n * (‖fderiv ℝ K (a • x)‖ * ‖A‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (pow_nonneg ha.le _)
    _ ≤ a ^ n * (‖fderiv ℝ K (a • x)‖ * a) := by gcongr
    _ ≤ a ^ n * ((C * (‖a • x‖ + 1) ^ (-q)) * a) := by gcongr; exact hK _
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]; ring

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem schwartz_kernel_decay {n : ℕ} (K : SchwartzMap (Space n) ℂ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖K x‖ ≤ C * (‖x‖ + 1) ^ (-q) ∧
      ‖fderiv ℝ K x‖ ≤ C * (‖x‖ + 1) ^ (-q) := by
  obtain ⟨N, hN⟩ := exists_nat_gt q
  let B : ℝ := 2 ^ N * (Finset.Iic (N, 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) K
  have hB : 0 ≤ B := by positivity
  refine ⟨B + 1, by positivity, ?_⟩
  have hd (j : ℕ) (hj : j ≤ 1) (x : Space n) :
      ‖iteratedFDeriv ℝ j K x‖ ≤ (B + 1) * (‖x‖ + 1) ^ (-q) := by
    have hb : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ j K x‖ ≤ B :=
      SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (m := (N, 1)) (k := N) (n := j) le_rfl hj K x
    have ht : 0 < 1 + ‖x‖ := by positivity
    have hb' : ‖iteratedFDeriv ℝ j K x‖ ≤ (B + 1) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos ht N)).mpr
      nlinarith
    apply hb'.trans
    rw [add_comm ‖x‖ 1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)
  intro x
  constructor
  · simpa using hd 0 (by omega) x
  · simpa only [norm_iteratedFDeriv_one] using hd 1 le_rfl x

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- Plancherel turns a finite pointwise square-symbol bound into an aggregate
operator bound, on the full natural L² domain. -/
theorem sum_norm_sq_fourierMultiplierL2_le {ι : Type*} {n : ℕ}
    (s : Finset ι) (m : ι → Space n → ℂ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hmf : ∀ i, MemLp (fun ξ ↦ m i ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2)
    (M : ℝ) (hM : ∀ᵐ ξ ∂volume, ∑ i ∈ s, ‖m i ξ‖ ^ 2 ≤ M) :
    ∑ i ∈ s, ‖OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (m i) f (hmf i)‖ ^ 2 ≤ M * ‖f‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun ξ ↦
      ‖m i ξ‖ ^ 2 * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2) := by
    simpa only [norm_mul, mul_pow] using (hmf i).norm.integrable_sq
  calc
    _ = ∫ ξ, ∑ i ∈ s, ‖m i ξ‖ ^ 2 * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
      rw [MeasureTheory.integral_finsetSum s (fun i _ ↦ hi i)]
      exact Finset.sum_congr rfl (fun i _ ↦ OAI.Analysis.Fourier.Wave.norm_sq_fourierMultiplierL2 (m i) f (hmf i))
    _ ≤ ∫ ξ, M * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
      apply integral_mono_ae (MeasureTheory.integrable_finsetSum s (fun i _ ↦ hi i))
        ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ) f)).norm.integrable_sq.const_mul M)
      filter_upwards [hM] with ξ hξ
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hξ (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, ← OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral, LinearIsometryEquiv.norm_map]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem dyadic_band_index_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {k j : ℤ} {ξ : E}
    (hk : (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖(2 : ℝ) ^ (-k) • ξ‖)
    (hj : ‖(2 : ℝ) ^ (-j) • ξ‖ ≤ (2 : ℝ) ^ (N : ℤ)) :
    k ≤ j + 2 * (N : ℤ) := by
  have hn (i : ℤ) : ‖(2 : ℝ) ^ (-i) • ξ‖ = (2 : ℝ) ^ (-i) * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _)]
  rw [hn] at hk hj
  have hl : (2 : ℝ) ^ (k - N) ≤ ‖ξ‖ := by
    calc
      _ = (2 : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1
      _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k) * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hk (le_of_lt (zpow_pos (by norm_num) _))
      _ = ‖ξ‖ := by rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; simp
  have hu : ‖ξ‖ ≤ (2 : ℝ) ^ (j + N) := by
    calc
      _ = (2 : ℝ) ^ j * ((2 : ℝ) ^ (-j) * ‖ξ‖) := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; simp
      _ ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (N : ℤ) :=
        mul_le_mul_of_nonneg_left hj (le_of_lt (zpow_pos (by norm_num) _))
      _ = _ := (zpow_add₀ (by norm_num) _ _).symm
  have h := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hl.trans hu)
  omega

theorem card_dyadic_annular_support_le {n N : ℕ} (χ : Space n → ℂ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    (s : Finset ℤ) (ξ : Space n) :
    (s.filter (fun k ↦ χ ((2 : ℝ) ^ (-k) • ξ) ≠ 0)).card ≤ 2 * N + 1 := by
  classical
  let a := s.filter (fun k ↦ χ ((2 : ℝ) ^ (-k) • ξ) ≠ 0)
  change a.card ≤ _
  rcases a.eq_empty_or_nonempty with he | he
  · simp [he]
  let j := a.min' he
  have hj : j ∈ a := Finset.min'_mem a he
  have hsub : a ⊆ Finset.Icc j (j + 2 * (N : ℤ)) := by
    intro k hk
    apply Finset.mem_Icc.mpr
    refine ⟨Finset.min'_le a k hk, ?_⟩
    exact dyadic_band_index_range
      (hband _ (Finset.mem_filter.mp hk).2).1
      (hband _ (Finset.mem_filter.mp hj).2).2
  calc
    _ ≤ (Finset.Icc j (j + 2 * (N : ℤ))).card := Finset.card_le_card hsub
    _ = 2 * N + 1 := by rw [Int.card_Icc]; omega

theorem sum_sq_dyadic_annular_symbol_le {n N : ℕ} (χ : Space n → ℂ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ ξ, ‖χ ξ‖ ≤ M)
    (s : Finset ℤ) (ξ : Space n) :
    ∑ k ∈ s, ‖χ ((2 : ℝ) ^ (-k) • ξ)‖ ^ 2 ≤ (2 * (N : ℝ) + 1) * M ^ 2 := by
  classical
  let a := s.filter (fun k ↦ χ ((2 : ℝ) ^ (-k) • ξ) ≠ 0)
  have he : (∑ k ∈ s, ‖χ ((2 : ℝ) ^ (-k) • ξ)‖ ^ 2) =
      ∑ k ∈ a, ‖χ ((2 : ℝ) ^ (-k) • ξ)‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hka
    have hz : χ ((2 : ℝ) ^ (-k) • ξ) = 0 := by
      by_contra hn
      exact hka (Finset.mem_filter.mpr ⟨hk, hn⟩)
    rw [hz]
    norm_num
  rw [he]
  calc
    _ ≤ ∑ k ∈ a, M ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound _) 2
    _ = (a.card : ℝ) * M ^ 2 := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast card_dyadic_annular_support_le χ hband s ξ

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem fourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕 φ) ξ * g ξ) = ∫ x, φ x * (𝓕 g) x := by
  have hL : (innerₗ (Space n)).flip = innerₗ (Space n) := by
    ext x y
    simp []
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ (Space n))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕 φ) ξ = (𝓕 (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourier_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ (Space n)) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (Space n)) g x
  simpa only [smul_eq_mul] using h

theorem fourierL2_integral_pairing {n : ℕ} (g : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ) g) x) =
      ∫ ξ, (𝓕 φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  exact h.symm

/-- The ordinary Fourier integral and the unitary L² Fourier transform agree
for every L¹ ∩ L² function, without a smoothness assumption. -/
theorem fourierL2_coe {n : ℕ} (g : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ) g) x) =ᵐ[volume]
      𝓕 (g : Space n → ℂ) := by
  have hc : Continuous (𝓕 (g : Space n → ℂ)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ) g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (fourierL2_integral_pairing g φ).trans
    (fourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem continuous_fourier_of_integrable {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact (Real.Lp.fourierTransform _).continuous

theorem frequencyHalfWave_zero_eq_fourierInv {n : ℕ} (χ : Space n → ℂ) (h : ℝ)
    (f : Space n → ℂ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f =
      𝓕⁻ (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ)) * (𝓕 f) ξ) := by
  funext x
  unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, OAI.Analysis.Fourier.Wave.angularFourier_scaled]

theorem fourierMultiplierL2_coe_repr {n : ℕ} {m f : Space n → ℂ} (u : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2) :
    (fun x ↦ (OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m u hmf) x) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
  have hF := (fourierL2_coe u (hf.congr hu.symm)).trans
    (Filter.Eventually.of_forall (fun ξ ↦ Real.fourier_congr_ae hu ξ))
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hmf.toLp _
  have he : (g : Space n → ℂ) =ᵐ[volume] (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
    filter_upwards [hmf.coeFn_toLp, hF] with ξ hξ hFξ
    exact hξ.trans (congrArg (m ξ * ·) hFξ)
  have hi : Integrable (fun ξ ↦ m ξ * (𝓕 f) ξ) :=
    (hm.mul (continuous_fourier_of_integrable hf)).integrable_of_hasCompactSupport hc.mul_right
  have hg : Integrable (g : Space n → ℂ) := hi.congr he.symm
  exact (OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg).trans
    (Filter.Eventually.of_forall (fun x ↦ Real.fourierInv_congr_ae he x))

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem integral_norm_sq_of_ae_L2 {n : ℕ} (u : OAI.Analysis.Fourier.Wave.WaveL2 n) (f : Space n → ℂ)
    (he : (u : Space n → ℂ) =ᵐ[volume] f) :
    (∫ x, ‖f x‖ ^ 2) = ‖u‖ ^ 2 := by
  calc
    _ = ∫ x, ‖u x‖ ^ 2 := integral_congr_ae (he.mono
      (fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx.symm))
    _ = _ := (OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral u).symm

theorem memLp_inverse_fourier_mul_repr {n : ℕ} {m f : Space n → ℂ} (u : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2) :
    MemLp (𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f) ξ)) 2 :=
  (memLp_congr_ae (fourierMultiplierL2_coe_repr u hu hm hc hf hmf)).mp (Lp.memLp _)

theorem integral_norm_sq_inverse_fourier_mul_repr {n : ℕ} {m f : Space n → ℂ}
    (u : OAI.Analysis.Fourier.Wave.WaveL2 n) (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2) :
    (∫ x : Space n, ‖𝓕⁻ (fun ξ : Space n ↦ m ξ * (𝓕 f) ξ) x‖ ^ 2) =
      ‖OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m u hmf‖ ^ 2 :=
  integral_norm_sq_of_ae_L2 _ _ (fourierMultiplierL2_coe_repr u hu hm hc hf hmf)

/-- Aggregate L² bound for the actual inverse-integral multipliers. -/
theorem integral_sum_norm_sq_inverse_fourier_mul_le {ι : Type*} {n : ℕ}
    (s : Finset ι) (m : ι → Space n → ℂ)
    (hm : ∀ i, Continuous (m i)) (hc : ∀ i, HasCompactSupport (m i))
    {f : Space n → ℂ} (hf : Integrable f) (u : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hmf : ∀ i, MemLp (fun ξ ↦ m i ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2)
    (M : ℝ) (hM : ∀ᵐ ξ ∂volume, ∑ i ∈ s, ‖m i ξ‖ ^ 2 ≤ M) :
    (∫ x, ∑ i ∈ s, ‖𝓕⁻ (fun ξ ↦ m i ξ * (𝓕 f) ξ) x‖ ^ 2) ≤
      M * ∫ x, ‖f x‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun x ↦ ‖𝓕⁻ (fun ξ ↦ m i ξ * (𝓕 f) ξ) x‖ ^ 2) :=
    (memLp_inverse_fourier_mul_repr u hu (hm i) (hc i) hf (hmf i)).norm.integrable_sq
  rw [integral_finsetSum s (fun i _ ↦ hi i)]
  have he : (∑ i ∈ s, ∫ x, ‖𝓕⁻ (fun ξ ↦ m i ξ * (𝓕 f) ξ) x‖ ^ 2) =
      ∑ i ∈ s, ‖OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (m i) u (hmf i)‖ ^ 2 :=
    Finset.sum_congr rfl (fun i _ ↦ integral_norm_sq_inverse_fourier_mul_repr
      u hu (hm i) (hc i) hf (hmf i))
  rw [he, integral_norm_sq_of_ae_L2 u f hu]
  exact sum_norm_sq_fourierMultiplierL2_le s m u hmf M hM

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def dyadicAnnularKernel {n : ℕ} (χ : Space n → ℂ) (k : ℤ) : Space n → ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ χ ((2 : ℝ) ^ (-k) • ξ))

def dyadicAnnularConvolution {n : ℕ} (χ : Space n → ℂ) (k : ℤ)
    (f : Space n → ℂ) : Space n → ℂ :=
  OAI.Analysis.Fourier.WavePackets.complexConvolution (dyadicAnnularKernel χ k) f volume

theorem dyadicAnnularConvolution_eq_fourierInv {n : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hf : Integrable f) (k : ℤ) :
    dyadicAnnularConvolution χ k f =
      𝓕⁻ (fun ξ ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ)) * (𝓕 f) ξ) := by
  funext x
  unfold dyadicAnnularConvolution dyadicAnnularKernel
  rw [← frequencyHalfWave_zero_eq_convolution hχ hc (zpow_pos (by norm_num) _) hf x]
  exact congrFun (frequencyHalfWave_zero_eq_fourierInv χ _ f) x

/-- The finite dyadic square-sum estimate for the actual convolution kernels.
It holds for arbitrary L¹∩L² input, including sharply truncated functions.
The constant is independent of the finite set of scales. -/
theorem dyadicAnnularConvolution_L2 {n N : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ξ, ‖χ ξ‖ ≤ M)
    (hf : Integrable f) (hf2 : MemLp f 2) :
    (∀ k : ℤ, MemLp (dyadicAnnularConvolution χ k f) 2) ∧
    ∀ s : Finset ℤ,
      (∫ x, ∑ k ∈ s, ‖dyadicAnnularConvolution χ k f x‖ ^ 2) ≤
        ((2 * (N : ℝ) + 1) * M ^ 2) * ∫ x, ‖f x‖ ^ 2 := by
  let m : ℤ → Space n → ℂ := fun k ξ ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ))
  have hm (k : ℤ) : Continuous (m k) := by
    dsimp only [m]
    fun_prop
  have hcm (k : ℤ) : HasCompactSupport (m k) :=
    (hc.comp_smul (ne_of_gt (zpow_pos (by norm_num) (-k)))).comp_smul (by positivity)
  have hmf (k : ℤ) : MemLp (fun ξ ↦ m k ξ *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) (hf2.toLp f)) ξ) 2 :=
    OAI.Analysis.Fourier.Wave.memLp_mul_bounded_symbol (m k) (hm k).aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun ξ ↦ hbound _)) _
  have he (k : ℤ) : dyadicAnnularConvolution χ k f =
      𝓕⁻ (fun ξ ↦ m k ξ * (𝓕 f) ξ) :=
    dyadicAnnularConvolution_eq_fourierInv hχ hc hf k
  constructor
  · intro k
    rw [he]
    exact memLp_inverse_fourier_mul_repr (hf2.toLp f) hf2.coeFn_toLp (hm k) (hcm k) hf (hmf k)
  · intro s
    simp_rw [he]
    apply integral_sum_norm_sq_inverse_fourier_mul_le s m hm hcm hf (hf2.toLp f) hf2.coeFn_toLp hmf
    exact Filter.Eventually.of_forall (fun ξ ↦
      sum_sq_dyadic_annular_symbol_le χ hband hM hbound s ((2 * Real.pi) • ξ))

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem eLpNorm_two_eq_energy {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] {μ : Measure X} {f : X → H} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
    (Filter.Eventually.of_forall (fun x ↦ sq_nonneg ‖f x‖))]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem eLpNorm_vectorNorm_two_eq_energy {X I : Type*} [MeasurableSpace X]
    [Fintype I] {μ : Measure X} (v : I → X → ℂ)
    (hv : ∀ i, Measurable (v i)) (hv2 : ∀ i, MemLp (v i) 2 μ) :
    eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)) 2 μ =
      ENNReal.ofReal (∫ x, ∑ i, ‖v i x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)) μ :=
    (OAI.Analysis.Fourier.SquareFunction.measurable_vectorNorm v hv).aestronglyMeasurable
  have hi : Integrable (fun x ↦ ‖OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs, OAI.Analysis.Fourier.SquareFunction.vectorNorm_sq] using
      (integrable_finsetSum Finset.univ (fun i _ ↦ (hv2 i).norm.integrable_sq))
  have h2 := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  rw [eLpNorm_two_eq_energy h2]
  simp only [Real.norm_eq_abs, sq_abs, OAI.Analysis.Fourier.SquareFunction.vectorNorm_sq]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem continuous_dyadicAnnularConvolution {n : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hf : Integrable f) (k : ℤ) :
    Continuous (dyadicAnnularConvolution χ k f) := by
  rw [dyadicAnnularConvolution_eq_fourierInv hχ hc hf k]
  have hm : Continuous (fun ξ : Space n ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ))) := by
    fun_prop
  have hcm : HasCompactSupport (fun ξ : Space n ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ))) :=
    (hc.comp_smul (ne_of_gt (zpow_pos (by norm_num) (-k)))).comp_smul (by positivity)
  exact continuous_fourierInv_of_integrable
    ((hm.mul (continuous_fourier_of_integrable hf)).integrable_of_hasCompactSupport hcm.mul_right)

theorem eLpNorm_dyadicAnnularConvolution_vector_two {n N : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ξ, ‖χ ξ‖ ≤ M)
    (hf : Integrable f) (hf2 : MemLp f 2) (s : Finset ℤ) :
    eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ dyadicAnnularConvolution χ i.val f x)) 2 volume ≤
      ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  have H := dyadicAnnularConvolution_L2 hχ hc hband hM hbound hf hf2
  have hv (i : s) : Measurable (dyadicAnnularConvolution χ i.val f) :=
    (continuous_dyadicAnnularConvolution hχ hc hf i.val).measurable
  have hn := eLpNorm_vectorNorm_two_eq_energy (μ := (volume : Measure (Space n)))
    (fun i : s ↦ dyadicAnnularConvolution χ i.val f) hv (fun i ↦ H.1 i.val)
  rw [hn, eLpNorm_two_eq_energy hf2]
  have he : (∫ x, ∑ i : s, ‖dyadicAnnularConvolution χ i.val f x‖ ^ 2) =
      ∫ x, ∑ k ∈ s, ‖dyadicAnnularConvolution χ k f x‖ ^ 2 := by
    congr 1
    funext x
    exact Finset.sum_coe_sort s (fun k : ℤ ↦ ‖dyadicAnnularConvolution χ k f x‖ ^ 2)
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (((2 * (N : ℝ) + 1) * M ^ 2) * ∫ x, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (H.2 s)) (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem exists_schwartz_angularInverse {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ K : SchwartzMap (Space n) ℂ, (K : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  refine ⟨𝓕⁻ g, ?_⟩
  funext x
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
  rfl

theorem angularInverse_kernel_decay {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Differentiable ℝ (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) ∧ ∀ x : Space n,
      ‖OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ x‖ ≤ C * (‖x‖ + 1) ^ (-q) ∧
      ‖fderiv ℝ (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) x‖ ≤ C * (‖x‖ + 1) ^ (-q) := by
  obtain ⟨K, hK⟩ := exists_schwartz_angularInverse hχ hc
  obtain ⟨C, hC, hb⟩ := schwartz_kernel_decay K q
  refine ⟨C, hC, ?_, ?_⟩
  · rw [← hK]
    exact K.differentiable
  · simpa only [hK] using hb

theorem dyadicAnnularKernel_eq_dilatedKernel {n : ℕ} (χ : Space n → ℂ) (k : ℤ) :
    dyadicAnnularKernel χ k = OAI.Analysis.Fourier.SquareFunction.dilatedKernel (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) ((2 : ℝ) ^ k) := by
  funext x
  have h := angularInverse_dilate χ (r := (2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _) x
  simpa only [dyadicAnnularKernel, OAI.Analysis.Fourier.SquareFunction.dilatedKernel, zpow_neg, inv_pow, inv_inv,
    Complex.real_smul, smul_eq_mul] using h

theorem convolveKernel_dyadicAnnularKernel {n : ℕ} (χ f : Space n → ℂ) (k : ℤ) :
    OAI.Analysis.Fourier.SquareFunction.convolveKernel (dyadicAnnularKernel χ k) f = dyadicAnnularConvolution χ k f := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.convolveKernel, dyadicAnnularConvolution, OAI.Analysis.Fourier.WavePackets.complexConvolution,
    smul_eq_mul]
  have h := integral_sub_left_eq_self
    (fun y : Space n ↦ dyadicAnnularKernel χ k y * f (x - y)) volume x
  simpa only [sub_sub_cancel, mul_comm] using h

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The low and far-high vector estimates when every kernel acts on one
common input. Their maximal envelope is that of the single input, not of
its repeated finite vector. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set Metric
open scoped ENNReal

theorem low_cube_common_input {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (hq : (n : ℝ) < q) (hC : 0 ≤ C)
    (K : s → Space n → H) (f : Space n → ℂ)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hB : ∀ i, BddAbove (range fun x => ‖K i x‖))
    (hfm : Measurable f) (hfi : Integrable f)
    {j L : ℤ} (hL : 0 ≤ L) (hj : (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)) ≤ 1)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q)
    (hM : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞) :
    vectorNorm (lowScaleDifference Subtype.val j L
      (fun i => convolveKernel (K i) f x)
      (fun i => convolveKernel (K i) f (cubeCorner Q))) ≤
      scaleKernelConstant n q q C L * (ballMaximal volume (fun y => ‖f y‖ₑ) z).toReal := by
  classical
  let M := ballMaximal volume (fun y => ‖f y‖ₑ) z
  have hv : vectorNorm (lowScaleDifference Subtype.val j L
      (fun i => convolveKernel (K i) f x) (fun i => convolveKernel (K i) f (cubeCorner Q))) ≤
      Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * (C * 2 ^ q * (polynomialKernelMass n q).toReal * M.toReal) := by
    apply low_scale_vector_le s (j := j) (L := L) _ (by positivity)
    intro i
    by_cases hi : i.val ≤ j - L
    · have hij : i.val ≤ j := by omega
      have ha : 0 < (2 : ℝ) ^ i.val := zpow_pos (by norm_num) _
      have has : (2 : ℝ) ^ i.val * (2 * (n : ℝ) * d) ≤ 1 := by
        apply le_trans _ (reference_scale_unit hj hij)
        apply mul_le_mul_of_nonneg_left _ ha.le
        nlinarith
      have hfactor : (2 : ℝ) ^ i.val * ((n : ℝ) * d) ≤ (2 : ℝ) ^ (i.val - j) := by
        apply le_trans _ (reference_scale_upper hj i.val)
        apply mul_le_mul_of_nonneg_left _ ha.le
        nlinarith [mul_nonneg (Nat.cast_nonneg n) hd.le]
      have hh := low_convolution_on_cube Q hd hside ha (lt_of_le_of_lt (Nat.cast_nonneg n) hq)
        hC has (hKd i) (hK i) (hB i) hfm hfi hx hz
      have hh' : ‖convolveKernel (K i) f x - convolveKernel (K i) f (cubeCorner Q)‖ₑ ≤
          ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (i.val - j)) * (polynomialKernelMass n q * M) := by
        apply hh.trans
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_left hfactor (show 0 ≤ C * 2 ^ q by positivity)]
      have hn := norm_le_of_enorm_product (by positivity : 0 ≤ C * 2 ^ q * (2 : ℝ) ^ (i.val - j))
        (polynomialKernelMass_lt_top hq).ne hM hh'
      simp only [lowScaleDifference, hi, ite_true, if_true]
      convert hn using 1 <;> first | rfl | ring
    · simp only [lowScaleDifference, hi, ite_false, if_false, norm_zero, zero_mul, le_refl]
  convert hv using 1
  all_goals try with_reducible_and_instances rfl
  unfold scaleKernelConstant
  ring

theorem high_cube_common_input {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (K : s → Space n → H) (f : Space n → ℂ)
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : Measurable f)
    {j L : ℤ} (hj : 1 / 2 < (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)))
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q)
    (hM : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞) :
    vectorNorm (highScaleTerm Subtype.val j L (fun i => convolveKernel (K i)
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator f) x)) ≤
      scaleKernelConstant n q (q - 1) C L * (ballMaximal volume (fun y => ‖f y‖ₑ) z).toReal := by
  classical
  let M := ballMaximal volume (fun y => ‖f y‖ₑ) z
  have hv : vectorNorm (highScaleTerm Subtype.val j L (fun i => convolveKernel (K i)
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator f) x)) ≤
      Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * (C * 2 ^ q * (polynomialKernelMass n (q - 1)).toReal * M.toReal) := by
    apply high_scale_vector_le s (j := j) (L := L) _ (by positivity)
    intro i
    by_cases hi : j + L ≤ i.val
    · have ha : 0 < (2 : ℝ) ^ i.val := zpow_pos (by norm_num) _
      have hr : 0 < q - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hfactor : ((2 : ℝ) ^ i.val * (4 * (((n : ℝ) + 1) * d)))⁻¹ ≤
          (2 : ℝ) ^ (-(i.val - j)) := by
        convert reference_tail_inverse hj i.val using 1 <;> first | (with_reducible_and_instances rfl) | (congr 2 ; ring)
      have hh := tail_convolution_on_cube Q hd hside ha hr (by linarith : q - 1 ≤ q)
        hC (hK i) hfm hx hz
      rw [show q - 1 - q = (-1 : ℝ) by ring, Real.rpow_neg_one] at hh
      have hh' : ‖convolveKernel (K i)
          ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator f) x‖ₑ ≤
          ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (-(i.val - j))) *
            (polynomialKernelMass n (q - 1) * M) := by
        apply hh.trans
        apply mul_le_mul_left
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfactor (by positivity))
      have hn := norm_le_of_enorm_product (by positivity : 0 ≤ C * 2 ^ q * (2 : ℝ) ^ (-(i.val - j)))
        (polynomialKernelMass_lt_top (show (n : ℝ) < q - 1 by linarith)).ne hM hh'
      simp only [highScaleTerm, hi, ite_true, if_true]
      convert hn using 1 <;> first | rfl | ring
    · simp only [highScaleTerm, hi, ite_false, if_false, norm_zero, zero_mul, le_refl]
  convert hv using 1
  all_goals try with_reducible_and_instances rfl
  unfold scaleKernelConstant
  ring

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! A common-input square-function estimate from an aggregate L² bound.
This is the sharp-function part of the Littlewood–Paley upper estimate. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set Metric
open scoped ENNReal

theorem vectorNorm_unit_nonneg {r : ℝ} (hr : 0 ≤ r) :
    vectorNorm (fun _ : Unit => r) = r := by
  simp only [vectorNorm_eq_sqrt, Finset.univ_unique, Finset.sum_singleton]
  rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq hr]

theorem localized_common_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (Q : BoxIntegral.Box (Fin n)) {d : ℝ} (hd : 0 < d)
    (hside : ∀ i, Q.upper i - Q.lower i = d)
    (u : I → Space n → H) (f : Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : Measurable f) {B : ℝ≥0∞}
    (h2 : eLpNorm (fun x => vectorNorm (fun i => u i x)) 2 volume ≤ B * eLpNorm
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d))).indicator f) 2 volume)
    {z : Space n} (hz : z ∈ euclideanBox Q) :
    (∫⁻ x in euclideanBox Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) /
      volume (euclideanBox Q) ≤ B * (cubeBallRatio n * ballMaximal volume
        (fun x => ‖f x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  have hh := localized_cube_vector_average Q hd hside
    (fun _ : Unit => fun x => vectorNorm (fun i => u i x)) (fun _ : Unit => f)
    (fun _ => measurable_vectorNorm u hu) (fun _ => hf) (fun _ => h2) hz
  simpa only [vectorNorm_unit_nonneg (vectorNorm_nonneg _),
    Finset.univ_unique, Finset.sum_singleton] using hh

noncomputable def commonInputEnvelope {n : ℕ} (f : Space n → ℂ)
    (q C : ℝ) (B : ℝ≥0∞) (z : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C 0) * ballMaximal volume (fun y => ‖f y‖ₑ) z +
    B * (cubeBallRatio n * ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1) * ballMaximal volume (fun y => ‖f y‖ₑ) z

theorem common_input_cube_oscillation {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : Space n → ℂ)
    {q C : ℝ} (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : Measurable f) (hfi : Integrable f) (hf2 : MemLp f 2 volume) {B : ℝ≥0∞}
    (h2 : ∀ (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) g x)) 2 volume ≤ B * eLpNorm g 2 volume)
    (hM : ∀ z, ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞)
    (Q : BoxIntegral.Box (Fin n)) (hQ : IsCubeBox Q) :
    ∃ c : ℝ, ∀ z ∈ euclideanBox Q,
      (∫⁻ x in euclideanBox Q, ‖vectorNorm (fun i => convolveKernel (K i) f x) - c‖ₑ) /
        volume (euclideanBox Q) ≤ commonInputEnvelope f q C B z := by
  classical
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  let d := Q.upper i₀ - Q.lower i₀
  have hd : 0 < d := sub_pos.mpr (Q.lower_lt_upper i₀)
  have hside : ∀ i, Q.upper i - Q.lower i = d := fun i => hQ i i₀
  obtain ⟨j, hjlo, hjhi⟩ := exists_dyadic_reference
    (show 0 < 2 * (((n : ℝ) + 1) * d) by positivity)
  let P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d))
  have hP : MeasurableSet P := isOpen_ball.measurableSet
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB (i : s) : BddAbove (range fun x => ‖K i x‖) := by
    refine ⟨C * ((2 : ℝ) ^ i.val) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK i) x
  let u := fun i x => convolveKernel (K i) f x
  let a := fun i x => lowScaleDifference Subtype.val j 0 (fun i => u i x)
    (fun i => u i (cubeCorner Q)) i
  let c := fun i x => highScaleTerm Subtype.val j 1
    (fun i => convolveKernel (K i) (P.indicator f) x) i
  let t := fun i x => highScaleTerm Subtype.val j 1
    (fun i => convolveKernel (K i) (Pᶜ.indicator f) x) i
  let w := lowScaleCenter Subtype.val j 0 (fun i => u i (cubeCorner Q))
  have hu (i : s) : Measurable (u i) :=
    (continuous_convolveKernel hfi (hKd i).continuous (hB i)).measurable
  have ha (i : s) : Measurable (a i) := by
    dsimp only [a, lowScaleDifference]
    split_ifs
    · exact (hu i).sub measurable_const
    · exact measurable_const
  have hc (i : s) : Measurable (c i) := by
    dsimp only [c, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel (hfi.indicator hP) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have ht (i : s) : Measurable (t i) := by
    dsimp only [t, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel (hfi.indicator hP.compl) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have hdecomp (x : Space n) (i : s) : u i x - w i = a i x + 0 + c i x + t i x := by
    by_cases hi : i.val ≤ j
    · have hi' : ¬j + 1 ≤ i.val := by omega
      simp only [w, a, c, t, lowScaleCenter, lowScaleDifference, highScaleTerm,
        sub_zero, hi, hi', ite_true, if_true, ite_false, if_false, add_zero]
    · have hi' : j + 1 ≤ i.val := by omega
      simpa only [u, w, a, c, t, lowScaleCenter, lowScaleDifference, highScaleTerm,
        sub_zero, hi, hi', ite_false, if_false, ite_true, if_true, add_zero, zero_add] using
        convolveKernel_indicator_add_compl hfi (hKd i).continuous (hB i) hP x
  refine ⟨vectorNorm w, ?_⟩
  intro z hz
  have havg := centered_vector_average_le_four volume (measurable_euclideanBox Q)
    u a (fun _ _ => (0 : H)) c t w ha (fun _ => measurable_const) hc ht (fun x _ => hdecomp x)
  have hzero : (∫⁻ x in euclideanBox Q,
      ENNReal.ofReal (vectorNorm (fun _ : s => (0 : H)))) / volume (euclideanBox Q) = 0 := by
    simp [vectorNorm_eq_sqrt]
  rw [hzero, add_zero] at havg
  apply havg.trans
  unfold commonInputEnvelope
  apply add_le_add
  · apply add_le_add
    · apply set_average_le_const volume (measurable_euclideanBox Q)
        (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
        (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
      intro x hx
      have hh := ENNReal.ofReal_le_ofReal (low_cube_common_input s Q hd hside
        (by linarith : (n : ℝ) < q) hC K f hKd hK' hB hfm hfi (L := 0)
        (by norm_num) hjhi hx hz (hM z))
      simpa only [ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC), ENNReal.ofReal_toReal (hM z)] using hh
    · apply localized_common_vector_average Q hd hside c f hc hfm (z := z) (hz := hz)
      apply le_trans _ (h2 _ (hfi.indicator hP) (hf2.indicator hP))
      apply eLpNorm_mono
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)]
      apply vectorNorm_mono
      intro i
      dsimp only [c, highScaleTerm]
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg (convolveKernel (K i) (P.indicator f) x)
  · apply set_average_le_const volume (measurable_euclideanBox Q)
      (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
      (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    intro x hx
    have hh := ENNReal.ofReal_le_ofReal (high_cube_common_input s Q hd hside hq hC K f hK hfm
      hjlo (L := 1) hx hz (hM z))
    simpa only [ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC), ENNReal.ofReal_toReal (hM z)] using hh

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The common-input Littlewood–Paley bound. Only a uniform aggregate L²
estimate and the actual differentiated kernel bounds remain as hypotheses.
For annular Fourier projections the L² hypothesis follows from overlap. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

noncomputable def commonInputEnvelopeConstant (n : ℕ) (p q C : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C 0) * maximalLpConstant n p +
    (B * cubeBallRatio n ^ (1 / 2 : ℝ)) * squareMaximalLpConstant n p +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1) * maximalLpConstant n p

noncomputable def commonInputLpConstant (n : ℕ) (p q C : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  sharpLpConstant n p * commonInputEnvelopeConstant n p q C B

theorem commonInputLpConstant_ne_top {n : ℕ} {p q C : ℝ} {B : ℝ≥0∞}
    (hp : 2 < p) (hB : B ≠ ∞) : commonInputLpConstant n p q C B ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hm : maximalLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hs : squareMaximalLpConstant n p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) ENNReal.ofReal_ne_top)
  have hd : cubeBallRatio n ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne
  have ht : sharpLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ht (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm, ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hd) hs⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩)

theorem measurable_commonInputEnvelope {n : ℕ} (f : Space n → ℂ) (q C : ℝ) (B : ℝ≥0∞) :
    Measurable (commonInputEnvelope f q C B) := by
  have hm := measurable_ballMaximal volume (fun y => ‖f y‖ₑ)
  have hs : Measurable (fun z => B * (cubeBallRatio n *
      ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ)) :=
    (((measurable_ballMaximal volume _).const_mul _).pow_const _).const_mul _
  exact ((hm.const_mul _).add hs).add (hm.const_mul _)

theorem commonInputEnvelope_ne_top {n : ℕ} (f : Space n → ℂ)
    (hfb : BddAbove (range fun x => ‖f x‖)) (q C : ℝ) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (z : Space n) : commonInputEnvelope f q C B z ≠ ∞ := by
  have hm : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞ := by
    simpa only [ofReal_norm] using ballMaximal_ofReal_ne_top_of_bounded hfb z
  have hs := ballMaximal_enorm_sq_ne_top hfb z
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,
      ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (cubeBallRatio_lt_top n).ne hs))⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩

theorem eLpNorm_commonInputEnvelope_le {n : ℕ} (f : Space n → ℂ)
    (hf : Measurable f) {p : ℝ} (hp : 2 < p) (q C : ℝ) (B : ℝ≥0∞) :
    eLpNorm (commonInputEnvelope f q C B) (ENNReal.ofReal p) volume ≤
      commonInputEnvelopeConstant n p q C B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  let M := ballMaximal volume (fun y => ‖f y‖ₑ)
  let V := fun x => ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) x ^ (1 / 2 : ℝ)
  let A := ENNReal.ofReal (scaleKernelConstant n q q C 0)
  let E := B * cubeBallRatio n ^ (1 / 2 : ℝ)
  let T := ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1)
  have hM : Measurable M := measurable_ballMaximal volume _
  have hV : Measurable V := (measurable_ballMaximal volume _).pow_const _
  have hMl : eLpNorm M (ENNReal.ofReal p) volume ≤
      maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume := by
    simpa only [M, maximalLpConstant, ofReal_norm, eLpNorm_norm f] using
      eLpNorm_euclidean_ballMaximal_le (n := n) hf.norm (fun x => norm_nonneg (f x)) (by linarith : 1 < p)
  have hVl : eLpNorm V (ENNReal.ofReal p) volume ≤
      squareMaximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume := by
    simpa only [V, squareMaximalLpConstant, ofReal_norm_sq, eLpNorm_norm f] using
      eLpNorm_square_maximal_le (n := n) hf.norm (fun x => norm_nonneg (f x)) hp
  have he : commonInputEnvelope f q C B = fun x => A * M x + 0 + E * V x + T * M x := by
    funext x
    dsimp only [commonInputEnvelope, A, M, E, V, T]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [add_zero, mul_assoc]
  rw [he]
  apply (eLpNorm_ennreal_four_add_le volume _ _ _ _ (hM.const_mul A) measurable_const
    (hV.const_mul E) (hM.const_mul T) hp1).trans
  rw [eLpNorm_ennreal_const_mul volume hM A hp0,
    eLpNorm_ennreal_const_mul volume hV E hp0, eLpNorm_ennreal_const_mul volume hM T hp0]
  have hz : eLpNorm (fun _ : Space n => (0 : ℝ≥0∞)) (ENNReal.ofReal p) volume = 0 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self,
      ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
  rw [hz, add_zero]
  calc
    _ ≤ A * (maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) +
        E * (squareMaximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) +
        T * (maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) :=
      add_le_add (add_le_add (mul_le_mul_right hMl _) (mul_le_mul_right hVl _)) (mul_le_mul_right hMl _)
    _ = _ := by dsimp only [commonInputEnvelopeConstant, A, E, T] <;> ring

/-- A finite family of dyadic kernels with a uniform aggregate L² bound
has a uniform common-input Lᵖ square-function bound, for every `p > 2`.
The constant is independent of the number and location of scales. -/
theorem littlewoodPaley_kernel_family {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : Space n → ℂ)
    {p q C : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : Measurable f) (hfi : Integrable f) (hfb : BddAbove (range fun x => ‖f x‖))
    (hf2 : MemLp f 2 volume) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h2 : ∀ (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) g x)) 2 volume ≤ B * eLpNorm g 2 volume) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) f x)) (ENNReal.ofReal p) volume ≤
      commonInputLpConstant n p q C B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKB (i : s) : BddAbove (range fun x => ‖K i x‖) := by
    refine ⟨C * ((2 : ℝ) ^ i.val) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK i) x
  have hKi (i : s) : Integrable (K i) := integrable_of_polynomial_decay
    (by positivity) (by linarith : (n : ℝ) < q) (hKd i).continuous.aestronglyMeasurable (hK i)
  have huc (i : s) : Continuous (convolveKernel (K i) f) :=
    continuous_convolveKernel hfi (hKd i).continuous (hKB i)
  have hui (i : s) : Integrable (convolveKernel (K i) f) := integrable_convolveKernel hfi (hKi i)
  have hM (z : Space n) : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞ := by
    simpa only [ofReal_norm] using ballMaximal_ofReal_ne_top_of_bounded hfb z
  have hos := common_input_cube_oscillation s K f hq hC hKd hK hK' hfm hfi hf2 h2 hM
  have hsharp := eLpNorm_le_of_centered_envelope
    (fun x => vectorNorm (fun i => convolveKernel (K i) f x))
    (commonInputEnvelope f q C B) (fun _ => vectorNorm_nonneg _)
    (continuous_vectorNorm _ huc) (integrable_vectorNorm volume _ huc hui)
    (measurable_commonInputEnvelope f q C B) (commonInputEnvelope_ne_top f hfb q C hB)
    (by linarith : 1 < p) (sharpParameter_pos n p) (sharpParameter_small n p) hos
  have hnorm := eLpNorm_commonInputEnvelope_le f hfm hp q C B
  exact hsharp.trans (by
    change sharpLpConstant n p * _ ≤ _
    simpa only [commonInputLpConstant, mul_assoc] using mul_le_mul_right hnorm (sharpLpConstant n p))

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Set
open scoped ContDiff ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- The annular Littlewood--Paley upper estimate, proved using finite Fourier
overlap and the common-input sharp-function theorem. No square-function
estimate is assumed. -/
theorem littlewoodPaley_annular_convolution {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : Space n → ℂ,
      Measurable f → Integrable f → BddAbove (range (fun x ↦ ‖f x‖)) → MemLp f 2 →
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ dyadicAnnularConvolution χ i.val f x))
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay (hc.toSchwartzMap hχ) 0
  have hb (ξ : Space n) : ‖χ ξ‖ ≤ M := by
    change ‖(hc.toSchwartzMap hχ) ξ‖ ≤ M
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm ξ).1
  let q : ℝ := n + 2
  have hq : (n : ℝ) + 1 < q := by dsimp [q] <;> linarith
  obtain ⟨C, hC, hKd, hK⟩ := angularInverse_kernel_decay hχ hc q
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let D := OAI.Analysis.Fourier.SquareFunction.commonInputLpConstant n p q C B
  have hD : D ≠ ⊤ := OAI.Analysis.Fourier.SquareFunction.commonInputLpConstant_ne_top hp hB
  have hd : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro s f hfm hfi hfb hf2
  have hkD (i : s) : Differentiable ℝ (dyadicAnnularKernel χ i.val) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.differentiable_dilatedKernel hKd _
  have hk (i : s) (x : Space n) : ‖dyadicAnnularKernel χ i.val x‖ ≤
      C * ((2 : ℝ) ^ i.val) ^ n * ((2 : ℝ) ^ i.val * ‖x‖ + 1) ^ (-q) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.dilatedKernel_decay (by positivity) (fun y ↦ (hK y).1) x
  have hk' (i : s) (x : Space n) : ‖fderiv ℝ (dyadicAnnularKernel χ i.val) x‖ ≤
      C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
        ((2 : ℝ) ^ i.val * ‖x‖ + 1) ^ (-q) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.dilatedKernel_derivative_decay (by positivity) hKd (fun y ↦ (hK y).2) x
  have h2 (g : Space n → ℂ) (hg : Integrable g) (hg2 : MemLp g 2) :
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        OAI.Analysis.Fourier.SquareFunction.convolveKernel (dyadicAnnularKernel χ i.val) g x)) 2 volume ≤ B * eLpNorm g 2 volume := by
    simp only [convolveKernel_dyadicAnnularKernel]
    exact eLpNorm_dyadicAnnularConvolution_vector_two hχ.continuous hc hband hM.le hb hg hg2 s
  have H := OAI.Analysis.Fourier.SquareFunction.littlewoodPaley_kernel_family s (fun i ↦ dyadicAnnularKernel χ i.val) f
    hp hq hC.le hkD hk hk' hfm hfi hfb hf2 hB h2
  simp only [convolveKernel_dyadicAnnularKernel] at H
  exact H.trans (mul_le_mul' hd le_rfl)

theorem annularProject_eq_dyadicAnnularConvolution {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (k : ℤ) (f : SchwartzMap (Space n) ℂ) :
    (annularProject χ ((2 : ℝ) ^ (-k)) f : Space n → ℂ) =
      dyadicAnnularConvolution χ k f := by
  funext x
  rw [annularProject_eq_frequencyHalfWave hχ hc (by positivity)]
  exact frequencyHalfWave_zero_eq_convolution hχ.continuous hc (by positivity) f.integrable x

theorem littlewoodPaley_annular_projection {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ ((2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, h⟩ := littlewoodPaley_annular_convolution hχ hc hband hp
  refine ⟨A, hA, ?_⟩
  intro s f
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay f 0
  have hfb : BddAbove (range (fun x : Space n ↦ ‖f x‖)) := by
    refine ⟨M, ?_⟩
    rintro y ⟨x, rfl⟩
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm x).1
  simpa only [← annularProject_eq_dyadicAnnularConvolution hχ hc] using
    h s f f.continuous.measurable f.integrable hfb (f.memLp 2 volume)

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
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

theorem sum_rpow_le_vectorNorm_rpow {I : Type*} [Fintype I] (v : I → ℂ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∑ i, ‖v i‖ₑ ^ p ≤ ‖OAI.Analysis.Fourier.SquareFunction.vectorNorm v‖ₑ ^ p := by
  have h := OAI.Analysis.Fourier.SquareFunction.sum_rpow_le_rpow_sum Finset.univ (fun i ↦ ‖v i‖ₑ ^ (2 : ℝ))
    (by linarith : 1 ≤ p / 2)
  rw [← OAI.Analysis.Fourier.SquareFunction.enorm_vectorNorm_sq, ← ENNReal.rpow_mul] at h
  rw [Real.enorm_eq_ofReal (OAI.Analysis.Fourier.SquareFunction.vectorNorm_nonneg v)]
  simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h

theorem sum_eLpNorm_rpow_le_vectorNorm {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : I → X → ℂ) (hQ : ∀ i, Measurable (Q i))
    (s : Finset I) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i ∈ s, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p ≤
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hv : Measurable (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) :=
    OAI.Analysis.Fourier.SquareFunction.measurable_vectorNorm _ (fun i ↦ hQ i.val)
  have he (i : I) := eLpNorm_rpow_eq_lintegral hp0 (hQ i).aestronglyMeasurable (μ := μ)
  simp_rw [he]
  rw [← lintegral_finsetSum s (fun i _ ↦ (hQ i).enorm.pow_const p),
    eLpNorm_rpow_eq_lintegral hp0 hv.aestronglyMeasurable]
  apply lintegral_mono
  intro x
  have h := sum_rpow_le_vectorNorm_rpow (fun i : s ↦ Q i.val x) hp
  rw [Finset.sum_coe_sort s (fun i ↦ ‖Q i x‖ₑ ^ p)] at h
  exact h

theorem tsum_eLpNorm_rpow_le_of_square_function {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : I → X → ℂ) (hQ : ∀ i, Measurable (Q i))
    {p : ℝ} (hp : 2 ≤ p) {A : ℝ≥0∞}
    (hbound : ∀ s : Finset I,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ≤ A) :
    ∑' i, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p ≤ A ^ p := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  exact (sum_eLpNorm_rpow_le_vectorNorm μ Q hQ s hp).trans
    (ENNReal.rpow_le_rpow (hbound s) (by linarith))

theorem eLpNorm_iSup_rpow_le_tsum {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (T : I → X → ℝ≥0∞) (hT : ∀ i, Measurable (T i))
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ^ p ≤
      ∑' i, eLpNorm (T i) (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_rpow_eq_lintegral hp (Measurable.iSup hT).aestronglyMeasurable]
  simp only [enorm_eq_self]
  calc
    _ ≤ ∫⁻ x, ∑' i, T i x ^ p ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      have he : (⨆ i, T i x) ^ p = ⨆ i, T i x ^ p :=
        (ENNReal.orderIsoRpow p hp).map_iSup (fun i ↦ T i x)
      rw [he]
      exact iSup_le (fun i ↦ ENNReal.le_tsum (f := fun j ↦ T j x ^ p) i)
    _ = ∑' i, ∫⁻ x, T i x ^ p ∂μ := lintegral_tsum (fun i ↦ ((hT i).pow_const p).aemeasurable)
    _ = _ := by
      apply tsum_congr
      intro i
      simpa only [enorm_eq_self] using (eLpNorm_rpow_eq_lintegral hp (hT i).aestronglyMeasurable (μ := μ)).symm

/-- Countably many local maximal estimates are summed using an actual
finite-family square-function bound. -/
theorem eLpNorm_iSup_le_from_square_function {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (T : I → X → ℝ≥0∞) (Q : I → X → ℂ)
    (hT : ∀ i, Measurable (T i)) (hQ : ∀ i, Measurable (Q i))
    {p : ℝ} (hp : 2 ≤ p) {A C : ℝ≥0∞}
    (hlocal : ∀ i, eLpNorm (T i) (ENNReal.ofReal p) μ ≤ C * eLpNorm (Q i) (ENNReal.ofReal p) μ)
    (hsquare : ∀ s : Finset I,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ≤ A) :
    eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ≤ C * A := by
  have hp0 : 0 < p := by linarith
  have hs := tsum_eLpNorm_rpow_le_of_square_function μ Q hQ hp hsquare
  have H : eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ^ p ≤ (C * A) ^ p := by
    calc
      _ ≤ ∑' i, eLpNorm (T i) (ENNReal.ofReal p) μ ^ p := eLpNorm_iSup_rpow_le_tsum μ T hT hp0
      _ ≤ ∑' i, C ^ p * eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p := by
        apply ENNReal.tsum_le_tsum
        intro i
        simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] using ENNReal.rpow_le_rpow (hlocal i) hp0.le
      _ = C ^ p * ∑' i, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p := ENNReal.tsum_mul_left
      _ ≤ C ^ p * A ^ p := mul_le_mul' le_rfl hs
      _ = _ := (ENNReal.mul_rpow_of_nonneg _ _ hp0.le).symm
  have HH := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp0))
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using HH

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem tendsto_fourierInv_bounded_symbols {n : ℕ} {m : ℕ → Space n → ℂ} {mlimit g : Space n → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (m j) volume) {C : ℝ}
    (hb : ∀ j ξ, ‖m j ξ‖ ≤ C) (hg : Integrable g)
    (hl : ∀ ξ, Tendsto (fun j ↦ m j ξ) atTop (𝓝 (mlimit ξ))) (x : Space n) :
    Tendsto (fun j ↦ 𝓕⁻ (fun ξ ↦ m j ξ * g ξ) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ mlimit ξ * g ξ) x)) := by
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul]
  apply tendsto_integral_of_dominated_convergence (fun ξ ↦ C * ‖g ξ‖)
  · intro j
    exact (OAI.Analysis.Fourier.SquareFunction.continuous_spatialPhase x).aestronglyMeasurable.smul ((hm j).mul hg.aestronglyMeasurable)
  · exact hg.norm.const_mul C
  · intro j
    exact Eventually.of_forall (fun ξ ↦ by
      simpa only [norm_smul, OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase, one_mul, norm_mul] using
        mul_le_mul_of_nonneg_right (hb j ξ) (norm_nonneg (g ξ)))
  · exact Eventually.of_forall (fun ξ ↦ tendsto_const_nhds.smul ((hl ξ).mul tendsto_const_nhds))

theorem eLpNorm_le_of_tendsto_pointwise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℂ} {g : X → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : AEStronglyMeasurable g μ) (hlim : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x)))
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hb : ∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ B := by
  have he (j : ℕ) : (∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    rw [← eLpNorm_rpow_eq_lintegral hp (hf j)]
    exact ENNReal.rpow_le_rpow (hb j) hp.le
  have H : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    calc
      _ = ∫⁻ x, liminf (fun j ↦ ‖f j x‖ₑ ^ p) atTop ∂μ := by
        apply lintegral_congr
        intro x
        have ht : Tendsto (fun j ↦ ‖f j x‖ₑ ^ p) atTop (𝓝 (‖g x‖ₑ ^ p)) :=
          ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
            (continuous_enorm.continuousAt.tendsto.comp (hlim x))
        exact ht.liminf_eq.symm
      _ ≤ liminf (fun j ↦ ∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) atTop :=
        lintegral_liminf_le' (fun j ↦ (hf j).enorm.pow_const p)
      _ ≤ B ^ p := liminf_le_of_frequently_le (Frequently.of_forall he)
  rw [← eLpNorm_rpow_eq_lintegral hp hg] at H
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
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

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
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

theorem convolveKernel_add {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖))
    {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) :
    convolveKernel K (f + g) = fun x => convolveKernel K f x + convolveKernel K g x := by
  funext x
  unfold convolveKernel
  simp only [Pi.add_apply, add_smul]
  exact integral_add (integrable_convolveKernel_integrand hf hK hB x)
    (integrable_convolveKernel_integrand hg hK hB x)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def complexDualityPartner (p : ℝ) (z : ℂ) : ℂ := ‖z‖ ^ (p - 2) • star z

theorem measurable_complexDualityPartner (p : ℝ) : Measurable (complexDualityPartner p) := by
  unfold complexDualityPartner
  fun_prop

theorem norm_complexDualityPartner {p : ℝ} (hp : 1 < p) (z : ℂ) :
    ‖complexDualityPartner p z‖ = ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · simp [complexDualityPartner, hz, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    _ = ‖z‖ ^ (p - 2) * ‖z‖ := by
      simp only [complexDualityPartner, norm_smul, norm_star, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    _ = ‖z‖ ^ (p - 2) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ‖z‖ ^ (p - 1) := by rw [← Real.rpow_add hn]; congr 1 ; ring

theorem complexDualityPartner_mul {p : ℝ} (hp : 1 < p) (z : ℂ) :
    complexDualityPartner p z * z = Complex.ofReal (‖z‖ ^ p) := by
  by_cases hz : z = 0
  · simp [complexDualityPartner, hz, Real.zero_rpow (by linarith : p ≠ 0)]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [complexDualityPartner, Complex.real_smul, mul_assoc]
  change Complex.ofReal (‖z‖ ^ (p - 2)) * (star z * z) = _
  rw [show star z * z = Complex.ofReal (‖z‖ ^ 2) by simpa using Complex.conj_mul' z,
    ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hn]
  congr 1
  norm_num

theorem aestronglyMeasurable_complexDualityPartner {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (p : ℝ) :
    AEStronglyMeasurable (fun x ↦ complexDualityPartner p (f x)) μ :=
  ((measurable_complexDualityPartner p).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

theorem eLpNorm_complexDualityPartner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun x ↦ complexDualityPartner p (f x)) (ENNReal.ofReal (p / (p - 1))) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1) := by
  have he : ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
  rw [← he, ← eLpNorm_norm_rpow f (show 0 < p - 1 by linarith)]
  rw [← eLpNorm_norm (fun x ↦ complexDualityPartner p (f x))]
  congr 1
  funext x
  exact norm_complexDualityPartner hp (f x)

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem enorm_integral_mul_le_eLpNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖∫ x, f x * g x ∂μ‖ₑ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have := hpq.ennrealOfReal
  calc
    _ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun x ↦ f x * g x) 1 μ := (eLpNorm_one_eq_lintegral_enorm).symm
    _ ≤ _ := by
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_def] using
        (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := 1) hg hf)

theorem enorm_integral_complexDualityPartner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {f : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ‖∫ x, complexDualityPartner p (f x) * f x ∂μ‖ₑ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hi : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hf.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  simp_rw [complexDualityPartner_mul hp]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x ↦ by positivity))]
  rw [eLpNorm_rpow_eq_lintegral hp0 hf.aestronglyMeasurable]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]

theorem eLpNorm_le_of_integral_mul_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {f : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) {A : ℝ≥0∞}
    (hbound : ∀ g : X → ℂ, MemLp g (ENNReal.ofReal (p / (p - 1))) μ →
      ‖∫ x, g x * f x ∂μ‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ A := by
  by_cases hAt : A = ⊤
  · simp [hAt]
  let N := eLpNorm f (ENNReal.ofReal p) μ
  have hNt : N ≠ ⊤ := hf.eLpNorm_ne_top
  by_cases hN0 : N = 0
  · change N ≤ A
    simp [hN0]
  have hNpos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  have hpartner : MemLp (fun x ↦ complexDualityPartner p (f x))
      (ENNReal.ofReal (p / (p - 1))) μ := by
    refine ⟨aestronglyMeasurable_complexDualityPartner hf.aestronglyMeasurable p, ?_⟩
    rw [eLpNorm_complexDualityPartner μ hf.aestronglyMeasurable hp]
    exact (ENNReal.rpow_ne_top_of_nonneg (by linarith) hf.eLpNorm_ne_top).lt_top
  have H := hbound (fun x ↦ complexDualityPartner p (f x)) hpartner
  rw [enorm_integral_complexDualityPartner μ hp hf,
    eLpNorm_complexDualityPartner μ hf.aestronglyMeasurable hp] at H
  change N ^ p ≤ A * N ^ (p - 1) at H
  have Hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hAt (ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt)) H
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at Hr
  have he : N.toReal ^ p = N.toReal * N.toReal ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [he] at Hr
  have Hfinal : N.toReal ≤ A.toReal := by
    by_contra h
    have Hpos := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (Real.rpow_pos_of_pos hNpos (p - 1))
    nlinarith
  exact (ENNReal.toReal_le_toReal hNt hAt).mp Hfinal

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem angularFourier_star {n : ℕ} (f : Space n → ℂ) (ω : Space n) :
    star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω) =
      ∫ x, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * f x := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  change (starRingEnd ℂ) (∫ x, Complex.exp (-Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * star (f x)) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← Complex.exp_conj]

/-- The actual angular-frequency restriction/extension pairing, including
absolute integrability of the double integral. -/
theorem integral_sphericalExtension_pairing {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    ∫ x, f x * OAI.Analysis.Fourier.Restriction.sphericalExtension g x =
      ∫ ω, g ω * star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  have hi : Integrable (fun z : Space n × Space n ↦
      f z.1 * (Complex.exp (Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ)) * g z.2))
      (volume.prod (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun z : Space n × Space n ↦
          Complex.exp (Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ))) := by fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with z
      simp only [norm_mul, norm_spherical_character, one_mul, le_refl]
  calc
    _ = ∫ x, ∫ ω, f x *
        (Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, integral_const_mul]
    _ = ∫ ω, (∫ x, f x *
        (Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [angularFourier_star, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Interpolation of a finite `Lp` norm with a pointwise uniform bound.
The measure space need not have finite total measure. -/
theorem eLpNorm_le_of_enorm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {B : ℝ≥0∞} (hB : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ B) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      B ^ ((q - p) / q) * eLpNorm f (ENNReal.ofReal p) μ ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hdiff : 0 ≤ q - p := sub_nonneg.mpr hpq
  have H : eLpNorm f (ENNReal.ofReal q) μ ^ q ≤
      B ^ (q - p) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hf, OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf,
      ← lintegral_const_mul'' _ (hf.enorm.pow_const p)]
    apply lintegral_mono_ae
    filter_upwards [hB] with x hx
    calc
      ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (q - p) * ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hp.le]
        congr 1
        ring
      _ ≤ B ^ (q - p) * ‖f x‖ₑ ^ p := by
        exact mul_le_mul (ENNReal.rpow_le_rpow hx hdiff) le_rfl zero_le zero_le
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hq))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hq)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at H'
  simpa only [div_eq_mul_inv, one_mul] using H'

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def amplitudeLow {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | ‖f x‖ ≤ t}.indicator f

def amplitudeHigh {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | t < ‖f x‖}.indicator f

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

theorem enorm_amplitudeLow_le {X : Type*} (f : X → ℂ) {t : ℝ} (_ : 0 ≤ t) (x : X) :
    ‖amplitudeLow f t x‖ₑ ≤ ENNReal.ofReal t := by
  by_cases hx : ‖f x‖ ≤ t
  · simpa [amplitudeLow, hx, ← ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  · simp [amplitudeLow, hx]

theorem memLp_amplitudeLow_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (amplitudeLow f t) 2 μ := by
  have hlow := integrable_amplitudeLow hf hf1 t
  have H := eLpNorm_le_of_enorm_bound μ hlow.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
    (Filter.Eventually.of_forall (enorm_amplitudeLow_le f ht))
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at H
  refine ⟨hlow.aestronglyMeasurable, ?_⟩
  apply H.trans_lt
  apply ENNReal.mul_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (memLp_one_iff_integrable.mpr hlow).eLpNorm_ne_top

theorem lintegral_amplitudeHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) = ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ∂μ := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  congr 1
  funext x
  by_cases hx : t < ‖f x‖ <;> simp [amplitudeHigh, hx]

theorem lintegral_amplitudeLow_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [← lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  congr 1
  funext x
  by_cases hx : ‖f x‖ ≤ t <;> simp [amplitudeLow, hx]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def amplitudeBand {X : Type*} (f : X → ℂ) (l u : ℝ) : X → ℂ :=
  {x | l < ‖f x‖ ∧ ‖f x‖ ≤ u}.indicator f

theorem amplitudeBand_eq_high_sub_high {X : Type*} (f : X → ℂ)
    {l u : ℝ} (hlu : l ≤ u) (x : X) :
    amplitudeBand f l u x = amplitudeHigh f l x - amplitudeHigh f u x := by
  by_cases hl : l < ‖f x‖
  · by_cases hu : ‖f x‖ ≤ u
    · simp [amplitudeBand, amplitudeHigh, hl, hu, not_lt.mpr hu]
    · simp [amplitudeBand, amplitudeHigh, hl, hu, lt_of_not_ge hu]
  · have hu : ¬ u < ‖f x‖ := fun hu ↦ hl (hlu.trans_lt hu)
    simp [amplitudeBand, amplitudeHigh, hl, hu]

theorem norm_amplitudeBand_le_upper {X : Type*} (f : X → ℂ) (l : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (x : X) : ‖amplitudeBand f l u x‖ ≤ u := by
  by_cases hx : l < ‖f x‖ ∧ ‖f x‖ ≤ u
  · simp [amplitudeBand, hx]
  · simp [amplitudeBand, hx, hu]

theorem amplitudeBand_eq_zero_of_le {X : Type*} (f : X → ℂ) (l u : ℝ)
    {x : X} (hx : ‖f x‖ ≤ l) : amplitudeBand f l u x = 0 := by
  simp [amplitudeBand, not_lt.mpr hx]

theorem sum_amplitudeBand_high {X : Type*} (f : X → ℂ) (a : ℕ → ℝ)
    (ha : Monotone a) (N : ℕ) (x : X) :
    (∑ k ∈ Finset.range N, amplitudeBand f (a k) (a (k + 1)) x) =
      amplitudeHigh f (a 0) x - amplitudeHigh f (a N) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, amplitudeBand_eq_high_sub_high f (ha (Nat.le_succ N))]
    ring

theorem sum_amplitudeBand_low {X : Type*} (f : X → ℂ) (a : ℕ → ℝ)
    (ha : Antitone a) (N : ℕ) (x : X) :
    (∑ k ∈ Finset.range N, amplitudeBand f (a (k + 1)) (a k) x) =
      amplitudeHigh f (a N) x - amplitudeHigh f (a 0) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, amplitudeBand_eq_high_sub_high f (ha (Nat.le_succ N))]
    ring

theorem tendsto_amplitudeBand {X : Type*} (f : X → ℂ) (x : X) :
    Tendsto (fun N : ℕ ↦ amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x)
      atTop (𝓝 (f x)) := by
  by_cases hz : f x = 0
  · have he : (fun N : ℕ ↦ amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x) =
        (fun _ ↦ 0) := by
      funext N
      simp [amplitudeBand, hz]
    rw [he, hz]
    exact tendsto_const_nhds
  · have hn : 0 < ‖f x‖ := norm_pos_iff.mpr hz
    have hlo : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ^ N < ‖f x‖ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hn)
    have hhi : ∀ᶠ N : ℕ in atTop, ‖f x‖ ≤ (2 : ℝ) ^ N :=
      (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) ‖f x‖
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hlo, hhi] with N hN hN'
    exact (Set.indicator_of_mem (show x ∈ {y | (1 / 2 : ℝ) ^ N < ‖f y‖ ∧
      ‖f y‖ ≤ (2 : ℝ) ^ N} from ⟨hN, hN'⟩) f).symm

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem angularFourier_const_mul {n : ℕ} (c : ℂ) (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ c * f x) ξ = c * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem angularFourier_congr_ae {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᵐ[volume] g) (ξ : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]

theorem angularFourier_integrand_integrable {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (ξ : Space n) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x) := by
  have hm : AEStronglyMeasurable
      (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) volume :=
    (show Continuous (fun x : Space n ↦
      Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) by fun_prop).aestronglyMeasurable
  apply hf.norm.mono' (hm.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  simp [Complex.norm_exp]

theorem angularFourier_add {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x + g x) ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ + OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  simp_rw [mul_add]
  exact integral_add (angularFourier_integrand_integrable hf ξ)
    (angularFourier_integrand_integrable hg ξ)

theorem angularFourier_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space n → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (f i) ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s (fun i hi ↦ angularFourier_integrand_integrable (hf i hi) ξ)

theorem angularFourier_eq_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hπ, one_smul] using
    OAI.Analysis.Fourier.Wave.angularFourier_scaled f ((2 * Real.pi)⁻¹ • ξ)

theorem continuous_angularFourier {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) : Continuous (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) := by
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  convert hF.comp (show Continuous (fun ξ : Space n ↦ (2 * Real.pi)⁻¹ • ξ) by fun_prop) using 1
  all_goals try with_reducible_and_instances rfl
  funext ξ
  exact angularFourier_eq_scaled f ξ

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Orthogonal invariance of the exact polar surface measure used in the
restriction statements. No replacement probability measure is introduced. -/

open _root_.MeasureTheory Set Metric
open scoped Pointwise ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem sphereMeasure_apply_cone {n : ℕ} {s : Set (Space n)} (hs : MeasurableSet s) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n s = (n : ℝ≥0∞) *
      volume (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space n) 1)) := by
  have he : (Subtype.val : sphere (0 : Space n) 1 → Space n) ''
      ((Subtype.val : sphere (0 : Space n) 1 → Space n) ⁻¹' s) =
      s ∩ sphere (0 : Space n) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨x, hxS⟩, hx, rfl⟩
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' _ (hs.preimage measurable_subtype_coe), he]
  simp [Space]

theorem volume_preimage_orthogonal {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (s : Set (Space n)) : volume (e ⁻¹' s) = volume s := by
  calc
    _ = (Measure.map e volume) s := (e.toHomeomorph.measurableEmbedding.map_apply _ _).symm
    _ = _ := congrArg (fun μ : Measure (Space n) => μ s) e.measurePreserving.map_eq

theorem orthogonal_preimage_cone {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (s : Set (Space n)) :
    Ioo (0 : ℝ) 1 • ((e ⁻¹' s) ∩ sphere (0 : Space n) 1) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space n) 1)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, hy, rfl⟩
    refine ⟨r, hr, e y, ⟨hy.1, ?_⟩, ?_⟩
    · simpa only [mem_sphere, dist_zero_right, e.norm_map] using hy.2
    · simp only [map_smul]
  · rintro ⟨r, hr, y, hy, he⟩
    refine ⟨r, hr, e.symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_preimage, e.apply_symm_apply] using hy.1
    · simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using hy.2
    · apply e.injective
      simpa only [map_smul, e.apply_symm_apply] using he

theorem measurePreserving_sphere_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving e (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs,
    sphereMeasure_apply_cone (hs.preimage e.continuous.measurable),
    orthogonal_preimage_cone, volume_preimage_orthogonal, sphereMeasure_apply_cone hs]

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

theorem ae_sphereMeasure_norm (n : ℕ) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, ‖ω‖ = 1 := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.property

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The real radial Fourier kernel of the manuscript surface measure. -/

open _root_.MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

def sphereCosineKernel {n : ℕ} (x : Space n) : ℝ :=
  ∫ ω, Real.cos (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n

def axisSphereCosineKernel {n : ℕ} (v : Space n) (r : ℝ) : ℝ :=
  sphereCosineKernel (r • v)

theorem sphereCosineKernel_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    sphereCosineKernel (e x) = sphereCosineKernel x := by
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.cos (inner ℝ (e x) ω))
  simpa only [sphereCosineKernel, e.inner_map_map] using H.symm

theorem sphereCosineKernel_eq_of_norm_eq {n : ℕ} {x y : Space n}
    (h : ‖x‖ = ‖y‖) : sphereCosineKernel x = sphereCosineKernel y := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := (ℝ ∙ (x - y))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  rw [← he]
  exact (sphereCosineKernel_orthogonal e x).symm

theorem sphereCosineKernel_radial {n : ℕ} {v : Space n} (hv : ‖v‖ = 1)
    (x : Space n) : sphereCosineKernel x = axisSphereCosineKernel v ‖x‖ := by
  apply sphereCosineKernel_eq_of_norm_eq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hv, mul_one]

theorem integrable_sphere_cosine {n : ℕ} (x : Space n) :
    Integrable (fun ω => Real.cos (inner ℝ x ω)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ)).mono'
    (by fun_prop)
  filter_upwards [] with ω
  exact Real.abs_cos_le_one _

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
/-! Differentiating integrable weighted trigonometric averages with a bounded
frequency parameter. This covers both surface measure and ball densities. -/

open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem hasDerivAt_trigIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (ψ t) t) (hψ : Measurable ψ)
    (hφbound : ∀ t, |φ t| ≤ 1) (hψbound : ∀ t, |ψ t| ≤ 1) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * φ (a y + t * b y) ∂μ)
      (∫ y, w y * b y * ψ (a y + x * b y) ∂μ) x := by
  have hφm : Measurable φ := (show Continuous φ from
    (show Differentiable ℝ φ from fun t => (hφ t).differentiableAt).continuous).measurable
  have hm (t : ℝ) : Measurable (fun y => a y + t * b y) := ha.add (hb.const_mul t)
  have hi (t : ℝ) : Integrable (fun y => w y * φ (a y + t * b y)) μ := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul ((hφm.comp (hm t)).aestronglyMeasurable))
    filter_upwards [] with y
    change |w y * φ (a y + t * b y)| ≤ |w y|
    rw [abs_mul]
    nlinarith [abs_nonneg (w y), hφbound (a y + t * b y)]
  have hd (t : ℝ) (y : X) : HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * b y * ψ (a y + t * b y)) t := by
    have H := ((hφ (a y + t * b y)).comp t
      (((hasDerivAt_id t).mul_const (b y)).const_add (a y))).const_mul (w y)
    change HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * (ψ (a y + t * b y) * (1 * b y))) t at H
    convert H using 1 <;> first | rfl | ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t y => w y * φ (a y + t * b y))
    (F' := fun t y => w y * b y * ψ (a y + t * b y))
    (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi x)
    ((hw.aestronglyMeasurable.mul hb.aestronglyMeasurable).mul
      (hψ.comp (hm x)).aestronglyMeasurable)
    (bound := fun y => |w y| * K) ?_ (hw.abs.mul_const K)
    (Eventually.of_forall fun y t _ => hd t y)
  · exact H.2
  · filter_upwards [hK] with y hy
    intro t ht
    simp only [Real.norm_eq_abs, abs_mul]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans hy
    calc
      |w y| * |b y| * |ψ (a y + t * b y)| ≤ |w y| * K * 1 := by
        gcongr
        exact hψbound _
      _ = _ := mul_one _

theorem hasDerivAt_cosineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.cos (a y + t * b y) ∂μ)
      (∫ y, -(w y * b y * Real.sin (a y + x * b y)) ∂μ) x := by
  convert hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_cos
    Real.measurable_sin.neg Real.abs_cos_le_one
    (fun t => by simpa only [abs_neg] using Real.abs_sin_le_one t) x using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  funext y
  ring

theorem hasDerivAt_sineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.sin (a y + t * b y) ∂μ)
      (∫ y, w y * b y * Real.cos (a y + x * b y) ∂μ) x :=
  hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_sin
    Real.measurable_cos Real.abs_sin_le_one Real.abs_cos_le_one x

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! First and second directional derivatives of the actual sphere Fourier
kernel, obtained by differentiating the defining finite-measure integral. -/

open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem ae_sphere_inner_bound {n : ℕ} (v : Space n) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, |inner ℝ v ω| ≤ ‖v‖ := by
  filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
  simpa only [hω, mul_one] using abs_real_inner_le_norm v ω

theorem integrable_sphere_inner {n : ℕ} (v : Space n) :
    Integrable (fun ω => inner ℝ v ω) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) ‖v‖).mono' (by fun_prop)
  exact ae_sphere_inner_bound v

def sphereCosineLineDeriv {n : ℕ} (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) * Real.sin (inner ℝ (x + t • v) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n

def sphereCosineLineSecond {n : ℕ} (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ (x + t • v) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n

theorem hasDerivAt_sphereCosineLine {n : ℕ} (x v : Space n) (t : ℝ) :
    HasDerivAt (fun s => sphereCosineKernel (x + s • v)) (sphereCosineLineDeriv x v t) t := by
  have H := hasDerivAt_cosineIntegral
    (w := fun _ : Space n => (1 : ℝ))
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (integrable_const _) (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  simpa only [sphereCosineKernel, sphereCosineLineDeriv, one_mul, neg_mul,
    inner_add_left, real_inner_smul_left] using H

theorem hasDerivAt_sphereCosineLineDeriv {n : ℕ} (x v : Space n) (t : ℝ) :
    HasDerivAt (sphereCosineLineDeriv x v) (sphereCosineLineSecond x v t) t := by
  have H := hasDerivAt_sineIntegral (integrable_sphere_inner v).neg
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  refine (H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [sphereCosineLineDeriv, inner_add_left, real_inner_smul_left, Pi.neg_apply]
  · apply integral_congr_ae
    filter_upwards [] with ω
    simp only [inner_add_left, real_inner_smul_left, Pi.neg_apply]
    ring

theorem hasDerivAt_axisSphereCosineKernel {n : ℕ} (v : Space n) (t : ℝ) :
    HasDerivAt (axisSphereCosineKernel v) (sphereCosineLineDeriv 0 v t) t := by
  change HasDerivAt (fun s => sphereCosineKernel (s • v)) _ t
  simpa only [zero_add] using hasDerivAt_sphereCosineLine 0 v t

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
/-! The transverse second derivative of a radial profile, computed along
an ordinary real-variable curve rather than through polar coordinates. -/

open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

def radialTransverseCurve (r t : ℝ) : ℝ := Real.sqrt (r ^ 2 + t ^ 2)

theorem radialTransverseCurve_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < radialTransverseCurve r t := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])

theorem radialTransverseCurve_zero {r : ℝ} (hr : 0 < r) :
    radialTransverseCurve r 0 = r := by
  simp only [radialTransverseCurve, sq, zero_mul, add_zero, Real.sqrt_mul_self hr.le]

theorem hasDerivAt_radialTransverseCurve {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (radialTransverseCurve r) (t / radialTransverseCurve r t) t := by
  have H := (((hasDerivAt_id t).pow 2).const_add (r ^ 2)).sqrt
    (by nlinarith [sq_nonneg t] : r ^ 2 + t ^ 2 ≠ 0)
  unfold radialTransverseCurve
  refine H.congr_deriv (Eq.symm ?_)
  · change t / Real.sqrt (r ^ 2 + t ^ 2) =
      (2 : ℝ) * t ^ (2 - 1 : ℕ) * 1 / (2 * Real.sqrt (r ^ 2 + t ^ 2))
    norm_num
    ring

theorem hasDerivAt_radialTransverseSlope {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t / radialTransverseCurve r t) (1 / r) 0 := by
  have H := (hasDerivAt_id (0 : ℝ)).div (hasDerivAt_radialTransverseCurve hr 0)
    (radialTransverseCurve_pos hr 0).ne'
  change HasDerivAt (fun t => t / radialTransverseCurve r t)
    ((1 * radialTransverseCurve r 0 - 0 * (0 / radialTransverseCurve r 0)) /
      radialTransverseCurve r 0 ^ 2) 0 at H
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  rw [radialTransverseCurve_zero hr]
  field_simp
  ; ring

theorem hasDerivAt_radialTransverseSecond {r h : ℝ} {g : ℝ → ℝ}
    (hr : 0 < r) (hg : HasDerivAt g h r) :
    HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
      (g r / r) 0 := by
  have hq : HasDerivAt (radialTransverseCurve r) 0 0 := by
    simpa only [zero_div] using hasDerivAt_radialTransverseCurve hr 0
  have hgq : HasDerivAt (fun t => g (radialTransverseCurve r t)) 0 0 := by
    have hg' : HasDerivAt g h (radialTransverseCurve r 0) := by
      simpa only [radialTransverseCurve_zero hr] using hg
    have H := hg'.comp 0 hq
    simpa only [radialTransverseCurve_zero hr, mul_zero, Function.comp_def] using H
  have H := hgq.mul (hasDerivAt_radialTransverseSlope hr)
  change HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
    (0 * (0 / radialTransverseCurve r 0) + g (radialTransverseCurve r 0) * (1 / r)) 0 at H
  simpa only [zero_mul, add_zero, zero_div, radialTransverseCurve_zero hr,
    zero_add, mul_one_div] using H

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Transverse second derivatives of the sphere Fourier kernel. -/

open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem norm_orthogonal_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) (r t : ℝ) :
    ‖r • v + t • w‖ = radialTransverseCurve r t := by
  have H : ‖r • v + t • w‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv, hw, mul_one,
      real_inner_smul_left, real_inner_smul_right, hvw, mul_zero, add_zero,
      sq_abs]
  calc
    _ = Real.sqrt (‖r • v + t • w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = radialTransverseCurve r t := congrArg Real.sqrt H

theorem sphereCosine_transverse_deriv {n : ℕ} {v w : Space n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sphereCosineLineDeriv (r • v) w t =
      sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t) := by
  have H := (hasDerivAt_axisSphereCosineKernel v (radialTransverseCurve r t)).comp t
    (hasDerivAt_radialTransverseCurve hr t)
  have Heq : (fun s => sphereCosineKernel (r • v + s • w)) =
      (fun s => axisSphereCosineKernel v (radialTransverseCurve r s)) := by
    funext s
    rw [sphereCosineKernel_radial hv, norm_orthogonal_line hv hw hvw]
  apply (hasDerivAt_sphereCosineLine (r • v) w t).unique
  rw [Heq]
  exact H

theorem sphereCosine_transverse_second {n : ℕ} {v w : Space n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond (r • v) w 0 = sphereCosineLineDeriv 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr
    (hasDerivAt_sphereCosineLineDeriv 0 v r)
  apply (hasDerivAt_sphereCosineLineDeriv (r • v) w 0).unique
  have Heq : sphereCosineLineDeriv (r • v) w =
      (fun t => sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact sphereCosine_transverse_deriv hv hw hvw hr t
  rw [Heq]
  exact H

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The Bessel equation for the exact Fourier transform of surface measure. -/

open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem integrable_sphereCosine_second {n : ℕ} (x v : Space n) :
    Integrable (fun ω => -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ x ω))
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (‖v‖ ^ 2)).mono'
    (by fun_prop)
  filter_upwards [ae_sphere_inner_bound v] with ω hω
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
  calc
    _ ≤ ‖v‖ ^ 2 * 1 := mul_le_mul (by gcongr) (Real.abs_cos_le_one _)
      (abs_nonneg _) (sq_nonneg _)
    _ = _ := mul_one _

theorem sum_sphereCosineLineSecond {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (x : Space n) :
    ∑ j, sphereCosineLineSecond x (b j) 0 = -sphereCosineKernel x := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero]
  rw [← MeasureTheory.integral_finsetSum _ (fun j _ => integrable_sphereCosine_second x (b j))]
  calc
    _ = ∫ ω, -Real.cos (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply integral_congr_ae
      filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, b.sum_sq_inner_right, hω]
      ring
    _ = -sphereCosineKernel x := integral_neg _

theorem sphereCosineLineSecond_axis {n : ℕ} (v : Space n) (r : ℝ) :
    sphereCosineLineSecond (r • v) v 0 = sphereCosineLineSecond 0 v r := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero, zero_add]

theorem sphereCosine_bessel_equation {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond 0 (b i) r =
      -((n : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r := by
  have H := sum_sphereCosineLineSecond b (r • b i)
  have heq (j : Fin n) : sphereCosineLineSecond (r • b i) (b j) 0 =
      sphereCosineLineDeriv 0 (b i) r / r +
        if j = i then sphereCosineLineSecond 0 (b i) r -
          sphereCosineLineDeriv 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      rw [sphereCosineLineSecond_axis, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hji, add_zero]
      exact sphereCosine_transverse_second (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true] at H
  change _ = -axisSphereCosineKernel (b i) r at H
  linear_combination H

theorem hasDerivAt_sphereCosine_bessel {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sphereCosineLineDeriv 0 (b i))
      (-((n : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r) r := by
  rw [← sphereCosine_bessel_equation b i hr]
  exact hasDerivAt_sphereCosineLineDeriv 0 (b i) r

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
/-! Energy and scattering coordinates for the inverse-square perturbation of
the harmonic oscillator arising from radial Fourier kernels. -/

open Set Filter
open scoped Topology

noncomputable section
namespace OAI.Analysis.Fourier.Radial

def oscillatorEnergy (u v : ℝ → ℝ) (t : ℝ) : ℝ := u t ^ 2 + v t ^ 2

def outgoingCosine (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * Real.cos t - v t * Real.sin t

def outgoingSine (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * Real.sin t + v t * Real.cos t

theorem hasDerivAt_oscillatorEnergy {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (oscillatorEnergy u v) (2 * κ / t ^ 2 * u t * v t) t := by
  unfold oscillatorEnergy
  convert (hu.pow 2).add (hv.pow 2) using 1 <;> first | rfl | ring

theorem oscillatorEnergy_deriv_bound (κ t U V : ℝ) :
    |2 * κ / t ^ 2 * U * V| ≤ |κ| / t ^ 2 * (U ^ 2 + V ^ 2) := by
  have h : |2 * U * V| ≤ U ^ 2 + V ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (U - V), sq_nonneg (U + V)]
  calc
    _ = |κ| / t ^ 2 * |2 * U * V| := by
      rw [show 2 * κ / t ^ 2 * U * V = (κ / t ^ 2) * (2 * U * V) by ring,
        abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem hasDerivAt_outgoingCosine {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (outgoingCosine u v) (-κ / t ^ 2 * u t * Real.sin t) t := by
  unfold outgoingCosine
  convert (hu.mul (Real.hasDerivAt_cos t)).sub (hv.mul (Real.hasDerivAt_sin t)) using 1 <;> first | rfl | ring

theorem hasDerivAt_outgoingSine {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (outgoingSine u v) (κ / t ^ 2 * u t * Real.cos t) t := by
  unfold outgoingSine
  convert (hu.mul (Real.hasDerivAt_sin t)).add (hv.mul (Real.hasDerivAt_cos t)) using 1 <;> first | rfl | ring

theorem outgoing_energy (u v : ℝ → ℝ) (t : ℝ) :
    outgoingCosine u v t ^ 2 + outgoingSine u v t ^ 2 = oscillatorEnergy u v t := by
  have h := Real.sin_sq_add_cos_sq t
  dsimp [outgoingCosine, outgoingSine, oscillatorEnergy]
  nlinarith [sq_nonneg (u t), sq_nonneg (v t)]

theorem outgoing_reconstruct (u v : ℝ → ℝ) (t : ℝ) :
    u t = outgoingCosine u v t * Real.cos t + outgoingSine u v t * Real.sin t ∧
    v t = -outgoingCosine u v t * Real.sin t + outgoingSine u v t * Real.cos t := by
  have h := Real.sin_sq_add_cos_sq t
  have hU := congrArg (fun z => u t * z) h
  have hV := congrArg (fun z => v t * z) h
  dsimp [outgoingCosine, outgoingSine]
  constructor <;> nlinarith [hU, hV]

theorem hasDerivAt_exp_inv_mul {F : ℝ → ℝ} {d t : ℝ}
    (hF : HasDerivAt F d t) (ht : t ≠ 0) (c : ℝ) :
    HasDerivAt (fun r => Real.exp (c / r) * F r)
      (Real.exp (c / t) * (d - c / t ^ 2 * F t)) t := by
  have hq := (hasDerivAt_const t c).div (hasDerivAt_id t) ht
  change HasDerivAt (fun r : ℝ => c / r) ((0 * t - c * 1) / t ^ 2) t at hq
  have H := hq.exp.mul hF
  change HasDerivAt (fun r => Real.exp (c / r) * F r)
    ((Real.exp (c / t) * ((0 * t - c * 1) / t ^ 2)) * F t + Real.exp (c / t) * d) t at H
  convert H using 1 <;> first | rfl | ring

theorem inverseSquare_energy_bounds {F d : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ t, 1 ≤ t → HasDerivAt F (d t) t)
    (hpos : ∀ t, 1 ≤ t → 0 ≤ F t)
    (hd : ∀ t, 1 ≤ t → |d t| ≤ c / t ^ 2 * F t) :
    ∀ r, 1 ≤ r → Real.exp (-c) * F 1 ≤ F r ∧ F r ≤ Real.exp c * F 1 := by
  let P := fun r => Real.exp (c / r) * F r
  let Q := fun r => Real.exp (-c / r) * F r
  have hP (r : ℝ) (hr : 1 ≤ r) :=
    hasDerivAt_exp_inv_mul (hF r hr) (by linarith : r ≠ 0) c
  have hQ (r : ℝ) (hr : 1 ≤ r) :=
    hasDerivAt_exp_inv_mul (hF r hr) (by linarith : r ≠ 0) (-c)
  have hpm : AntitoneOn P (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun r hr => (hP r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (hP r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hP r hr.le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((le_abs_self _).trans (hd r hr.le)))
  have hqm : MonotoneOn Q (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun r hr => (hQ r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (hQ r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hQ r hr.le).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have H := (neg_le_abs (d r)).trans (hd r hr.le)
      simp only [neg_div, neg_mul, sub_neg_eq_add]
      linarith
  intro r hr
  have hrp : 0 < r := by linarith
  have HP : P r ≤ Real.exp c * F 1 := by simpa [P] using hpm (by simp) hr hr
  have HQ : Real.exp (-c) * F 1 ≤ Q r := by simpa [Q] using hqm (by simp) hr hr
  constructor
  · apply HQ.trans
    have he : Real.exp (-c / r) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hrp.le)
    dsimp [Q]
    nlinarith [hpos r hr]
  · apply le_trans _ HP
    have he : 1 ≤ Real.exp (c / r) := Real.one_le_exp_iff.mpr (div_nonneg hc hrp.le)
    dsimp [P]
    nlinarith [hpos r hr]

theorem oscillatorEnergy_bounds {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    ∀ r, 1 ≤ r →
      Real.exp (-|κ|) * oscillatorEnergy u v 1 ≤ oscillatorEnergy u v r ∧
      oscillatorEnergy u v r ≤ Real.exp |κ| * oscillatorEnergy u v 1 := by
  apply inverseSquare_energy_bounds (abs_nonneg κ)
  · intro t ht
    exact hasDerivAt_oscillatorEnergy (hu t ht) (hv t ht)
  · intro t ht
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro t ht
    exact oscillatorEnergy_deriv_bound κ t (u t) (v t)

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
/-! Integrable inverse-square derivatives give a limit with an explicit
inverse-radius remainder. -/

open _root_.MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem integrable_inverseSquare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C / t ^ 2) (Ioi r) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hr).const_mul C
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hr.trans ht
  rw [Real.rpow_neg ht0.le, Real.rpow_two]
  rfl

theorem integral_inverseSquare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    (∫ t in Ioi r, C / t ^ 2) = C / r := by
  have hd : ∀ t ∈ Ici r, HasDerivAt (fun s : ℝ => -C / s) (C / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hr.trans_le ht).ne'
    have H := (hasDerivAt_const t (-C)).div (hasDerivAt_id t) ht0
    change HasDerivAt (fun s : ℝ => -C / s) ((0 * t - -C * 1) / t ^ 2) t at H
    convert H using 1 <;> first | rfl | ring
  have ht : Tendsto (fun t : ℝ => -C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_inverseSquare hr C) ht
  simpa only [zero_sub, neg_div, neg_neg] using H

theorem inverseSquare_derivative_limit {F d : ℝ → ℝ} {C : ℝ}
    (_ : 0 ≤ C) (hdc : ContinuousOn d (Ici 1))
    (hd : ∀ t, 1 ≤ t → HasDerivAt F (d t) t)
    (hb : ∀ t, 1 ≤ t → |d t| ≤ C / t ^ 2) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) ∧ ∀ r, 1 ≤ r → |F r - L| ≤ C / r := by
  have hi : IntegrableOn d (Ioi 1) := by
    apply (integrable_inverseSquare (by norm_num : (0 : ℝ) < 1) C).mono'
      ((hdc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hb t ht.le
  have hlim : Tendsto F atTop (𝓝 (limUnder atTop F)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => hd t ht.le) hi
  refine ⟨limUnder atTop F, hlim, ?_⟩
  intro r hr
  have hir : IntegrableOn d (Ioi r) := hi.mono_set (Ioi_subset_Ioi hr)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t ∈ Ici r) => hd t (hr.trans ht)) hir hlim
  calc
    |F r - limUnder atTop F| = |∫ t in Ioi r, d t| := by rw [he, abs_sub_comm]
    _ ≤ ∫ t in Ioi r, |d t| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi r)) d
    _ ≤ ∫ t in Ioi r, C / t ^ 2 := by
      apply integral_mono_ae hir.abs (integrable_inverseSquare (by linarith) C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hb t (hr.trans ht.le)
    _ = C / r := integral_inverseSquare (by linarith) C

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
/-! Nonzero outgoing and incoming oscillations for the inverse-square
perturbed oscillator, including a quantitative remainder for both the
function and its first derivative. -/

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem oscillator_uniform_bound {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, 1 ≤ t → |u t| ≤ B ∧ |v t| ≤ B := by
  let M := Real.exp |κ| * oscillatorEnergy u v 1
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (by
    exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨M + 1, by linarith, ?_⟩
  intro t ht
  have H : u t ^ 2 + v t ^ 2 ≤ M := (oscillatorEnergy_bounds hu hv t ht).2
  constructor
  · nlinarith [sq_nonneg (v t), sq_nonneg M, sq_abs (u t), abs_nonneg (u t)]
  · nlinarith [sq_nonneg (u t), sq_nonneg M, sq_abs (v t), abs_nonneg (v t)]

theorem abs_inverseSquare_trig_mul_le {κ t U B h : ℝ}
    (hU : |U| ≤ B) (hh : |h| ≤ 1) :
    |κ / t ^ 2 * U * h| ≤ |κ| * B / t ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg U).trans hU
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ (|κ| / t ^ 2) * B * 1 := by gcongr
    _ = _ := by ring

theorem two_trig_errors_le {a b c s D : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ D)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) : |a * c + b * s| ≤ 2 * D := by
  have hD : 0 ≤ D := (abs_nonneg a).trans ha
  calc
    _ ≤ |a * c| + |b * s| := abs_add_le _ _
    _ = |a| * |c| + |b| * |s| := by rw [abs_mul, abs_mul]
    _ ≤ D * 1 + D * 1 := by gcongr
    _ = _ := by ring

theorem oscillator_asymptotic {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t)
    (hne : 0 < oscillatorEnergy u v 1) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |u r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |v r - (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  obtain ⟨K, hK, hbound⟩ := oscillator_uniform_bound hu hv
  let D := |κ| * K
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) hK.le
  have huc : ContinuousOn u (Ici 1) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hdiv : ContinuousOn (fun t : ℝ => κ / t ^ 2) (Ici 1) :=
    continuousOn_const.div (continuousOn_id.pow 2) (by
      intro t ht
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one ht)))
  have hca : ContinuousOn (fun t : ℝ => -κ / t ^ 2 * u t * Real.sin t) (Ici 1) := by
    have H := ((hdiv.neg).mul huc).mul Real.continuous_sin.continuousOn
    change ContinuousOn (fun t : ℝ => -(κ / t ^ 2) * u t * Real.sin t) (Ici 1) at H
    simpa only [neg_div] using H
  have hcb : ContinuousOn (fun t : ℝ => κ / t ^ 2 * u t * Real.cos t) (Ici 1) :=
    (hdiv.mul huc).mul Real.continuous_cos.continuousOn
  obtain ⟨A, hA, hAe⟩ := inverseSquare_derivative_limit hD hca
    (fun t ht => hasDerivAt_outgoingCosine (hu t ht) (hv t ht)) (by
      intro t ht
      simpa only [abs_neg] using abs_inverseSquare_trig_mul_le (κ := -κ)
        (hbound t ht).1 (Real.abs_sin_le_one t))
  obtain ⟨B, hB, hBe⟩ := inverseSquare_derivative_limit hD hcb
    (fun t ht => hasDerivAt_outgoingSine (hu t ht) (hv t ht)) (by
      intro t ht
      exact abs_inverseSquare_trig_mul_le (hbound t ht).1 (Real.abs_cos_le_one t))
  have hn : Real.exp (-|κ|) * oscillatorEnergy u v 1 ≤ A ^ 2 + B ^ 2 := by
    apply ge_of_tendsto ((hA.pow 2).add (hB.pow 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [outgoing_energy]
    exact (oscillatorEnergy_bounds hu hv t ht).1
  refine ⟨A, B, 2 * D, by positivity, (mul_pos (Real.exp_pos _) hne).trans_le hn, ?_⟩
  intro r hr
  obtain ⟨hur, hvr⟩ := outgoing_reconstruct u v r
  constructor
  · have he : u r - (A * Real.cos r + B * Real.sin r) =
        (outgoingCosine u v r - A) * Real.cos r + (outgoingSine u v r - B) * Real.sin r := by
      rw [hur]
      ring
    rw [he]
    simpa only [mul_div_assoc] using two_trig_errors_le (hAe r hr) (hBe r hr)
      (Real.abs_cos_le_one r) (Real.abs_sin_le_one r)
  · have he : v r - (-A * Real.sin r + B * Real.cos r) =
        (outgoingCosine u v r - A) * (-Real.sin r) + (outgoingSine u v r - B) * Real.cos r := by
      rw [hvr]
      ring
    rw [he]
    simpa only [mul_div_assoc] using two_trig_errors_le (hAe r hr) (hBe r hr)
      (by simpa only [abs_neg] using Real.abs_sin_le_one r) (Real.abs_cos_le_one r)

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
/-! Conversion of the radial Bessel equation into an inverse-square
perturbation of the harmonic oscillator. -/

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

def besselNormalize (m : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := t ^ m * f t

def besselNormalizeDeriv (m : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ m * g t + m * t ^ (m - 1) * f t

theorem hasDerivAt_besselNormalize {m t : ℝ} {f g : ℝ → ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (g t) t) :
    HasDerivAt (besselNormalize m f) (besselNormalizeDeriv m f g t) t := by
  have hp : HasDerivAt (fun r : ℝ => r ^ m) (m * t ^ (m - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := m) (Or.inl ht.ne')
  unfold besselNormalize besselNormalizeDeriv
  convert hp.mul hf using 1 <;> first | rfl | ring

theorem hasDerivAt_besselNormalizeDeriv {m t : ℝ} {f g : ℝ → ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (g t) t)
    (hg : HasDerivAt g (-2 * m / t * g t - f t) t) :
    HasDerivAt (besselNormalizeDeriv m f g)
      ((m * (m - 1) / t ^ 2 - 1) * besselNormalize m f t) t := by
  have hp (a : ℝ) : HasDerivAt (fun r : ℝ => r ^ a) (a * t ^ (a - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := a) (Or.inl ht.ne')
  have H := ((hp m).mul hg).add (((hp (m - 1)).mul hf).const_mul m)
  have h1 : t ^ (m - 1) = t ^ m / t := by rw [Real.rpow_sub ht, Real.rpow_one]
  have h2 : t ^ (m - 1 - 1) = t ^ m / t ^ 2 := by
    rw [show m - 1 - 1 = m - 2 by ring, Real.rpow_sub ht, Real.rpow_two]
  unfold besselNormalize besselNormalizeDeriv
  refine (H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · rw [h1, h2]
    field_simp
    ; ring

theorem bessel_normalized_asymptotic {m : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t, 1 ≤ t → HasDerivAt f (g t) t)
    (hg : ∀ t, 1 ≤ t → HasDerivAt g (-2 * m / t * g t - f t) t)
    (hne : f 1 ≠ 0 ∨ g 1 ≠ 0) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ m * f r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ m * g r + m * r ^ (m - 1) * f r -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply oscillator_asymptotic
    (fun t ht => hasDerivAt_besselNormalize (by linarith) (hf t ht))
    (fun t ht => hasDerivAt_besselNormalizeDeriv (by linarith) (hf t ht) (hg t ht))
  simp only [oscillatorEnergy, besselNormalize, besselNormalizeDeriv, Real.one_rpow, one_mul]
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · by_cases h0 : f 1 = 0
    · simp only [h0, mul_zero, add_zero, zero_pow two_ne_zero, zero_add]
      exact sq_pos_of_ne_zero h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

def packetCap {n : ℕ} (δ : ℝ) (v : Space n) : Set (Space n) :=
  {ω | ‖ω‖ = 1 ∧ ‖ω - v‖ ≤ δ / 32}

theorem measurableSet_packetCap {n : ℕ} (δ : ℝ) (v : Space n) :
    MeasurableSet (packetCap δ v) := by
  have hc : Continuous (fun ω : Space n ↦ ‖ω - v‖) := by fun_prop
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise

noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Polar normalization of the exact packet caps used in the restriction argument. -/
theorem sphereMeasure_packetCap {n : ℕ} (δ : ℝ) (v : Space n) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) =
      (n : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have himage : (Subtype.val : sphere (0 : Space n) 1 → Space n) ''
      ((Subtype.val : sphere (0 : Space n) 1 → Space n) ⁻¹' OAI.MeasureTheory.Kakeya.packetCap δ v) =
      OAI.MeasureTheory.Kakeya.packetCap δ v := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      simpa only [mem_sphere, dist_zero_right] using hx.1
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe (OAI.MeasureTheory.Kakeya.measurableSet_packetCap δ v),
    Measure.toSphere_apply' _ ((OAI.MeasureTheory.Kakeya.measurableSet_packetCap δ v).preimage measurable_subtype_coe),
    himage]
  simp [Space]

/-- A quantitative normalization estimate, avoiding differentiability of the norm. -/
theorem norm_normalize_sub_unit_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} (hx : x ≠ 0) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    r * ‖‖x‖⁻¹ • x - v‖ ≤ 2 * ‖x - r • v‖ := by
  let u : E := ‖x‖⁻¹ • x
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hxnorm]
  have hux : ‖x‖ • u = x := by simp [u, smul_smul, hxnorm]
  have hid : r • (u - v) = (r - ‖x‖) • u + (x - r • v) := by
    rw [sub_smul, hux, smul_sub]
    abel
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hrev : |r - ‖x‖| ≤ ‖x - r • v‖ := by
    simpa only [hnormrv, norm_sub_rev] using abs_norm_sub_norm_le (r • v) x
  calc
    r * ‖‖x‖⁻¹ • x - v‖ = ‖r • (u - v)‖ := by simp [norm_smul, abs_of_pos hr, u]
    _ = ‖(r - ‖x‖) • u + (x - r • v)‖ := by rw [hid]
    _ ≤ ‖(r - ‖x‖) • u‖ + ‖x - r • v‖ := norm_add_le _ _
    _ = |r - ‖x‖| + ‖x - r • v‖ := by simp [norm_smul, hu]
    _ ≤ 2 * ‖x - r • v‖ := by linarith

/-- Uniform small balls along the middle half of a ray lie in the cap cone. -/
theorem ball_subset_packetCap_cone {n : ℕ} {δ r : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    (hrlo : 1 / 2 ≤ r) (hrhi : r ≤ 3 / 4) :
    ball (r • v) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v := by
  intro x hx
  have hdist : ‖x - r • v‖ < δ / 512 := hx
  have hr : 0 < r := by linarith
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hx0 : x ≠ 0 := by
    intro hx0
    simp only [hx0, zero_sub, norm_neg, hnormrv] at hdist
    linarith
  have hx1 : ‖x‖ < 1 := by
    have ht := norm_add_le (x - r • v) (r • v)
    rw [sub_add_cancel, hnormrv] at ht
    linarith
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hx0]
  have hcap : ‖‖x‖⁻¹ • x - v‖ ≤ δ / 32 := by
    have ht := norm_normalize_sub_unit_mul hx0 hv hr
    have hn := norm_nonneg (‖x‖⁻¹ • x - v)
    nlinarith
  refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hx1⟩, ‖x‖⁻¹ • x, ⟨hunit, hcap⟩, ?_⟩
  simp [smul_smul, norm_ne_zero_iff.mpr hx0]

def capPackingCenter {n : ℕ} (δ : ℝ) (v : Space n) (j : ℕ) : Space n :=
  (1 / 2 + (j : ℝ) * δ / 4) • v

theorem capPacking_count_lower {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    1 / (2 * δ) ≤ (⌊1 / δ⌋₊ : ℝ) := by
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have hfloor : 1 ≤ ⌊1 / δ⌋₊ := Nat.le_floor (by simpa using hge)
  have hfloor' : (1 : ℝ) ≤ (⌊1 / δ⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlt := Nat.lt_floor_add_one (1 / δ)
  have heq : 1 / (2 * δ) = (1 / δ) / 2 := by ring
  rw [heq]
  linarith

theorem capPacking_ball_subset {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    {j : ℕ} (hj : j < ⌊1 / δ⌋₊) :
    ball (capPackingCenter δ v j) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v := by
  have hjle : (j : ℝ) ≤ 1 / δ :=
    (Nat.cast_le.mpr hj.le).trans (Nat.floor_le (by positivity))
  have hjmul : (j : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ).mp hjle
  apply ball_subset_packetCap_cone hδ hδone hv
  · have hnonneg : 0 ≤ (j : ℝ) * δ / 4 := by positivity
    linarith
  · linarith

theorem capPacking_balls_disjoint {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (ball (capPackingCenter δ v i) (δ / 512))
      (ball (capPackingCenter δ v j) (δ / 512)) := by
  have hdiff : 1 ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (i : ℝ) < j := by exact_mod_cast h
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (j : ℝ) < i := by exact_mod_cast h
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith
  have hsep : δ / 4 ≤ dist (capPackingCenter δ v i) (capPackingCenter δ v j) := by
    rw [capPackingCenter, capPackingCenter, dist_eq_norm, ← sub_smul, norm_smul, hv,
      mul_one, Real.norm_eq_abs]
    have heq : (1 / 2 + (i : ℝ) * δ / 4) - (1 / 2 + (j : ℝ) * δ / 4) =
        ((i : ℝ) - j) * (δ / 4) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
    nlinarith
  apply Metric.ball_disjoint_ball
  linarith

/-- The cone contains order δ⁻¹ disjoint balls of radius δ/512. -/
theorem capPacking_measure_le {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (∑ j ∈ Finset.range ⌊1 / δ⌋₊,
      volume (ball (capPackingCenter δ v j) (δ / 512))) ≤
      volume (Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ capPacking_balls_disjoint hδ hv hij)
    (fun _ _ ↦ measurableSet_ball)]
  apply measure_mono
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
  exact capPacking_ball_subset hδ hδone hv (Finset.mem_range.mp hj) hx

theorem packetCap_measure_lower_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ≥0∞) * (⌊1 / δ⌋₊ : ℝ≥0∞) * ENNReal.ofReal ((δ / 512) ^ n) *
      volume (ball (0 : Space n) 1) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  rw [sphereMeasure_packetCap]
  have h := capPacking_measure_le hδ hδone hv
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < δ / 512 by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [Space, nsmul_eq_mul, mul_assoc] using hm

theorem packetCap_real_lower_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have h := ENNReal.toReal_mono (measure_ne_top (OAI.Analysis.Fourier.Restriction.sphereMeasure n) _)
    (packetCap_measure_lower_floor hδ hδone hv)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ (δ / 512) ^ n by positivity), Measure.real] using h

/-- Sharp power δ^(n-1), with an explicit positive dimensional coefficient. -/
theorem packetCap_real_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) ≤
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have hfloor := capPacking_count_lower hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) * volume.real (ball (0 : Space n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) =
      ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) := by
    rw [div_pow, hp]
    field_simp
  rw [heq] at hmono
  exact hmono.trans (packetCap_real_lower_floor hδ hδone hv)

theorem packetCap_lower_coefficient_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
      measure_ball_lt_top.ne
  positivity

/-- The cone of a cap is covered by order δ⁻¹ balls of radius 2δ. -/
theorem packetCap_cone_subset_cover {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v ⊆
      ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1), ball (((j : ℝ) * δ) • v) (2 * δ) := by
  rintro x ⟨r, hr, ω, hω, rfl⟩
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right hr.2.le hδ.le)
  have hjlo : (j : ℝ) * δ ≤ r := by
    exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr.1.le hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have ht := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  apply mem_iUnion₂.mpr
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hid : r • ω - ((j : ℝ) * δ) • v =
      r • (ω - v) + (r - (j : ℝ) * δ) • v := by
    rw [smul_sub, sub_smul]
    abel
  rw [hid]
  have hnorm : ‖r • (ω - v)‖ ≤ δ / 32 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    calc r * ‖ω - v‖ ≤ 1 * (δ / 32) := mul_le_mul hr.2.le hω.2 (norm_nonneg _) (by norm_num)
         _ = δ / 32 := one_mul _
  have hnorm' : ‖(r - (j : ℝ) * δ) • v‖ < δ := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hjlo)]
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem capCover_count_upper {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (⌊1 / δ⌋₊ + 1 : ℝ) ≤ 2 / δ := by
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 1 / δ)
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have heq : 2 / δ = 2 * (1 / δ) := by ring
  rw [heq]
  linarith

theorem packetCap_measure_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      (n : ℝ≥0∞) * ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
        volume (ball (0 : Space n) 1) := by
  rw [sphereMeasure_packetCap]
  have h := (measure_mono (packetCap_cone_subset_cover hδ hv)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (Space n))) _ _)
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [Space, nsmul_eq_mul, mul_assoc] using hm

theorem packetCap_real_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
        volume.real (ball (0 : Space n) 1) := by
  have h := packetCap_measure_upper_floor hδ hv
  have hfin : (n : ℝ≥0∞) * ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : Space n) 1) ≠ ⊤ := by
    finiteness
  have ht := ENNReal.toReal_mono hfin h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using ht

theorem packetCap_real_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      ((n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
  have hfloor := capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤
      (n : ℝ) * (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) =
      ((n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (packetCap_real_upper_floor hδ hv).trans (hmono.trans_eq heq)

/-- Uniform two-sided surface-measure bounds for the exact wave-packet cap. -/
theorem packetCap_real_comparable {n : ℕ} (hn : 1 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (δ : ℝ) (v : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      c * δ ^ (n - 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ∧
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤ C * δ ^ (n - 1) := by
  refine ⟨(n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n),
    (n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1),
    packetCap_lower_coefficient_pos hn, ?_, ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
        measure_ball_lt_top.ne
    positivity
  · intro δ v hδ hδone hv
    exact ⟨packetCap_real_lower hn hδ hδone hv, packetCap_real_upper hn hδ hδone hv⟩

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Metric
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal NNReal Pointwise

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

theorem criticalExponent_gt_two {n : ℕ} (hn : 2 ≤ n) : 2 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
  linarith

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.MeasureTheory.Kakeya

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace OAI.MeasureTheory.Kakeya

theorem sphereMeasure_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ := by
  let v : Space n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hcap := OAI.Analysis.Fourier.Restriction.packetCap_real_lower hn (δ := 1) zero_lt_one le_rfl hv
  simp only [one_pow, mul_one] at hcap
  have hreal : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap 1 v) :=
    (OAI.Analysis.Fourier.Restriction.packetCap_lower_coefficient_pos hn).trans_le hcap
  have hpos : 0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap 1 v) := (ENNReal.toReal_pos_iff.mp hreal).1
  exact hpos.trans_le (measure_mono (Set.subset_univ _))

end OAI.MeasureTheory.Kakeya
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Nonzero leading oscillations of the actual sphere Fourier kernel. -/

open _root_.MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem axisSphereCosineKernel_one_pos {n : ℕ} (hn : 1 ≤ n)
    {v : Space n} (hv : ‖v‖ = 1) : 0 < axisSphereCosineKernel v 1 := by
  have hm : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ := by
    exact ENNReal.toReal_pos (OAI.MeasureTheory.Kakeya.sphereMeasure_univ_pos hn).ne'
      (measure_ne_top _ _)
  have hb : ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n,
      (1 / 2 : ℝ) ≤ Real.cos (inner ℝ v ω) := by
    filter_upwards [ae_sphere_inner_bound v] with ω hω
    rw [hv] at hω
    have hsq : (inner ℝ v ω) ^ 2 ≤ 1 := by
      have := sq_le_sq₀ (abs_nonneg (inner ℝ v ω)) zero_le_one |>.mpr hω
      simpa only [sq_abs, one_pow] using this
    linarith [Real.one_sub_sq_div_two_le_cos (x := inner ℝ v ω)]
  have H := integral_mono_ae (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (1 / 2 : ℝ)) (integrable_sphere_cosine v) hb
  have hl : (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ / 2 ≤ sphereCosineKernel v := by
    simpa only [sphereCosineKernel, integral_const, smul_eq_mul, div_eq_mul_inv, one_mul] using H
  simpa only [axisSphereCosineKernel, one_smul] using (half_pos hm).trans_le hl

theorem sphereCosine_axis_asymptotic {n : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ (((n : ℝ) - 1) / 2) * axisSphereCosineKernel (b i) r -
        (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ (((n : ℝ) - 1) / 2) * sphereCosineLineDeriv 0 (b i) r +
        (((n : ℝ) - 1) / 2) * r ^ (((n : ℝ) - 1) / 2 - 1) *
          axisSphereCosineKernel (b i) r -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply bessel_normalized_asymptotic
    (fun t _ => hasDerivAt_axisSphereCosineKernel (b i) t)
  · intro t ht
    convert hasDerivAt_sphereCosine_bessel b i (by linarith : 0 < t) using 1
    all_goals try with_reducible_and_instances rfl
    ring
  · exact Or.inl (axisSphereCosineKernel_one_pos hn (b.norm_eq_one i)).ne'

theorem sphereCosine_radial_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      |‖x‖ ^ (((n : ℝ) - 1) / 2) * sphereCosineKernel x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨A, B, C, hC, hAB, h⟩ := sphereCosine_axis_asymptotic hn b i
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [sphereCosineKernel_radial (b.norm_eq_one i)]
  exact (h ‖x‖ hx).1

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The surface-measure Fourier integral is real, by antipodal symmetry. -/

open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem integral_sphere_sine_eq_zero {n : ℕ} (x : Space n) :
    (∫ ω, Real.sin (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0 := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := LinearIsometryEquiv.neg ℝ
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.sin (inner ℝ x ω))
  have He (ω : Space n) : e ω = -ω := rfl
  simp only [He, inner_neg_right, Real.sin_neg, integral_neg] at H
  linarith

theorem sphericalExtension_one_eq_cosine {n : ℕ} (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x =
      (sphereCosineKernel x : ℂ) := by
  have hi : Integrable (fun ω : Space n => Complex.exp (Complex.I *
      (inner ℝ x ω : ℂ))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ)).mono'
      (by fun_prop)
    filter_upwards [] with ω
    simp [Complex.norm_exp]
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, mul_one]
  apply Complex.ext
  · change RCLike.re (∫ ω : Space n, Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = sphereCosineKernel x
    rw [← integral_re hi]
    change (∫ ω : Space n, (Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ))).re ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = sphereCosineKernel x
    simp only [Complex.exp_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Real.exp_zero,
      Complex.mul_im, zero_add, sphereCosineKernel]
  · change RCLike.im (∫ ω : Space n, Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
    rw [← integral_im hi]
    change (∫ ω : Space n, (Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ))).im ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
    simpa [Complex.exp_im] using integral_sphere_sine_eq_zero x

theorem abs_sphereCosineKernel_le_mass {n : ℕ} (x : Space n) :
    |sphereCosineKernel x| ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ := by
  have H := OAI.Analysis.Fourier.Restriction.norm_sphericalExtension_le (fun _ : Space n => (1 : ℂ)) x
  rw [sphericalExtension_one_eq_cosine] at H
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_one, integral_const,
    smul_eq_mul, mul_one] using H

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
/-! Elementary conversion of normalized radial asymptotics to global decay. -/

noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem abs_cos_sin_combination_le (A B r : ℝ) :
    |A * Real.cos r + B * Real.sin r| ≤ |A| + |B| := by
  calc
    _ ≤ |A * Real.cos r| + |B * Real.sin r| := abs_add_le _ _
    _ = |A| * |Real.cos r| + |B| * |Real.sin r| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := by
      gcongr
      · exact Real.abs_cos_le_one r
      · exact Real.abs_sin_le_one r
    _ = _ := by ring

theorem normalized_asymptotic_bound {r m F A B C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (h : |r ^ m * F - (A * Real.cos r + B * Real.sin r)| ≤ C / r) :
    |r ^ m * F| ≤ C + |A| + |B| := by
  have hCr : C / r ≤ C := (div_le_self hC hr)
  calc
    _ = |(r ^ m * F - (A * Real.cos r + B * Real.sin r)) +
        (A * Real.cos r + B * Real.sin r)| := by congr 1; ring
    _ ≤ |r ^ m * F - (A * Real.cos r + B * Real.sin r)| +
        |A * Real.cos r + B * Real.sin r| := abs_add_le _ _
    _ ≤ C + (|A| + |B|) := add_le_add (h.trans hCr) (abs_cos_sin_combination_le A B r)
    _ = _ := by ring

theorem decay_from_normalized_bound {m M D : ℝ} (hm : 0 ≤ m)
    (hM : 0 ≤ M) (hD : 0 ≤ D) {r F : ℝ} (hr : 0 ≤ r)
    (hsmall : |F| ≤ M) (hlarge : 1 ≤ r → |r ^ m * F| ≤ D) :
    |F| ≤ ((M + D + 1) * (2 : ℝ) ^ m) * (1 + r) ^ (-m) := by
  have hp : 0 < (1 + r) ^ m := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + r), ← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  by_cases h : 1 ≤ r
  · have hrp : 0 < r := by linarith
    have hb : (1 + r) ^ m ≤ (2 : ℝ) ^ m * r ^ m := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hm
    have hn : |F| * r ^ m ≤ D := by
      simpa only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hrp m), mul_comm]
        using hlarge h
    calc
      |F| * (1 + r) ^ m ≤ |F| * ((2 : ℝ) ^ m * r ^ m) := by gcongr
      _ = (|F| * r ^ m) * (2 : ℝ) ^ m := by ring
      _ ≤ D * (2 : ℝ) ^ m := by gcongr
      _ ≤ (M + D + 1) * (2 : ℝ) ^ m := by gcongr; linarith
  · have hb : (1 + r) ^ m ≤ (2 : ℝ) ^ m :=
      Real.rpow_le_rpow (by linarith) (by linarith) hm
    calc
      |F| * (1 + r) ^ m ≤ M * (2 : ℝ) ^ m := mul_le_mul hsmall hb
        (Real.rpow_nonneg (by linarith) _) hM
      _ ≤ (M + D + 1) * (2 : ℝ) ^ m := by gcongr; linarith

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Sharp Fourier decay of the standard unit-sphere surface measure. -/

open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem sphereCosineKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      |sphereCosineKernel x| ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨A, B, D, hD, _, h⟩ := sphereCosine_radial_asymptotic hn
  let M := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ
  let K := D + |A| + |B|
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  have hm : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨(M + K + 1) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2), by positivity, ?_⟩
  intro x
  convert decay_from_normalized_bound hm hM hK (norm_nonneg x)
    (abs_sphereCosineKernel_le_mass x) (fun hx => normalized_asymptotic_bound hx hD (h x hx)) using 1
  all_goals try with_reducible_and_instances rfl
  ring_nf

/-- Sharp decay for the actual angular-normalized sphere Fourier integral. -/
theorem sphericalExtension_one_polynomial_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x‖ ≤
        C * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, h⟩ := sphereCosineKernel_polynomial_decay hn
  refine ⟨C, hC, fun x => ?_⟩
  rw [sphericalExtension_one_eq_cosine, Complex.norm_real, Real.norm_eq_abs]
  exact h x

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem norm_angularFourier_le_integral_norm {n : ℕ} (f : Space n → ℂ) (ω : Space n) :
    ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω‖ ≤ ∫ y, ‖f y‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [norm_mul, Complex.norm_exp]
  simp

theorem integrable_angularFourier_sphere {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (∫ y, ‖f y‖)).mono'
    (continuous_angularFourier hf).aestronglyMeasurable
  exact Eventually.of_forall (norm_angularFourier_le_integral_norm f)

theorem spherical_character_sub {n : ℕ} (x y ω : Space n) :
    Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((inner ℝ y ω : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (x - y) ω : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, inner_sub_left]
  congr 1
  push_cast
  ring

/-- Multiplication by a Fourier transform on the sphere is convolution
against the corresponding spatial function. -/
theorem sphericalExtension_fourier_mul {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * g ω) x =
      ∫ y, f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y) := by
  let F : Space n × Space n → ℂ := fun z ↦ f z.1 *
    (Complex.exp (Complex.I * ((inner ℝ (x - z.1) z.2 : ℝ) : ℂ)) * g z.2)
  have hi : Integrable F (volume.prod (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun z : Space n × Space n ↦
          Complex.exp (Complex.I * ((inner ℝ (x - z.1) z.2 : ℝ) : ℂ))) := by fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with z
      simp only [F, norm_mul, norm_spherical_character, one_mul, le_refl]
  calc
    _ = ∫ ω, ∫ y, F (y, ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply integral_congr_ae
      filter_upwards [] with ω
      unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp [F]
      rw [← spherical_character_sub]
      ring
    _ = ∫ y, ∫ ω, F (y, ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [F, OAI.Analysis.Fourier.Restriction.sphericalExtension, integral_const_mul]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem polynomial_decay_sub_le {n : ℕ} (x y : Space n) {a : ℝ} (ha : 0 ≤ a) :
    (1 + ‖x - y‖) ^ (-a) ≤ (1 + ‖x‖) ^ (-a) * (1 + ‖y‖) ^ a := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hxy : 0 < 1 + ‖x - y‖ := by positivity
  have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hbase : 1 + ‖x‖ ≤ (1 + ‖x - y‖) * (1 + ‖y‖) := by
    nlinarith [mul_nonneg (norm_nonneg (x - y)) (norm_nonneg y)]
  have H := Real.rpow_le_rpow hx.le hbase ha
  rw [Real.mul_rpow hxy.le hy.le] at H
  rw [Real.rpow_neg hx.le, Real.rpow_neg hxy.le]
  have hxa : 0 < (1 + ‖x‖) ^ a := Real.rpow_pos_of_pos hx a
  have hxya : 0 < (1 + ‖x - y‖) ^ a := Real.rpow_pos_of_pos hxy a
  rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ hxya hxa]
  simpa only [one_mul, mul_comm] using H

theorem sphericalExtension_fourier_mul_decay {n : ℕ} {f g : Space n → ℂ} {a C : ℝ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hfw : Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ a))
    (hdecay : ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ C * (1 + ‖x‖) ^ (-a)) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * g ω) x‖ ≤
      (C * ∫ y, ‖f y‖ * (1 + ‖y‖) ^ a) * (1 + ‖x‖) ^ (-a) := by
  rw [sphericalExtension_fourier_mul hf hg]
  have hi : Integrable (fun y ↦ f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y)) := by
    have H := hf.bdd_mul
      (((continuous_sphericalExtension hg).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ norm_sphericalExtension_le g (x - y))
    simpa only [Function.comp_apply, Pi.sub_apply, id_eq, mul_comm] using H
  calc
    _ ≤ ∫ y, ‖f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C * (1 + ‖x‖) ^ (-a)) * (‖f y‖ * (1 + ‖y‖) ^ a) := by
      apply integral_mono hi.norm (hfw.const_mul _)
      intro y
      dsimp only
      rw [norm_mul]
      calc
        _ ≤ ‖f y‖ * (C * (1 + ‖x - y‖) ^ (-a)) :=
          mul_le_mul_of_nonneg_left (hdecay (x - y)) (norm_nonneg _)
        _ ≤ ‖f y‖ * (C * ((1 + ‖x‖) ^ (-a) * (1 + ‖y‖) ^ a)) := by
          gcongr
          exact polynomial_decay_sub_le x y ha
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

theorem sphericalExtension_fourier_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ, Integrable f →
      Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) x‖ ≤
        (C * ∫ y, ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) *
          (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, hdecay⟩ := OAI.Analysis.Fourier.Radial.sphericalExtension_one_polynomial_decay hn
  refine ⟨C, hC, ?_⟩
  intro f hf hfw x
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have H := sphericalExtension_fourier_mul_decay hf (integrable_const (1 : ℂ))
    (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith) hC.le hfw (by simpa only [neg_div] using hdecay) x
  simpa only [mul_one, neg_div] using H

theorem sphericalExtension_fourier_product_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : Space n → ℂ, Integrable f → Integrable g →
      Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      Integrable (fun y ↦ ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ω) x‖ ≤
        (C * (∫ y, ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) *
          (∫ y, ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2))) *
            (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, HC⟩ := sphericalExtension_fourier_decay hn
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hfw hgw x
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ C * ∫ y, ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2) := by
    positivity
  have H := sphericalExtension_fourier_mul_decay hf (integrable_angularFourier_sphere hg)
    (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith) hpos hfw
    (by simpa only [neg_div] using HC g hg hgw) x
  convert H using 1 <;> first | (with_reducible_and_instances rfl) | (ring_nf)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem integrable_schwartz_polynomial_weight {n : ℕ} (f : SchwartzMap (Space n) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x ↦ ‖f x‖ * (1 + ‖x‖) ^ a) := by
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have H : Integrable (fun x : Space n ↦ 2 ^ k * (‖f x‖ + ‖x‖ ^ k * ‖f x‖)) :=
    (f.integrable.norm.add (f.integrable_pow_mul volume k)).const_mul _
  apply H.mono'
  · fun_prop
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 + ‖x‖) ^ a ≤ (1 + ‖x‖) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hk.le
  have hsum : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total ‖x‖ 1 with hx | hx
    · have h1 : (1 + ‖x‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      have h2 : 0 ≤ ‖x‖ ^ k := by positivity
      nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
    · have h1 : (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      rw [mul_pow] at h1
      nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
  calc
    _ ≤ ‖f x‖ * (2 ^ k * (1 + ‖x‖ ^ k)) := mul_le_mul_of_nonneg_left (hpow.trans hsum) (norm_nonneg _)
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem polynomial_weight_dilate_le {n : ℕ} (x : Space n) {R a : ℝ}
    (hR : 1 ≤ R) (ha : 0 ≤ a) :
    (1 + ‖R • x‖) ^ a ≤ R ^ a * (1 + ‖x‖) ^ a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R)]
  have H := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + R * ‖x‖)
    (show 1 + R * ‖x‖ ≤ R * (1 + ‖x‖) by nlinarith) ha
  rwa [Real.mul_rpow (by linarith : 0 ≤ R) (by positivity)] at H

theorem integrable_polynomial_weight_dilate {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    Integrable (fun x : Space n ↦ ‖f x‖ * (1 + ‖R • x‖) ^ a) := by
  apply ((integrable_schwartz_polynomial_weight f ha).const_mul (R ^ a)).mono'
  · fun_prop
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ‖f x‖ * (R ^ a * (1 + ‖x‖) ^ a) :=
      mul_le_mul_of_nonneg_left (polynomial_weight_dilate_le x hR ha) (norm_nonneg _)
    _ = _ := by ring

theorem integral_polynomial_weight_dilate_le {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    (∫ x : Space n, ‖f x‖ * (1 + ‖R • x‖) ^ a) ≤
      R ^ a * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a := by
  rw [← integral_const_mul]
  apply integral_mono (integrable_polynomial_weight_dilate f hR ha)
    ((integrable_schwartz_polynomial_weight f ha).const_mul _)
  intro x
  calc
    _ ≤ ‖f x‖ * (R ^ a * (1 + ‖x‖) ^ a) :=
      mul_le_mul_of_nonneg_left (polynomial_weight_dilate_le x hR ha) (norm_nonneg _)
    _ = _ := by ring

theorem integral_dilated_schwartz_weight {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫ x : Space n, ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) =
      R ^ n * ∫ x : Space n, ‖f x‖ * (1 + ‖R • x‖) ^ a := by
  have H := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun x : Space n ↦ ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) R (hR := hR.le)
  simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, Space,
    finrank_euclideanSpace_fin, smul_eq_mul] at H
  rw [H]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]

theorem dilated_schwartz_weight_bound {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    Integrable (fun x : Space n ↦ ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) ∧
    (∫ x : Space n, ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) ≤
      (R ^ n * R ^ a) * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a := by
  have hR0 : 0 < R := by linarith
  constructor
  · exact integrable_schwartz_polynomial_weight (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate R⁻¹ (inv_ne_zero hR0.ne') f) ha
  · rw [integral_dilated_schwartz_weight f hR0]
    calc
      _ ≤ R ^ n * (R ^ a * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a) :=
        mul_le_mul_of_nonneg_left (integral_polynomial_weight_dilate_le f hR ha) (by positivity)
      _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem angularFourier_translate {n : ℕ} (f : Space n → ℂ) (z ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z)) ξ =
      Complex.exp (-Complex.I * ((inner ℝ z ξ : ℝ) : ℂ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_add_right_eq_self (fun x : Space n ↦
    Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f (x - z)) z]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem angularFourier_indicator_ball {n : ℕ} (r : ℝ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ∫ x in ball (0 : Space n) r, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  have he : (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      (ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ)) x) =
      (ball (0 : Space n) r).indicator (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) := by
    funext x
    by_cases hx : x ∈ ball (0 : Space n) r <;> simp [hx]
  rw [he, integral_indicator measurableSet_ball]

/-- A fixed small ball has a Fourier transform bounded away from zero on
the unit sphere, providing the nonvanishing bump for discretization. -/
theorem small_ball_fourier_lower {n : ℕ} {r : ℝ} (hr : r ≤ 1 / 4)
    {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    volume.real (ball (0 : Space n) r) / 2 ≤
      ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ))) ξ‖ := by
  let μ := (volume : Measure (Space n)).restrict (ball 0 r)
  have : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball (0 : Space n) r) < ⊤)⟩
  have hm : Measurable (fun x : Space n ↦ -(inner ℝ x ξ)) := by fun_prop
  have hs : ∀ᵐ x ∂μ, |-(inner ℝ x ξ)| ≤ 1 / 4 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
    rw [abs_neg]
    calc
      _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
      _ ≤ 1 / 4 := by linarith
  have H := small_phase_integral_lower_bound μ (fun x : Space n ↦ -(inner ℝ x ξ)) hm hs
  rw [angularFourier_indicator_ball]
  simpa only [Measure.real, μ, Measure.restrict_apply_univ, Complex.ofReal_neg, mul_neg, neg_mul] using H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The far-field distance differs from its linear phase by a quadratic error. -/
theorem farField_distance_error {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) (hy : ‖y‖ ≤ t / 2) :
    |‖t • ω - y‖ - t + inner ℝ ω y| ≤ ‖y‖ ^ 2 / t := by
  have hi : |inner ℝ ω y| ≤ ‖y‖ := by
    simpa only [hω, one_mul] using abs_real_inner_le_norm ω y
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have ha : t / 2 ≤ ‖t • ω - y‖ := by
    have H := norm_sub_norm_le (t • ω) y
    rw [htω] at H
    linarith
  have hb : t / 2 ≤ t - inner ℝ ω y := by
    have := (abs_le.mp hi).2
    linarith
  have hs : ‖t • ω - y‖ ^ 2 =
      t ^ 2 - 2 * t * inner ℝ ω y + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, htω, real_inner_smul_left]
    ring
  have hisq : (inner ℝ ω y) ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hi
  have hd : 0 ≤ ‖t • ω - y‖ - t + inner ℝ ω y := by
    nlinarith [norm_nonneg (t • ω - y)]
  rw [abs_of_nonneg hd, le_div_iff₀ ht]
  have H := mul_nonneg hd (show 0 ≤ ‖t • ω - y‖ + (t - inner ℝ ω y) - t by linarith)
  nlinarith

theorem farField_norm_comparable {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) (hy : ‖y‖ ≤ t / 2) :
    t / 2 ≤ ‖t • ω - y‖ ∧ ‖t • ω - y‖ ≤ 3 * t / 2 := by
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have H := norm_sub_norm_le (t • ω) y
  have J := norm_sub_le (t • ω) y
  rw [htω] at H J
  constructor <;> linarith

theorem farField_norm_ratio {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    |‖t • ω - y‖ / t - 1| ≤ ‖y‖ / t := by
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have H := norm_sub_norm_le (t • ω) y
  have J := norm_sub_le (t • ω) y
  rw [htω] at H J
  have he : ‖t • ω - y‖ / t - 1 = (‖t • ω - y‖ - t) / t := by
    field_simp
  rw [he, abs_div, abs_of_pos ht, div_le_div_iff_of_pos_right ht, abs_le]
  constructor <;> linarith

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem exists_rpow_local_lipschitz (β : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2),
      |s ^ β - 1| ≤ L * |s - 1| ∧ |s ^ β| ≤ 1 + L := by
  have hd : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ β) (Icc (1 / 2 : ℝ) (3 / 2)) := by
    apply contDiffOn_id.rpow_const_of_ne
    intro s hs
    change s ≠ 0
    linarith [hs.1]
  obtain ⟨L, hL⟩ := hd.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro s hs
  have H : |s ^ β - 1| ≤ (L : ℝ) * |s - 1| := by
    simpa only [Real.dist_eq, Real.one_rpow] using hL.dist_le_mul s hs 1 (by norm_num)
  refine ⟨H, ?_⟩
  have J : |s - 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hs.1, hs.2])
  have K := abs_add_le (s ^ β - 1) (1 : ℝ)
  have H' := H.trans (mul_le_mul_of_nonneg_left J L.coe_nonneg)
  simp only [sub_add_cancel, abs_one] at K
  linarith

def radialOscillation (A B t : ℝ) : ℝ := A * Real.cos t + B * Real.sin t

theorem abs_radialOscillation_le (A B t : ℝ) :
    |radialOscillation A B t| ≤ |A| + |B| := by
  unfold radialOscillation
  calc
    _ ≤ |A * Real.cos t| + |B * Real.sin t| := abs_add_le _ _
    _ = |A| * |Real.cos t| + |B| * |Real.sin t| := by simp only [abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = _ := by ring

theorem radialOscillation_lipschitz (A B s t : ℝ) :
    |radialOscillation A B s - radialOscillation A B t| ≤
      (|A| + |B|) * |s - t| := by
  have he : radialOscillation A B s - radialOscillation A B t =
      A * (Real.cos s - Real.cos t) + B * (Real.sin s - Real.sin t) := by
    unfold radialOscillation
    ring
  rw [he]
  calc
    _ ≤ |A * (Real.cos s - Real.cos t)| + |B * (Real.sin s - Real.sin t)| := abs_add_le _ _
    _ = |A| * |Real.cos s - Real.cos t| + |B| * |Real.sin s - Real.sin t| := by
      simp only [abs_mul]
    _ ≤ |A| * |s - t| + |B| * |s - t| := add_le_add
      (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _))
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- A radial asymptotic yields the uniform linear-phase expansion needed for
restriction, with a quadratic error in the source location. -/
theorem farField_kernel_expansion {n : ℕ} (K : Space n → ℂ) (β A B C : ℝ)
    (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ω y : Space n) (t : ℝ), ‖ω‖ = 1 → 2 ≤ t →
      ‖y‖ ≤ t / 2 →
      ‖(t ^ β : ℝ) * K (t • ω - y) -
        (radialOscillation A B (t - inner ℝ ω y) : ℝ)‖ ≤
          D * (1 + ‖y‖ ^ 2) / t := by
  obtain ⟨L, hL, hLip⟩ := exists_rpow_local_lipschitz (-β)
  let H := |A| + |B|
  have hH : 0 ≤ H := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨2 * (L + 1) * C + (L + 1) * H, by positivity, ?_⟩
  intro ω y t hω ht hy
  have ht0 : 0 < t := by linarith
  let r := ‖t • ω - y‖
  let b := t - inner ℝ ω y
  have hr := farField_norm_comparable hω ht0 hy
  have hr0 : 0 < r := by dsimp [r] <;> linarith [hr.1]
  have hr1 : 1 ≤ r := by dsimp [r] <;> linarith [hr.1]
  have hrs : r / t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor
    · apply (le_div_iff₀ ht0).mpr
      dsimp [r] <;> linarith [hr.1]
    · apply (div_le_iff₀ ht0).mpr
      dsimp [r] <;> linarith [hr.2]
  let q := (r / t) ^ (-β)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (div_nonneg hr0.le ht0.le) _
  have hq1 : |q - 1| ≤ L * (‖y‖ / t) :=
    (hLip _ hrs).1.trans (mul_le_mul_of_nonneg_left (farField_norm_ratio hω ht0) hL)
  have hq : |q| ≤ L + 1 := by simpa only [add_comm] using (hLip _ hrs).2
  have hqr : q * r ^ β = t ^ β := by
    dsimp [q]
    rw [Real.rpow_neg (div_nonneg hr0.le ht0.le), Real.div_rpow hr0.le ht0.le, inv_div]
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr0 _))
  have he : ((t ^ β : ℝ) : ℂ) * K (t • ω - y) - (radialOscillation A B b : ℝ) =
      (q : ℂ) * ((r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ)) +
      ((q - 1 : ℝ) : ℂ) * (radialOscillation A B r : ℝ) +
      ((radialOscillation A B r - radialOscillation A B b : ℝ) : ℂ) := by
    rw [← hqr]
    push_cast
    ring
  have hphase : |radialOscillation A B r - radialOscillation A B b| ≤ H * (‖y‖ ^ 2 / t) := by
    apply (radialOscillation_lipschitz A B r b).trans
    apply mul_le_mul_of_nonneg_left _ hH
    rw [show r - b = ‖t • ω - y‖ - t + inner ℝ ω y by dsimp [r, b]; ring]
    exact farField_distance_error hω ht0 hy
  have hrem : C / r ≤ 2 * C / t := by
    apply (div_le_div_iff₀ hr0 ht0).mpr
    have H' := mul_le_mul_of_nonneg_left hr.1 (show 0 ≤ 2 * C by positivity)
    dsimp [r]
    nlinarith
  calc
    _ ≤ |q| * ‖(r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ)‖ +
        |q - 1| * |radialOscillation A B r| +
        |radialOscillation A B r - radialOscillation A B b| := by
      rw [he]
      calc
        _ ≤ ‖(q : ℂ) * ((r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ))‖ +
            ‖((q - 1 : ℝ) : ℂ) * (radialOscillation A B r : ℝ)‖ +
            ‖((radialOscillation A B r - radialOscillation A B b : ℝ) : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (L + 1) * (2 * C / t) + (L * (‖y‖ / t)) * H + H * (‖y‖ ^ 2 / t) := by
      gcongr
      · exact (hK _ hr1).trans hrem
      · exact abs_radialOscillation_le A B r
    _ = (2 * (L + 1) * C + L * H * ‖y‖ + H * ‖y‖ ^ 2) / t := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ ht0.le
      have hy' : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 by nlinarith [sq_nonneg ‖y‖])
        (show 0 ≤ 2 * (L + 1) * C by positivity)
      have h2 := mul_le_mul_of_nonneg_left hy' (mul_nonneg hL hH)
      have h3 := mul_le_mul_of_nonneg_left (show ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 by linarith) hH
      nlinarith

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Two radii a quarter period apart isolate the outgoing exponential. -/
theorem radialOscillation_outgoing (A B θ : ℝ) :
    (radialOscillation A B θ : ℂ) - Complex.I *
      (radialOscillation A B (θ + Real.pi / 2) : ℝ) =
    ((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp only [radialOscillation, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring_nf
  simp [Complex.I_sq]

theorem outgoing_coefficient_ne_zero {A B : ℝ} (h : 0 < A ^ 2 + B ^ 2) :
    (A : ℂ) - Complex.I * (B : ℂ) ≠ 0 := by
  intro H
  have hr := congrArg Complex.re H
  have hi := congrArg Complex.im H
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, zero_mul, Complex.I_im, sub_self, sub_zero, Complex.zero_re] at hr
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.ofReal_re, Complex.I_im, one_mul, mul_zero, zero_add, zero_sub, Complex.zero_im, neg_eq_zero] at hi
  nlinarith

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def radialConvolutionModel {n : ℕ} (A B : ℝ) (f : Space n → ℂ)
    (ω : Space n) (t : ℝ) : ℂ :=
  ∫ y, (radialOscillation A B (t - inner ℝ ω y) : ℝ) * f y

theorem integrable_radialConvolutionModel {n : ℕ} (A B t : ℝ) (ω : Space n)
    {f : Space n → ℂ} (hf : Integrable f) :
    Integrable (fun y ↦ (radialOscillation A B (t - inner ℝ ω y) : ℝ) * f y) := by
  apply hf.bdd_mul (c := |A| + |B|)
  · have hm : Continuous (fun y : Space n ↦
        ((radialOscillation A B (t - inner ℝ ω y) : ℝ) : ℂ)) := by
      dsimp [radialOscillation]
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [] with y
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_radialOscillation_le A B (t - inner ℝ ω y)

theorem radialConvolutionModel_outgoing {n : ℕ} (A B t : ℝ) (ω : Space n)
    {f : Space n → ℂ} (hf : Integrable f) :
    radialConvolutionModel A B f ω t - Complex.I *
      radialConvolutionModel A B f ω (t + Real.pi / 2) =
    ((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω := by
  unfold radialConvolutionModel OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_const_mul, ← integral_sub (integrable_radialConvolutionModel A B t ω hf)
    ((integrable_radialConvolutionModel A B (t + Real.pi / 2) ω hf).const_mul Complex.I),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  have he := radialOscillation_outgoing A B (t - inner ℝ ω y)
  rw [show t - inner ℝ ω y + Real.pi / 2 = t + Real.pi / 2 - inner ℝ ω y by ring] at he
  have hp : Complex.exp (Complex.I * ((t - inner ℝ ω y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) *
        Complex.exp (-Complex.I * ((inner ℝ y ω : ℝ) : ℂ)) := by
    rw [real_inner_comm y ω, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    rw [div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    ring
  rw [hp] at he
  calc
    _ = (((radialOscillation A B (t - inner ℝ ω y) : ℝ) : ℂ) - Complex.I *
      (radialOscillation A B (t + Real.pi / 2 - inner ℝ ω y) : ℝ)) * f y := by ring
    _ = _ := by rw [he]; ring

def sphericalKernelConvolution {n : ℕ} (K f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y, K (x - y) * f y

theorem integrable_sphericalKernelConvolution {n : ℕ} {K f : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M)
    (hf : Integrable f) (x : Space n) : Integrable (fun y ↦ K (x - y) * f y) := by
  exact hf.bdd_mul ((hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ hK (x - y))

theorem convolution_radialModel_error {n : ℕ} {K f : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f)
    (A B t P R E : ℝ) (ω : Space n) (_ : 0 ≤ E)
    (hfs : ∀ y, R < ‖y‖ → f y = 0)
    (herror : ∀ y, ‖y‖ ≤ R →
      ‖(P : ℂ) * K (t • ω - y) - (radialOscillation A B (t - inner ℝ ω y) : ℝ)‖ ≤ E) :
    ‖(P : ℂ) * sphericalKernelConvolution K f (t • ω) -
      radialConvolutionModel A B f ω t‖ ≤ E * ∫ y, ‖f y‖ := by
  let g := fun y : Space n ↦ ((P : ℂ) * K (t • ω - y) -
    (radialOscillation A B (t - inner ℝ ω y) : ℝ)) * f y
  have hg : Integrable g := by
    have H := ((integrable_sphericalKernelConvolution hKm hK hf (t • ω)).const_mul (P : ℂ)).sub
      (integrable_radialConvolutionModel A B t ω hf)
    convert H using 1
    all_goals try with_reducible_and_instances rfl
    funext y
    dsimp [g]
    ring
  have heq : (P : ℂ) * sphericalKernelConvolution K f (t • ω) -
      radialConvolutionModel A B f ω t = ∫ y, g y := by
    unfold sphericalKernelConvolution radialConvolutionModel
    rw [← integral_const_mul, ← integral_sub
      ((integrable_sphericalKernelConvolution hKm hK hf (t • ω)).const_mul (P : ℂ))
      (integrable_radialConvolutionModel A B t ω hf)]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [g]
    ring
  rw [heq, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono hg.norm (hf.norm.const_mul E)
  intro y
  by_cases hy : ‖y‖ ≤ R
  · dsimp [g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (herror y hy) (norm_nonneg _)
  · simp only [g, hfs y (lt_of_not_ge hy), mul_zero, norm_zero, le_refl]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Pointwise restriction extraction from two nearby radial evaluations of an
oscillatory convolution kernel. -/
theorem twoRadius_fourier_bound {n : ℕ} {K : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    (β A B C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℝ), 0 ≤ R → ∀ (f : Space n → ℂ), Integrable f →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ (ω : Space n) (t : ℝ),
      ‖ω‖ = 1 → 2 ≤ t → 2 * R ≤ t →
      ‖(A : ℂ) - Complex.I * (B : ℂ)‖ * ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω‖ ≤
        t ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
        (t + Real.pi / 2) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
        D * (1 + R ^ 2) / t * ∫ y, ‖f y‖ := by
  obtain ⟨D, hD, hExp⟩ := farField_kernel_expansion K β A B C hC hK
  refine ⟨2 * D, by positivity, ?_⟩
  intro R hR f hf hfs ω t hω ht hRt
  have ht0 : 0 < t := by linarith
  have herr (s : ℝ) (hs : t ≤ s) :
      ‖(s ^ β : ℝ) * sphericalKernelConvolution K f (s • ω) - radialConvolutionModel A B f ω s‖ ≤
        (D * (1 + R ^ 2) / t) * ∫ y, ‖f y‖ := by
    apply convolution_radialModel_error hKm hKb hf A B s (s ^ β) R
      (D * (1 + R ^ 2) / t) ω (by positivity) hfs
    intro y hy
    have hs0 : 0 < s := ht0.trans_le hs
    have hy' : ‖y‖ ≤ s / 2 := by linarith
    apply (hExp ω y s hω (ht.trans hs) hy').trans
    have hsq : ‖y‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr hy
    calc
      _ ≤ D * (1 + R ^ 2) / s := by gcongr
      _ ≤ D * (1 + R ^ 2) / t := div_le_div_of_nonneg_left (by positivity) ht0 hs
  have hmodel (s : ℝ) (hs : t ≤ s) :
      ‖radialConvolutionModel A B f ω s‖ ≤
        s ^ β * ‖sphericalKernelConvolution K f (s • ω)‖ +
        (D * (1 + R ^ 2) / t) * ∫ y, ‖f y‖ := by
    have H := norm_sub_norm_le (radialConvolutionModel A B f ω s)
      (((s ^ β : ℝ) : ℂ) * sphericalKernelConvolution K f (s • ω))
    rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (ht0.trans_le hs) _)] at H
    linarith [herr s hs]
  have hs : t ≤ t + Real.pi / 2 := by linarith [Real.pi_pos]
  have H := norm_sub_le (radialConvolutionModel A B f ω t)
    (Complex.I * radialConvolutionModel A B f ω (t + Real.pi / 2))
  rw [radialConvolutionModel_outgoing A B t ω hf, norm_mul, norm_mul,
    norm_mul, Complex.norm_I, one_mul] at H
  have hexp : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [hexp, mul_one] at H
  have H1 := hmodel t le_rfl
  have H2 := hmodel (t + Real.pi / 2) hs
  calc
    _ ≤ (t ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
          D * (1 + R ^ 2) / t * ∫ y, ‖f y‖) +
        ((t + Real.pi / 2) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
          D * (1 + R ^ 2) / t * ∫ y, ‖f y‖) := H.trans (add_le_add H1 H2)
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem lintegral_polar_sphereMeasure {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ ω, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (n - 1)) * F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  let : NeZero n := ⟨by omega⟩
  let E := Space n
  let H := homeomorphUnitSphereProd E
  have h1 : (∫⁻ x, F x) = ∫⁻ x : ({(0 : E)}ᶜ : Set E), F x ∂volume.comap Subtype.val := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 : (∫⁻ x : ({(0 : E)}ᶜ : Set E), F x ∂volume.comap Subtype.val) =
      ∫⁻ z : sphere (0 : E) 1 × Ioi (0 : ℝ), F (z.2.1 • z.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      H.measurableEmbedding (fun z ↦ F (H.symm z))
    simpa only [H, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
      E, Space, finrank_euclideanSpace, Fintype.card_fin] using h
  rw [h1, h2, lintegral_prod _ (by fun_prop)]
  have hinner (ω : sphere (0 : E) 1) :
      (∫⁻ t : Ioi (0 : ℝ), F (t.1 • ω.1) ∂Measure.volumeIoiPow (n - 1)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) * F (t • ω.1) := by
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
    · exact lintegral_subtype_comap measurableSet_Ioi
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1)) * F (t • ω.1))
    · fun_prop
    · fun_prop
  simp_rw [hinner]
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, lintegral_map]
  · fun_prop
  · exact measurable_subtype_coe

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The radial Jacobian gives the precise annular loss before taking an
`Lᵖ` root. The upper endpoint is arbitrary. -/
theorem lintegral_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫⁻ ω, ∫⁻ t in Icc a b, F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (ENNReal.ofReal (a ^ (n - 1)))⁻¹ * ∫⁻ x, F x := by
  let c := ENNReal.ofReal (a ^ (n - 1))
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ha _))
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let L := ∫⁻ ω, ∫⁻ t in Icc a b, F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
  have hL : c * L ≤ ∫⁻ x, F x := by
    calc
      c * L = ∫⁻ ω, ∫⁻ t in Icc a b, c * F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        dsimp [L]
        rw [← lintegral_const_mul'' c (by fun_prop)]
        apply lintegral_congr
        intro ω
        exact (lintegral_const_mul'' c (by fun_prop)).symm
      _ ≤ ∫⁻ ω, ∫⁻ t in Icc a b, ENNReal.ofReal (t ^ (n - 1)) * F (t • ω)
          ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        apply lintegral_mono
        intro ω
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hpow : a ^ (n - 1) ≤ t ^ (n - 1) := pow_le_pow_left₀ ha.le ht.1 _
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl
      _ ≤ ∫⁻ ω, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) * F (t • ω)
          ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        apply lintegral_mono
        intro ω
        apply lintegral_mono' (Measure.restrict_mono (fun t ht ↦ ha.trans_le ht.1) le_rfl)
        exact le_rfl
      _ = ∫⁻ x, F x := (lintegral_polar_sphereMeasure hn hF).symm
  calc
    L = c⁻¹ * (c * L) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]
    _ ≤ c⁻¹ * ∫⁻ x, F x := mul_le_mul' le_rfl hL

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem eLpNorm_fun_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun z : X × Y ↦ f z.1) (ENNReal.ofReal p) (μ.prod ν) =
      eLpNorm f (ENNReal.ofReal p) μ * ν univ ^ (1 / p) := by
  have hm : AEStronglyMeasurable (fun z : X × Y ↦ f z.1) (μ.prod ν) :=
    (hf.comp measurable_fst).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const]
  rw [lintegral_mul_const'' _ (by fun_prop), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

theorem eLpNorm_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    eLpNorm (fun z : Space n × ℝ ↦ f (z.2 • z.1)) (ENNReal.ofReal p)
      ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))) ≤
    ((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hm : Measurable (fun z : Space n × ℝ ↦ f (z.2 • z.1)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,
    lintegral_prod _ (by fun_prop)]
  have H := lintegral_radial_annulus_le hn (hf.enorm.pow_const p) ha b
  have H' := ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hp.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)] using H'

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem lintegral_Icc_add_right {F : ℝ → ℝ≥0∞} (hF : Measurable F) (a b d : ℝ) :
    (∫⁻ t in Icc a b, F (t + d)) = ∫⁻ t in Icc (a + d) (b + d), F t := by
  have H := (measurePreserving_add_right (volume : Measure ℝ) d).setLIntegral_comp_preimage
    (s := Icc (a + d) (b + d)) measurableSet_Icc hF
  have he : (fun t : ℝ ↦ t + d) ⁻¹' Icc (a + d) (b + d) = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc, add_le_add_iff_right]
  simpa only [he] using H

theorem lintegral_shifted_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) {a : ℝ} (ha : 0 < a) (b : ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    (∫⁻ ω, ∫⁻ t in Icc a b, F ((t + d) • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (ENNReal.ofReal (a ^ (n - 1)))⁻¹ * ∫⁻ x, F x := by
  calc
    _ = ∫⁻ ω, ∫⁻ t in Icc (a + d) (b + d), F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_congr
      intro ω
      exact lintegral_Icc_add_right (F := fun t : ℝ ↦ F (t • ω)) (by fun_prop) a b d
    _ ≤ ∫⁻ ω, ∫⁻ t in Icc a (b + d), F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono
      intro ω
      apply lintegral_mono_set
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    _ ≤ _ := lintegral_radial_annulus_le hn hF ha (b + d)

theorem eLpNorm_shifted_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    {a : ℝ} (ha : 0 < a) (b : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    eLpNorm (fun z : Space n × ℝ ↦ f ((z.2 + d) • z.1)) (ENNReal.ofReal p)
      ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))) ≤
    ((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hm : Measurable (fun z : Space n × ℝ ↦ f ((z.2 + d) • z.1)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, lintegral_prod _ (by fun_prop)]
  have H := lintegral_shifted_radial_annulus_le hn (hf.enorm.pow_const p) ha b hd
  have H' := ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hp.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)] using H'

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem eLpNorm_le_norm_pair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F G H : X → ℂ} (hF : AEStronglyMeasurable F μ)
    (hG : AEStronglyMeasurable G μ) (hH : AEStronglyMeasurable H μ)
    {p W E : ℝ} (hp : 1 ≤ p) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ W * (‖G x‖ + ‖H x‖) + E) :
    eLpNorm F (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal W * (eLpNorm G (ENNReal.ofReal p) μ + eLpNorm H (ENNReal.ofReal p) μ) +
      ENNReal.ofReal E * μ univ ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let N : X → ℝ := fun x ↦ ‖G x‖ + ‖H x‖
  have hN : AEStronglyMeasurable N μ := hG.norm.add hH.norm
  have hnorm : eLpNorm N (ENNReal.ofReal p) μ ≤
      eLpNorm G (ENNReal.ofReal p) μ + eLpNorm H (ENNReal.ofReal p) μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ ‖G x‖) (ENNReal.ofReal p) μ +
          eLpNorm (fun x ↦ ‖H x‖) (ENNReal.ofReal p) μ := eLpNorm_add_le (hf := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (hg := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) hp1
      _ = _ := by rw [eLpNorm_norm G, eLpNorm_norm H]
  have hconst : eLpNorm (fun _ : X ↦ E) (ENNReal.ofReal p) μ =
      ENNReal.ofReal E * μ univ ^ (1 / p) := by
    rw [eLpNorm_const' _ (by positivity) ENNReal.ofReal_ne_top,
      Real.enorm_eq_ofReal hE, ENNReal.toReal_ofReal hp0.le]
  calc
    _ ≤ eLpNorm (fun x ↦ W * N x + E) (ENNReal.ofReal p) μ :=
      eLpNorm_mono_ae_real hbound
    _ ≤ eLpNorm (W • N) (ENNReal.ofReal p) μ + eLpNorm (fun _ : X ↦ E) (ENNReal.ofReal p) μ :=
      eLpNorm_add_le (hf := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (hg := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) hp1
    _ = ENNReal.ofReal W * eLpNorm N (ENNReal.ofReal p) μ +
        ENNReal.ofReal E * μ univ ^ (1 / p) := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hW, hconst]
    _ ≤ _ := by gcongr

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem annular_norm_pair_bound {n : ℕ} (hn : 1 ≤ n)
    {G U : Space n → ℂ} (hG : Measurable G) (hU : Measurable U)
    {p c W E a b d : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (ha : 0 < a) (hd : 0 ≤ d)
    (hbound : ∀ ω : Space n, ‖ω‖ = 1 → ∀ t ∈ Icc a b,
      c * ‖G ω‖ ≤ W * (‖U (t • ω)‖ + ‖U ((t + d) • ω)‖) + E) :
    ENNReal.ofReal c * (eLpNorm G (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
      ENNReal.ofReal (b - a) ^ (1 / p)) ≤
    ENNReal.ofReal W * (2 * (((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) *
      eLpNorm U (ENNReal.ofReal p) volume)) +
    ENNReal.ofReal E * (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal (b - a)) ^ (1 / p) := by
  let μ := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))
  let F : Space n × ℝ → ℂ := fun z ↦ (c : ℂ) * G z.1
  let V : Space n × ℝ → ℂ := fun z ↦ U (z.2 • z.1)
  let Z : Space n × ℝ → ℂ := fun z ↦ U ((z.2 + d) • z.1)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hV : Measurable V := by dsimp [V]; fun_prop
  have hZ : Measurable Z := by dsimp [Z]; fun_prop
  have ho : ∀ᵐ z : Space n × ℝ ∂μ, ‖z.1‖ = 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet :
        MeasurableSet {z : Space n × ℝ | ‖z.1‖ = 1})).mpr
    filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
    exact Filter.Eventually.of_forall fun _ ↦ hω
  have ht : ∀ᵐ z : Space n × ℝ ∂μ, z.2 ∈ Icc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
  have hpoint : ∀ᵐ z ∂μ, ‖F z‖ ≤ W * (‖V z‖ + ‖Z z‖) + E := by
    filter_upwards [ho, ht] with z hz ht
    simpa only [F, V, Z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
      using hbound z.1 hz z.2 ht
  have H := eLpNorm_le_norm_pair μ hF.aestronglyMeasurable hV.aestronglyMeasurable
    hZ.aestronglyMeasurable hp hW hE hpoint
  have hnorm : eLpNorm F (ENNReal.ofReal p) μ =
      ENNReal.ofReal c * (eLpNorm G (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
        ENNReal.ofReal (b - a) ^ (1 / p)) := by
    change eLpNorm ((c : ℂ) • (fun z : Space n × ℝ ↦ G z.1)) _ _ = _
    have hc' : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    rw [eLpNorm_const_smul, hc']
    rw [eLpNorm_fun_fst (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (volume.restrict (Icc a b)) hG (by linarith)]
    simp only [Measure.restrict_apply_univ, Real.volume_Icc]
  rw [hnorm] at H
  have hVb := eLpNorm_radial_annulus_le hn hU (by linarith : 0 < p) ha b
  have hZb := eLpNorm_shifted_radial_annulus_le hn hU (by linarith : 0 < p) ha b hd
  have hmass : μ univ = OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal (b - a) := by
    dsimp [μ]
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
  rw [hmass] at H
  apply H.trans
  gcongr
  simpa only [two_mul] using add_le_add hVb hZb

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem measurable_sphericalKernelConvolution {n : ℕ} {K f : Space n → ℂ}
    (hK : Measurable K) (hf : Measurable f) : Measurable (sphericalKernelConvolution K f) := by
  have H : Measurable (fun z : Space n × Space n ↦ K (z.1 - z.2) * f z.2) := by fun_prop
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem twoRadius_fourier_norm_bound {n : ℕ} (hn : 1 ≤ n) {K : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    (β A B C : ℝ) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℝ), 0 ≤ R → ∀ (f : Space n → ℂ), Measurable f → Integrable f →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ (p T : ℝ), 1 ≤ p → 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal ‖(A : ℂ) - Complex.I * (B : ℂ)‖ *
        (eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * ENNReal.ofReal T ^ (1 / p)) ≤
      ENNReal.ofReal ((3 * T) ^ β) * (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) *
        eLpNorm (sphericalKernelConvolution K f) (ENNReal.ofReal p) volume)) +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal T) ^ (1 / p) := by
  obtain ⟨D, hD, hpoint⟩ := twoRadius_fourier_bound hKm hKb β A B C hC hK
  refine ⟨D, hD, ?_⟩
  intro R hR f hfm hfi hfs p T hp hT hRT hpi
  have hT0 : 0 < T := by linarith
  have H := annular_norm_pair_bound (c := ‖(A : ℂ) - Complex.I * (B : ℂ)‖)
    (W := (3 * T) ^ β) (E := D * (1 + R ^ 2) / T * ∫ y, ‖f y‖)
    hn (continuous_angularFourier hfi).measurable
    (measurable_sphericalKernelConvolution hKm hfm) hp (norm_nonneg _)
    (Real.rpow_nonneg (by positivity) β)
    (show 0 ≤ D * (1 + R ^ 2) / T * ∫ y, ‖f y‖ by positivity) hT0
    (show 0 ≤ Real.pi / 2 by positivity) (b := 2 * T) ?_
  · simpa only [show 2 * T - T = T by ring] using H
  intro ω hω t ht
  have ht0 : 0 < t := hT0.trans_le ht.1
  have H := hpoint R hR f hfi hfs ω t hω (hT.trans ht.1) (hRT.trans ht.1)
  apply H.trans
  have htl : t ≤ 3 * T := by linarith [ht.2]
  have htu : t + Real.pi / 2 ≤ 3 * T := by linarith [ht.2]
  have htp : 0 ≤ t + Real.pi / 2 := by positivity
  have h1 := Real.rpow_le_rpow ht0.le htl hβ
  have h2 := Real.rpow_le_rpow htp htu hβ
  have h3 : D * (1 + R ^ 2) / t ≤ D * (1 + R ^ 2) / T :=
    div_le_div_of_nonneg_left (by positivity) hT0 ht.1
  calc
    _ ≤ (3 * T) ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
        (3 * T) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
        D * (1 + R ^ 2) / T * ∫ y, ‖f y‖ := by gcongr
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem radial_jacobian_factor (n : ℕ) {T : ℝ} (hT : 0 < T) (p : ℝ) :
    ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) =
      ENNReal.ofReal T ^ (-((n - 1 : ℕ) : ℝ) / p) := by
  rw [ENNReal.ofReal_pow hT.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul]
  congr 1
  ring

theorem annular_time_rate {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) (p β : ℝ) :
    (ENNReal.ofReal T ^ (1 / p))⁻¹ *
      (ENNReal.ofReal ((3 * T) ^ β) *
        (2 * ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p))) =
      ENNReal.ofReal (2 * 3 ^ β * T ^ (β - (n : ℝ) / p)) := by
  rw [← ENNReal.rpow_neg, radial_jacobian_factor n hT]
  simp only [ENNReal.ofReal_rpow_of_pos hT]
  have he : T ^ (-(1 / p)) * ((3 * T) ^ β * (2 * T ^ (-((n - 1 : ℕ) : ℝ) / p))) =
      2 * 3 ^ β * T ^ (β - (n : ℝ) / p) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hT.le]
    calc
      _ = 2 * 3 ^ β * (T ^ (-(1 / p)) * T ^ β * T ^ (-((n - 1 : ℕ) : ℝ) / p)) := by ring
      _ = 2 * 3 ^ β * T ^ (-(1 / p) + β + -((n - 1 : ℕ) : ℝ) / p) := by
        rw [← Real.rpow_add hT, ← Real.rpow_add hT]
      _ = _ := by
        congr 2
        rw [Nat.cast_sub hn]
        push_cast
        ring
  rw [← he]
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ (-(1 / p))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (3 * T) ^ β),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

theorem annular_time_mass_cancel {T p : ℝ} (hT : 0 < T) (hp : 0 < p) (m : ℝ≥0∞) :
    (ENNReal.ofReal T ^ (1 / p))⁻¹ * (m * ENNReal.ofReal T) ^ (1 / p) = m ^ (1 / p) := by
  have hc : ENNReal.ofReal T ^ (1 / p) ≠ 0 :=
    ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top)
  have hct : ENNReal.ofReal T ^ (1 / p) ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p), mul_left_comm,
    ENNReal.inv_mul_cancel hc hct, mul_one]

theorem annular_inequality_normalize {n : ℕ} (hn : 1 ≤ n) {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) (β : ℝ) (c F U E m : ℝ≥0∞)
    (h : c * (F * ENNReal.ofReal T ^ (1 / p)) ≤
      ENNReal.ofReal ((3 * T) ^ β) *
        (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) * U)) +
      E * (m * ENNReal.ofReal T) ^ (1 / p)) :
    c * F ≤ ENNReal.ofReal (2 * 3 ^ β * T ^ (β - (n : ℝ) / p)) * U + E * m ^ (1 / p) := by
  let v := ENNReal.ofReal T ^ (1 / p)
  have hv : v ≠ 0 := ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top)
  have hvt : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  calc
    c * F = v⁻¹ * (c * (F * v)) := by
      calc
        _ = c * F * (v⁻¹ * v) := by rw [ENNReal.inv_mul_cancel hv hvt, mul_one]
        _ = _ := by ring
    _ ≤ v⁻¹ * (ENNReal.ofReal ((3 * T) ^ β) *
        (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) * U)) +
        E * (m * ENNReal.ofReal T) ^ (1 / p)) := mul_le_mul' le_rfl h
    _ = (v⁻¹ * (ENNReal.ofReal ((3 * T) ^ β) *
          (2 * ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p)))) * U +
        E * (v⁻¹ * (m * ENNReal.ofReal T) ^ (1 / p)) := by ring
    _ = _ := by rw [annular_time_rate hn hT, annular_time_mass_cancel hT hp]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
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
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem exists_schwartz_compact_approx {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      (∀ x, R + 2 ≤ ‖x‖ → g x = 0) ∧
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨u, hu⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hp hpt hfp hε
  let b : ContDiffBump (0 : Space n) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let g : Space n → ℂ := fun x => (b x : ℂ) * u x
  have hgd : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (u.smooth ⊤)
  have hgzero (x : Space n) (hx : R + 2 ≤ ‖x‖) : g x = 0 := by
    have hb : b x = 0 := b.zero_of_le_dist (by simpa only [dist_zero_right] using hx)
    simp only [g, hb, Complex.ofReal_zero, zero_mul]
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) (R + 2))
    intro x hx
    apply hgzero x
    have h := not_le.mp (by simpa only [mem_closedBall, dist_zero_right] using hx)
    exact h.le
  refine ⟨hgc.toSchwartzMap hgd, hgzero, ?_⟩
  apply le_trans _ hu
  apply eLpNorm_mono
  intro x
  have he : f x - g x = (b x : ℂ) * (f x - u x) := by
    by_cases hx : ‖x‖ ≤ R
    · have hb : b x = 1 := b.one_of_mem_closedBall (by
        simp only [mem_closedBall, dist_zero_right]
        change ‖x‖ ≤ R + 1
        linarith)
      simp [g, hb]
    · rw [hs x (lt_of_not_ge hx)]
      simp [g]
  change ‖f x - g x‖ ≤ ‖f x - u x‖
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) b.le_one

theorem eLpNorm_one_le_compact {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    {R : ℝ} (hs : Function.support f ⊆ closedBall 0 R) :
    eLpNorm f 1 volume ≤ eLpNorm f p volume *
      volume (closedBall (0 : Space n) R) ^ (1 - 1 / p.toReal) := by
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (closedBall 0 R)) hp hf.restrict
  simpa only [eLpNorm_restrict_eq_of_support_subset hs, Measure.restrict_apply_univ,
    ENNReal.toReal_one, div_one] using H

/-- Approximation in both norms uses one fixed compact spatial cutoff. -/
theorem exists_schwartz_compact_approx_two_norms {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (f - (g : Space n → ℂ)) 1 volume ≤ ENNReal.ofReal ε := by
  let D : ℝ≥0∞ := volume (closedBall (0 : Space n) (R + 2)) ^ (1 - 1 / p.toReal)
  have hpR : (1 : ℝ) ≤ p.toReal := by
    simpa using (ENNReal.toReal_mono hpt hp)
  have he : 0 ≤ 1 - 1 / p.toReal := by
    have H := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpR
    norm_num only [div_one] at H
    linarith
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he measure_closedBall_lt_top.ne
  obtain ⟨η, hη, hηbound⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := 1 + D) (ENNReal.add_ne_top.mpr ⟨by simp, hD⟩)
    (ε := ⟨ε, hε.le⟩) hε
  have hηbound' : (1 + D) * ENNReal.ofReal η ≤ ENNReal.ofReal ε := by
    convert hηbound using 1
    all_goals try with_reducible_and_instances rfl
    exact ENNReal.ofReal_eq_coe_nnreal hε.le
  obtain ⟨g, hgzero, hgp⟩ := exists_schwartz_compact_approx hp hpt hfm hfp hR hs hη
  have hs' : Function.support (f - (g : Space n → ℂ)) ⊆ closedBall 0 (R + 2) := by
    intro x hx
    by_contra hn
    have hxR : R + 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hn
    apply hx
    simp only [Pi.sub_apply, hs x (by linarith), hgzero x hxR.le, sub_zero]
  refine ⟨g, hgp.trans ?_, ?_⟩
  · calc
      ENNReal.ofReal η = 1 * ENNReal.ofReal η := (one_mul _).symm
      _ ≤ (1 + D) * ENNReal.ofReal η := mul_le_mul' le_self_add le_rfl
      _ ≤ _ := hηbound'
  · apply (eLpNorm_one_le_compact hp (hfm.sub g.continuous.aestronglyMeasurable) hs').trans
    change eLpNorm (f - (g : Space n → ℂ)) p volume * D ≤ _
    calc
      _ ≤ ENNReal.ofReal η * D := mul_le_mul' hgp le_rfl
      _ ≤ (1 + D) * ENNReal.ofReal η := by
        rw [mul_comm]
        exact mul_le_mul' le_add_self le_rfl
      _ ≤ _ := hηbound'

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem schwartz_time_decay_uniform_dilation (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ δ ∈ Icc (1 / 2 : ℝ) 1, ∀ t : ℝ,
      ‖(δ : ℂ) * φ (δ * t)‖ ≤ A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 2)
  let B : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hB : 0 ≤ B := by positivity
  refine ⟨2 ^ N * B + 1, by positivity, ?_⟩
  intro δ hδ t
  have hδ0 : 0 < δ := by linarith [hδ.1]
  have hb : (1 + |δ * t|) ^ N * ‖φ (δ * t)‖ ≤ B := by
    simpa [B] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl φ (δ * t)
  have ht : 1 + |t| ≤ 2 * (1 + |δ * t|) := by
    rw [abs_mul, abs_of_pos hδ0]
    nlinarith [hδ.1, abs_nonneg t]
  have hp : (1 + |t|) ^ N ≤ 2 ^ N * (1 + |δ * t|) ^ N := by
    calc
      _ ≤ (2 * (1 + |δ * t|)) ^ N := pow_le_pow_left₀ (by positivity) ht N
      _ = _ := mul_pow _ _ _
  have hc : ‖(δ : ℂ) * φ (δ * t)‖ ≤ ‖φ (δ * t)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hδ.2
  have hd : (1 + |t|) ^ N * ‖(δ : ℂ) * φ (δ * t)‖ ≤ 2 ^ N * B := by
    calc
      _ ≤ (2 ^ N * (1 + |δ * t|) ^ N) * ‖φ (δ * t)‖ :=
        mul_le_mul hp hc (norm_nonneg _) (by positivity)
      _ ≤ 2 ^ N * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
  have ht0 : 0 < 1 + |t| := by positivity
  have he : ‖(δ : ℂ) * φ (δ * t)‖ ≤
      (2 ^ N * B + 1) * (1 + |t|) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg ht0.le, Real.rpow_natCast, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos ht0 N)).mpr
    nlinarith
  calc
    _ ≤ (2 ^ N * B + 1) * (1 + |t|) ^ (-(N : ℝ)) := he
    _ ≤ (2 ^ N * B + 1) * (1 + |t|) ^ ((-2 : ℝ) + (-M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
    _ = _ := by rw [Real.rpow_add ht0]; ring

theorem enorm_thinShellCycles_le_time_dilation {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (s : ℝ) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s‖ₑ ≤
      ∫⁻ t : ℝ, ‖(δ : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)‖ₑ * ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ := by
  rw [thinShellCycles_eq_wave_integral φ hδ f x s]
  calc
    _ ≤ ∫⁻ t : ℝ, ‖Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I) *
        ((δ : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x)‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ = _ := by
      apply lintegral_congr
      intro t
      have he : ‖Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I)‖ₑ = 1 := by
        rw [← ofReal_norm]
        simp [Complex.norm_exp]
      rw [enorm_mul, he, one_mul, enorm_mul]

/-- The maximal thin-shell operator over arbitrary centers and a compact
interval of shell widths. The supremum is taken in the extended nonnegative
reals, before any integrability has been proved. -/
def localThinShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) : ℝ≥0∞ :=
  ⨆ s : ℝ, ⨆ δ : Icc (1 / 2 : ℝ) 1, ‖OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ.val f x s‖ₑ

theorem measurable_localThinShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (f : SchwartzMap (Space n) ℂ) : Measurable (localThinShellMax φ f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro s
  apply lowerSemicontinuous_iSup
  intro δ
  exact (continuous_thinShellCycles_space φ δ.val f s).enorm.lowerSemicontinuous

theorem localThinShellMax_weighted_domination (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (f : SchwartzMap (Space n) ℂ) (x : Space n),
      localThinShellMax φ f x ≤ ENNReal.ofReal A *
        ∫⁻ t : ℝ, timeDensity t *
          ‖weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) (x, t)‖ₑ := by
  obtain ⟨A, hA, hb⟩ := schwartz_time_decay_uniform_dilation (𝓕 φ : SchwartzMap ℝ ℂ) M
  refine ⟨A, hA, ?_⟩
  intro n f x
  apply iSup_le
  intro s
  apply iSup_le
  intro δ
  have hδ : 0 < δ.val := by linarith [δ.property.1]
  calc
    _ ≤ ∫⁻ t : ℝ, ‖(δ.val : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) (δ.val * t)‖ₑ *
        ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ := enorm_thinShellCycles_le_time_dilation φ hδ f s x
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal A * (timeDensity t *
        ‖weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) (x, t)‖ₑ) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [enorm_weightedTimeFunction]
      have hd : ‖(δ.val : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) (δ.val * t)‖ₑ ≤
          ENNReal.ofReal A * timeDensity t * ENNReal.ofReal ((1 + |t|) ^ (-M)) := by
        rw [← ofReal_norm]
        calc
          _ ≤ ENNReal.ofReal (A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M)) :=
            ENNReal.ofReal_le_ofReal (hb δ.val δ.property t)
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA.le]
            rfl
      simpa only [mul_assoc] using mul_le_mul' hd (le_refl ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ)
    _ = _ := by
      apply lintegral_const_mul''
      exact measurable_timeDensity.aemeasurable.mul
        (measurable_weightedTime_slice f M x).enorm.aemeasurable

/-- Local smoothing controls the supremum over all shell centers and
all widths between `1/2` and `1`, for annularly supported input. -/
theorem localSmoothing_localThinShellMax (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      MemLp (localThinShellMax φ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (localThinShellMax φ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  let M := 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) + 1
  have hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M := by dsimp [M] <;> linarith
  obtain ⟨B, hB, hb⟩ := localSmoothing_weighted_all_time hls hn hχ hc hzero hp hε hM
  obtain ⟨A, hA, ha⟩ := localThinShellMax_weighted_domination φ M
  let D : ℝ≥0∞ := ENNReal.ofReal A * (∫⁻ t : ℝ, timeDensity t) ^ ((p - 1) / p)
  have hpexp : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
  have hD : D ≠ ⊤ := by
    apply ne_of_lt
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg hpexp lintegral_timeDensity_lt_top.ne
  have hDle : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ ENNReal.ofReal (D.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(D.toReal + 1) * B, mul_pos (by positivity) hB, ?_⟩
  intro h hh hhone f hcut
  have hp1 : 1 ≤ p := by linarith
  have H := eLpNorm_of_weighted_time_domination hp1 measurable_timeDensity timeDensity_le_one
    (continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)).measurable
    (measurable_localThinShellMax φ f).aestronglyMeasurable (fun x ↦ by
      simpa only [enorm_eq_self] using ha n f x)
  have HL := (hb h hh hhone f hcut).2
  have HF : eLpNorm (localThinShellMax φ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((D.toReal + 1) * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ D * eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
          (ENNReal.ofReal p) (volume.prod volume) := H
      _ ≤ ENNReal.ofReal (D.toReal + 1) *
          (ENNReal.ofReal (B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume) :=
        mul_le_mul' hDle HL
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  exact ⟨⟨(measurable_localThinShellMax φ f).aestronglyMeasurable,
    HF.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, HF⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def dilatedShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) x

theorem dilatedShellCycles_eq_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ f x = OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / ρ) f x (Λ / ρ) := by
  unfold dilatedShellCycles OAI.Analysis.Fourier.SquareFunction.thinShellCycles
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  have h : (Λ / ρ - ‖ξ‖) / (1 / ρ) = Λ - ρ * ‖ξ‖ := by field_simp
  rw [h]

def dyadicShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Icc (1 : ℝ) 2, ‖dilatedShellCycles φ Λ ρ.val f x‖ₑ

theorem measurable_dyadicShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Measurable (dyadicShellMax φ Λ f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro ρ
  have hρ : ρ.val ≠ 0 := by linarith [ρ.property.1]
  have he : dilatedShellCycles φ Λ ρ.val f =
      fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / ρ.val) f x (Λ / ρ.val) :=
    funext (dilatedShellCycles_eq_thinShellCycles φ Λ hρ f)
  rw [he]
  exact (continuous_thinShellCycles_space φ (1 / ρ.val) f (Λ / ρ.val)).enorm.lowerSemicontinuous

theorem dyadicShellMax_le_localThinShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dyadicShellMax φ Λ f x ≤ localThinShellMax φ f x := by
  apply iSup_le
  intro ρ
  have hρ : 0 < ρ.val := by linarith [ρ.property.1]
  have hi : 1 / ρ.val ∈ Icc (1 / 2 : ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ hρ).mpr
      linarith [ρ.property.2]
    · apply (div_le_iff₀ hρ).mpr
      linarith [ρ.property.1]
  rw [dilatedShellCycles_eq_thinShellCycles φ Λ hρ.ne']
  exact le_iSup_of_le (Λ / ρ.val) (le_iSup_of_le ⟨1 / ρ.val, hi⟩ le_rfl)

theorem dilatedShellCycles_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ) (f : SchwartzMap (Space n) ℂ)
    (hcut : ∀ ξ : Space n, φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1)
    (x : Space n) :
    dilatedShellCycles φ Λ ρ (annularProject χ h f) x = dilatedShellCycles φ Λ ρ f x := by
  unfold dilatedShellCycles
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [fourier_annularProject hχ hc hh f]
    by_cases hz : φ (Λ - ρ * ‖ξ‖) = 0
    · simp only [hz, zero_mul]
    · rw [hcut ξ hz, one_mul]

theorem localSmoothing_dyadicShellMax (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzero : (0 : Space n) ∉ tsupport ψ) (hcover : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Λ : ℝ,
      (∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
        φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1) →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hmax⟩ := localSmoothing_localThinShellMax hls hn hψ hcψ hzero φ hp hε
  obtain ⟨B, hB, hproj⟩ := annularProject_uniform_bound hχ hcχ
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro h hh hhone Λ hcut f
  have he : dyadicShellMax φ Λ (annularProject χ h f) = dyadicShellMax φ Λ f := by
    funext x
    unfold dyadicShellMax
    apply iSup_congr
    intro ρ
    rw [dilatedShellCycles_annularProject hχ hcχ hh φ Λ ρ.val f (hcut ρ.val ρ.property)]
  have hupper := eLpNorm_mono_enorm
    (p := ENNReal.ofReal p) (μ := volume) (f := dyadicShellMax φ Λ (annularProject χ h f))
    (g := localThinShellMax φ (annularProject χ h f))
    (fun x ↦ by simpa only [enorm_eq_self] using dyadicShellMax_le_localThinShellMax φ Λ (annularProject χ h f) x)
  rw [he] at hupper
  have HM := (hmax h hh hhone (annularProject χ h f)
    (annularProject_support_cutoff hχ hcχ hh f hcover)).2
  have hp1 : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have HQ := hproj h hh f (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top
  have H : eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (A * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
          (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume) :=
        hupper.trans (HM.trans (mul_le_mul' le_rfl HQ))
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  exact ⟨⟨(measurable_dyadicShellMax φ Λ f).aestronglyMeasurable,
    H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem localSmoothing_dyadicShellMax_of_support (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) (φ : SchwartzMap ℝ ℂ) (R : ℝ)
    (hR : ∀ t, φ t ≠ 0 → |t| ≤ R) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → 2 * R ≤ Λ → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨χ, hχ, hcχ, hzeroχ, honeχ, hbandχ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 4) (b := Real.pi / 2) (c := 4 * Real.pi) (d := 8 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  obtain ⟨ψ, hψ, hcψ, hzeroψ, honeψ, hbandψ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 8) (b := Real.pi / 4) (c := 8 * Real.pi) (d := 16 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcover : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1 := by
    intro ξ hξ
    exact honeψ ξ (hbandχ ξ hξ).1.le (hbandχ ξ hξ).2.le
  obtain ⟨C, hC, hmax⟩ := localSmoothing_dyadicShellMax hls hn hχ hcχ hψ hcψ hzeroψ hcover φ hp hε
  refine ⟨C, hC, ?_⟩
  intro Λ hΛ hΛR f
  have hΛ0 : 0 < Λ := by linarith
  have hh : Λ⁻¹ ≤ 1 := (inv_le_one₀ hΛ0).mpr hΛ
  have hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (Λ⁻¹ • ((2 * Real.pi) • ξ)) = 1 := by
    intro ρ hρ ξ hξ
    have hphase := abs_le.mp (hR (Λ - ρ * ‖ξ‖) hξ)
    have hlo : Λ / 4 ≤ ‖ξ‖ := by nlinarith [hρ.2, norm_nonneg ξ]
    have hhi : ‖ξ‖ ≤ 2 * Λ := by nlinarith [hρ.1, norm_nonneg ξ]
    have he : ‖Λ⁻¹ • ((2 * Real.pi) • ξ)‖ = (2 * Real.pi * ‖ξ‖) / Λ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hΛ0), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      ring
    apply honeχ
    · rw [he]
      apply (le_div_iff₀ hΛ0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.pi)]
    · rw [he]
      apply (div_le_iff₀ hΛ0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * Real.pi)]
  have H := hmax Λ⁻¹ (inv_pos.mpr hΛ0) hh Λ hcut f
  simpa only [Real.inv_rpow hΛ0.le, Real.rpow_neg hΛ0.le, inv_inv] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Dilation preserves the actual convolution operator norm, including on
non-Schwartz L¹∩Lᵖ inputs used in the localization argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem frequencyHalfWave_zero_dilate {n : ℕ} (χ f : Space n → ℂ) (h : ℝ)
    {r : ℝ} (hr : 0 < r) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 (fun y ↦ f (r • y)) x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ (h * r) 0 f (r • x) := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  let g : Space n → ℂ := fun ξ ↦ χ ((h * r) • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have he : (fun ξ ↦ χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ f (r • y)) ξ) =
      fun ξ ↦ (r ^ n)⁻¹ • g (r⁻¹ • ξ) := by
    funext ξ
    rw [angularFourier_dilate f hr ξ]
    have hs : (h * r) • (r⁻¹ • ξ) = h • ξ := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    dsimp only [g]
    rw [hs, mul_smul_comm]
  rw [he, angularInverse_smul_real, angularInverse_dilate g (inv_pos.mpr hr)]
  simp only [inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  rfl

theorem annularProject_schwartzDilate {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (f : SchwartzMap (Space n) ℂ) :
    annularProject χ h (schwartzDilate r hr.ne' f) =
      schwartzDilate r hr.ne' (annularProject χ (h * r) f) := by
  ext x
  rw [annularProject_eq_frequencyHalfWave hχ hc hh, schwartzDilate_apply,
    annularProject_eq_frequencyHalfWave hχ hc (mul_pos hh hr)]
  exact frequencyHalfWave_zero_dilate χ f h hr x

/-- The measurable-embedding dilation formula also applies to the
extended nonnegative-valued maximal functions. -/
theorem eLpNorm_dilate_enormed {n : ℕ} {H : Type*} [TopologicalSpace H] [ContinuousENorm H]
    (f : Space n → H) (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x ↦ f (a • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hm : MeasurableEmbedding (fun x : Space n ↦ a • x) :=
    (realDilationEquiv n a ha.ne').toHomeomorph.measurableEmbedding
  have hh := (hm.eLpNorm_map_measure (g := f) (p := p) (μ := volume)).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) ha.ne'] at hh
  simp only [Space, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha n))] at hh
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at hh
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using hh

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem dilatedShellCycles_eq_frequencyHalfWave {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ ρ : ℝ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ f x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ : Space n ↦ φ (Λ - ρ / (2 * Real.pi) * ‖ξ‖)) 1 0 f x := by
  rw [frequencyHalfWave_zero_eq_fourierInv]
  unfold dilatedShellCycles
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  simp only [one_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), SchwartzMap.fourier_coe]
  congr 1
  congr 1
  field_simp

theorem dilatedShellCycles_schwartzDilate {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ ρ : ℝ) {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ (schwartzDilate r hr.ne' f) x =
      dilatedShellCycles φ Λ (ρ * r) f (r • x) := by
  rw [dilatedShellCycles_eq_frequencyHalfWave, dilatedShellCycles_eq_frequencyHalfWave]
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave _ 1 0 (fun y ↦ f (r • y)) x = _
  rw [frequencyHalfWave_zero_dilate _ _ _ hr, one_mul]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, one_smul]
  apply congrArg (fun g : Space n → ℂ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (r • x))
  funext ξ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  congr 1
  congr 1
  ring

def shellBlockMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ r : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Icc (1 : ℝ) 2, ‖dilatedShellCycles φ Λ (ρ.val * r) f x‖ₑ

theorem dyadicShellMax_schwartzDilate {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ : ℝ) {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dyadicShellMax φ Λ (schwartzDilate r hr.ne' f) x = shellBlockMax φ Λ r f (r • x) := by
  unfold dyadicShellMax shellBlockMax
  apply iSup_congr
  intro ρ
  rw [dilatedShellCycles_schwartzDilate φ Λ ρ.val hr]

theorem eLpNorm_shellBlockMax_bound {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {p B : ℝ≥0∞}
    (hlocal : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (dyadicShellMax φ Λ g) p volume ≤ B * eLpNorm g p volume)
    {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (shellBlockMax φ Λ r f) p volume ≤ B * eLpNorm f p volume := by
  have H := hlocal (schwartzDilate r hr.ne' f)
  have he : dyadicShellMax φ Λ (schwartzDilate r hr.ne' f) =
      fun x ↦ shellBlockMax φ Λ r f (r • x) := funext (dyadicShellMax_schwartzDilate φ Λ hr f)
  rw [he, eLpNorm_dilate_enormed (shellBlockMax φ Λ r f) p hr, eLpNorm_schwartzDilate f p hr] at H
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal)
  have hD0 : D ≠ 0 := by dsimp [D] <;> positivity
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have H' : D * eLpNorm (shellBlockMax φ Λ r f) p volume ≤ D * (B * eLpNorm f p volume) := by
    simpa only [D, mul_left_comm, mul_assoc] using H
  have HH := mul_le_mul' (le_refl D⁻¹) H'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul] using HH

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def maximalShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Ioi (0 : ℝ), ‖dilatedShellCycles φ Λ ρ.val f x‖ₑ

theorem measurable_shellBlockMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) : Measurable (shellBlockMax φ Λ r f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro ρ
  have hρ : 0 < ρ.val * r := mul_pos (by linarith [ρ.property.1]) hr
  have he : dilatedShellCycles φ Λ (ρ.val * r) f =
      fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / (ρ.val * r)) f x (Λ / (ρ.val * r)) :=
    funext (dilatedShellCycles_eq_thinShellCycles φ Λ hρ.ne' f)
  rw [he]
  exact (continuous_thinShellCycles_space φ (1 / (ρ.val * r)) f (Λ / (ρ.val * r))).enorm.lowerSemicontinuous

theorem maximalShellCycles_eq_iSup_blocks {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    maximalShellCycles φ Λ f x = ⨆ k : ℤ, shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f x := by
  apply le_antisymm
  · apply iSup_le
    intro ρ
    obtain ⟨j, hjlo, hjhi⟩ := exists_mem_Ico_zpow ρ.property (by norm_num : (1 : ℝ) < 2)
    have hjpos : 0 < (2 : ℝ) ^ j := by positivity
    have hq : ρ.val / (2 : ℝ) ^ j ∈ Icc (1 : ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hjpos).mpr
        simpa only [one_mul] using hjlo
      · apply (div_le_iff₀ hjpos).mpr
        have he : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
          rw [zpow_add₀ (by norm_num), zpow_one]
          ring
        exact (hjhi.trans_eq he).le
    have he : ρ.val = (ρ.val / (2 : ℝ) ^ j) * (2 : ℝ) ^ (-(-j)) := by
      simp only [neg_neg]
      exact (div_mul_cancel₀ _ hjpos.ne').symm
    conv_lhs => rw [he]
    exact le_iSup_of_le (-j) (le_iSup_of_le ⟨ρ.val / (2 : ℝ) ^ j, hq⟩ le_rfl)
  · apply iSup_le
    intro k
    apply iSup_le
    intro ρ
    have hp : 0 < ρ.val * (2 : ℝ) ^ (-k) := mul_pos (by linarith [ρ.property.1]) (by positivity)
    exact le_iSup_of_le ⟨ρ.val * (2 : ℝ) ^ (-k), hp⟩ le_rfl

theorem measurable_maximalShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Measurable (maximalShellCycles φ Λ f) := by
  have he : maximalShellCycles φ Λ f =
      fun x ↦ ⨆ k : ℤ, shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f x :=
    funext (maximalShellCycles_eq_iSup_blocks φ Λ f)
  rw [he]
  exact Measurable.iSup (fun k ↦ measurable_shellBlockMax φ Λ (by positivity) f)

theorem shellBlockMax_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (φ : SchwartzMap ℝ ℂ) (Λ r : ℝ) (f : SchwartzMap (Space n) ℂ)
    (hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      φ (Λ - (ρ * r) * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1) :
    shellBlockMax φ Λ r (annularProject χ h f) = shellBlockMax φ Λ r f := by
  funext x
  unfold shellBlockMax
  apply iSup_congr
  intro ρ
  rw [dilatedShellCycles_annularProject hχ hc hh φ Λ (ρ.val * r) f (hcut ρ.val ρ.property)]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem littlewoodPaley_annular_projection_ge_two {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ ((2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases lt_or_eq_of_le hp with hp | hp
  · exact littlewoodPaley_annular_projection hχ hc hband hp
  subst p
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay (hc.toSchwartzMap hχ) 0
  have hb (ξ : Space n) : ‖χ ξ‖ ≤ M := by
    change ‖(hc.toSchwartzMap hχ) ξ‖ ≤ M
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm ξ).1
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hBA : B ≤ ENNReal.ofReal (B.toReal + 1) := by
    calc
      B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨B.toReal + 1, by positivity, ?_⟩
  intro s f
  have H := eLpNorm_dyadicAnnularConvolution_vector_two hχ.continuous hc hband hM.le hb
    f.integrable (f.memLp 2 volume) s
  have H' := H.trans (mul_le_mul' hBA (le_refl (eLpNorm f 2 volume)))
  simpa only [← annularProject_eq_dyadicAnnularConvolution hχ hc, ENNReal.ofReal_ofNat] using H'

theorem littlewoodPaley_annular_projection_uniform_dilation_ge_two {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hLP⟩ := littlewoodPaley_annular_projection_ge_two hχ hc hband hp
  refine ⟨A, hA, ?_⟩
  intro r hr s f
  have H := hLP s (schwartzDilate r hr.ne' f)
  have he : (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ ((2 : ℝ) ^ (-i.val)) (schwartzDilate r hr.ne' f) x)) =
      fun x ↦ (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (r • x) := by
    funext x
    congr 1
    funext i
    rw [annularProject_schwartzDilate hχ hc (by positivity) hr, schwartzDilate_apply, mul_comm r]
  have hd := eLpNorm_dilate_enormed (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
    annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (ENNReal.ofReal p) hr
  rw [he, hd, eLpNorm_schwartzDilate f _ hr] at H
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)
  have hD0 : D ≠ 0 := by dsimp [D] <;> positivity
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have H' : D * eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      D * (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := by
    simpa only [D, mul_left_comm, mul_assoc] using H
  have HH := mul_le_mul' (le_refl D⁻¹) H'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul] using HH

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem shell_support_scaled_annulus {n : ℕ} (φ : SchwartzMap ℝ ℂ) (R : ℝ)
    (hR : ∀ t, φ t ≠ 0 → |t| ≤ R) {Λ r ρ : ℝ} (hΛ : 1 ≤ Λ) (hΛR : 2 * R ≤ Λ)
    (hr : 0 < r) (hρ : ρ ∈ Icc (1 : ℝ) 2) (ξ : Space n)
    (hξ : φ (Λ - (ρ * r) * ‖ξ‖) ≠ 0) :
    Real.pi / 2 ≤ ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ ∧
      ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ ≤ 4 * Real.pi := by
  have hΛ0 : 0 < Λ := by linarith
  have hphase : -R ≤ Λ - ρ * (r * ‖ξ‖) ∧ Λ - ρ * (r * ‖ξ‖) ≤ R := by
    simpa only [mul_assoc] using abs_le.mp (hR (Λ - (ρ * r) * ‖ξ‖) hξ)
  have hu : 0 ≤ r * ‖ξ‖ := mul_nonneg hr.le (norm_nonneg ξ)
  have hlo : Λ / 4 ≤ r * ‖ξ‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hρ.2 hu]
  have hhi : r * ‖ξ‖ ≤ 2 * Λ := by
    nlinarith [mul_le_mul_of_nonneg_right hρ.1 hu]
  have he : ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ = (2 * Real.pi * (r * ‖ξ‖)) / Λ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr hΛ0) hr), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    ring
  rw [he]
  constructor
  · apply (le_div_iff₀ hΛ0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.pi)]
  · apply (div_le_iff₀ hΛ0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * Real.pi)]

/-- The maximal thin-annulus estimate over all positive dilations. The
constant is independent of the radius-to-thickness ratio `Λ`. -/
theorem localSmoothing_maximalShellCycles (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) (φ : SchwartzMap ℝ ℂ) (hc : HasCompactSupport (φ : ℝ → ℂ))
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ Λ : ℝ, L ≤ Λ → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  have hradius : ∀ t, φ t ≠ 0 → |t| ≤ R := by
    intro t ht
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR (subset_closure ht)
  obtain ⟨C₀, hC₀, hlocal⟩ := localSmoothing_dyadicShellMax_of_support hls hn φ R hradius hp hε
  obtain ⟨χ, hχ, hcχ, hzeroχ, honeχ, hbandχ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 4) (b := Real.pi / 2) (c := 4 * Real.pi) (d := 8 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(5 : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (5 : ℤ) := by
    intro ξ hξ
    obtain ⟨hlo, hhi⟩ := hbandχ ξ hξ
    norm_num
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
  obtain ⟨A, hA, hLP⟩ := littlewoodPaley_annular_projection_uniform_dilation_ge_two hχ hcχ (N := 5) hband hp
  refine ⟨C₀ * A, mul_pos hC₀ hA, max 1 (2 * R), le_max_left _ _, ?_⟩
  intro Λ hΛ f
  have hΛ1 : 1 ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛR : 2 * R ≤ Λ := (le_max_right _ _).trans hΛ
  have hΛ0 : 0 < Λ := by linarith
  let Q (k : ℤ) : SchwartzMap (Space n) ℂ := annularProject χ (Λ⁻¹ * (2 : ℝ) ^ (-k)) f
  let T (k : ℤ) : Space n → ℝ≥0∞ := shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f
  have hQm (k : ℤ) : Measurable (Q k : Space n → ℂ) := (Q k).continuous.measurable
  have hTm (k : ℤ) : Measurable (T k) := measurable_shellBlockMax φ Λ (by positivity) f
  have hblock (k : ℤ) : eLpNorm (T k) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C₀ * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm (Q k) (ENNReal.ofReal p) volume := by
    have hk : 0 < (2 : ℝ) ^ (-k) := by positivity
    have hh : 0 < Λ⁻¹ * (2 : ℝ) ^ (-k) := mul_pos (inv_pos.mpr hΛ0) hk
    have hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
        φ (Λ - (ρ * (2 : ℝ) ^ (-k)) * ‖ξ‖) ≠ 0 → χ ((Λ⁻¹ * (2 : ℝ) ^ (-k)) • ((2 * Real.pi) • ξ)) = 1 := by
      intro ρ hρ ξ hξ
      obtain ⟨hlo, hhi⟩ := shell_support_scaled_annulus φ R hradius hΛ1 hΛR hk hρ ξ hξ
      exact honeχ _ hlo hhi
    have he := shellBlockMax_annularProject hχ hcχ hh φ Λ ((2 : ℝ) ^ (-k)) f hcut
    have H := eLpNorm_shellBlockMax_bound φ Λ (fun g ↦ (hlocal Λ hΛ1 hΛR g).2) hk (Q k)
    change eLpNorm (shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) (annularProject χ (Λ⁻¹ * (2 : ℝ) ^ (-k)) f)) _ _ ≤ _ at H
    rw [he] at H
    exact H
  have hsquare (s : Finset ℤ) :
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := hLP Λ⁻¹ (inv_pos.mpr hΛ0) s f
  have H := eLpNorm_iSup_le_from_square_function volume T (fun k ↦ (Q k : Space n → ℂ)) hTm hQm hp hblock hsquare
  have he : maximalShellCycles φ Λ f = fun x ↦ ⨆ k : ℤ, T k x :=
    funext (maximalShellCycles_eq_iSup_blocks φ Λ f)
  have Hfinal : eLpNorm (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C₀ * A * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [he]
    refine H.trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  exact ⟨⟨(measurable_maximalShellCycles φ Λ f).aestronglyMeasurable,
    Hfinal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, Hfinal⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem fourierInv_add_integrable {n : ℕ} {a b : Space n → ℂ}
    (ha : Integrable a) (hb : Integrable b) :
    𝓕⁻ (fun ξ ↦ a ξ + b ξ) = fun x ↦ 𝓕⁻ a x + 𝓕⁻ b x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, smul_add]
  exact integral_add (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x ha) (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x hb)

theorem fourierInv_finset_sum {n : ℕ} {I : Type*} (s : Finset I) (a : I → Space n → ℂ)
    (ha : ∀ i ∈ s, Integrable (a i)) :
    𝓕⁻ (fun ξ ↦ ∑ i ∈ s, a i ξ) = fun x ↦ ∑ i ∈ s, 𝓕⁻ (a i) x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, Finset.smul_sum]
  exact integral_finsetSum s (fun i hi ↦ OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x (ha i hi))

theorem fourierInv_const_mul {n : ℕ} (c : ℂ) (a : Space n → ℂ) :
    𝓕⁻ (fun ξ ↦ c * a ξ) = fun x ↦ c * 𝓕⁻ a x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, smul_eq_mul]
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul c _

theorem integrable_mul_of_bounded_left {n : ℕ} {a b : Space n → ℂ}
    (ha : AEStronglyMeasurable a volume) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ ξ, ‖a ξ‖ ≤ C) (hb : Integrable b) : Integrable (fun ξ ↦ a ξ * b ξ) := by
  apply (hb.norm.const_mul C).mono (ha.mul hb.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ ↦ by
    simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC, abs_norm] using
      mul_le_mul_of_nonneg_right (hbnd ξ) (norm_nonneg (b ξ))

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem fourierInv_mul_smooth_eq_convolution {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b) :
    𝓕⁻ (fun ξ ↦ a ξ * b ξ) = OAI.Analysis.Fourier.WavePackets.complexConvolution (𝓕⁻ a) (𝓕⁻ b) volume := by
  let aS : SchwartzMap (Space n) ℂ := hc.toSchwartzMap ha
  let k : SchwartzMap (Space n) ℂ := 𝓕⁻ aS
  have hk : (k : Space n → ℂ) = 𝓕⁻ a := SchwartzMap.fourierInv_coe aS
  have hFk : 𝓕 (k : Space n → ℂ) = a := by
    change (⇑(𝓕 k : SchwartzMap (Space n) ℂ)) = a
    rw [show 𝓕 k = aS from fourier_fourierInv_eq aS]
    rfl
  funext x
  have H := (OAI.Analysis.Fourier.SquareFunction.inverseFourier_smul_eq_convolve hb k.integrable x).2
  rw [hFk] at H
  simpa only [OAI.Analysis.Fourier.SquareFunction.convolveKernel, OAI.Analysis.Fourier.WavePackets.complexConvolution, smul_eq_mul, hk] using H

theorem eLpNorm_fourierInv_mul_smooth_le {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ ↦ a ξ * b ξ)) p volume ≤
      eLpNorm (𝓕⁻ a) 1 volume * eLpNorm (𝓕⁻ b) p volume := by
  rw [fourierInv_mul_smooth_eq_convolution ha hc hb]
  exact OAI.Analysis.Fourier.WavePackets.eLpNorm_complexConvolution_le
    (continuous_fourierInv_of_integrable (ha.continuous.integrable_of_hasCompactSupport hc)).aestronglyMeasurable
    (continuous_fourierInv_of_integrable hb).aestronglyMeasurable hp hpt

theorem eLpNorm_fourierInv_dilated_smooth_factor_le {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {h : ℝ} (hh : 0 < h)
    (hb : Integrable b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ ↦ a (h • ((2 * Real.pi) • ξ)) * b ξ)) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume * eLpNorm (𝓕⁻ b) p volume := by
  have ham : ContDiff ℝ ∞ (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ))) := by fun_prop
  have hcm : HasCompactSupport (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ))) :=
    (hc.comp_smul hh.ne').comp_smul (by positivity)
  have H := eLpNorm_fourierInv_mul_smooth_le ham hcm hb hp hpt
  have he : (𝓕⁻ (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ)))) =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (h • ξ)) := by
    funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  rw [he, eLpNorm_angularInverse_dilate_one (ha.continuous.integrable_of_hasCompactSupport hc) hh] at H
  exact H

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem integrable_dilatedShellSymbol {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  apply integrable_mul_of_bounded_left
    (show AEStronglyMeasurable (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖)) (volume : Measure (Space n)) from
      (φ.continuous.comp (continuous_const.sub (continuous_const.mul continuous_norm))).aestronglyMeasurable)
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 φ from by positivity)
    (fun ξ ↦ SchwartzMap.norm_le_seminorm ℝ φ _)
    (𝓕 f).integrable

theorem eLpNorm_dilatedShellCycles_le_maximal {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (dilatedShellCycles φ Λ ρ f) p volume ≤
      eLpNorm (maximalShellCycles φ Λ f) p volume := by
  apply eLpNorm_mono_enorm
  intro x
  rw [enorm_eq_self]
  exact le_iSup_of_le ⟨ρ, hρ⟩ le_rfl

theorem eLpNorm_smooth_dilatedShell_le {n : ℕ} {a : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ) *
      (φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ))) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume * eLpNorm (maximalShellCycles φ Λ f) p volume := by
  have H := eLpNorm_fourierInv_dilated_smooth_factor_le ha hc (show (0 : ℝ) < 1 by norm_num)
    (integrable_dilatedShellSymbol φ Λ ρ f) hp hpt
  simp only [one_smul] at H
  exact H.trans (mul_le_mul' le_rfl (eLpNorm_dilatedShellCycles_le_maximal φ Λ hρ f p))

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open _root_.MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def radialPartitionCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def positiveDyadicPower (δ s : ℝ) : ℝ :=
  if 0 < s then s ^ δ * (radialPartitionCutoff s - radialPartitionCutoff (2 * s)) else 0

theorem positiveDyadicPower_zero_near (δ : ℝ) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    positiveDyadicPower δ s = 0 := by
  have h1 : radialPartitionCutoff s = 1 := radialPartitionCutoff.one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using
      hs.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have h2 : radialPartitionCutoff (2 * s) = 1 := radialPartitionCutoff.one_of_mem_closedBall (by
    simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  simp [positiveDyadicPower, h1, h2]

theorem positiveDyadicPower_zero_far (δ : ℝ) {s : ℝ} (hs : 2 ≤ |s|) :
    positiveDyadicPower δ s = 0 := by
  have h1 : radialPartitionCutoff s = 0 := radialPartitionCutoff.zero_of_le_dist (by
    simpa only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using hs)
  have h2 : radialPartitionCutoff (2 * s) = 0 := radialPartitionCutoff.zero_of_le_dist (by
    simp only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  simp [positiveDyadicPower, h1, h2]

theorem contDiff_positiveDyadicPower (δ : ℝ) : ContDiff ℝ ∞ (positiveDyadicPower δ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : 0 < s
  · have h : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ δ *
        (radialPartitionCutoff t - radialPartitionCutoff (2 * t))) s :=
      (Real.contDiffAt_rpow_const_of_ne hs.ne').mul
        (radialPartitionCutoff.contDiff.contDiffAt.sub
          (radialPartitionCutoff.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    change 0 < t at ht
    simp only [positiveDyadicPower, ite_eq_left ht]
  · have h : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) s := contDiffAt_const
    apply h.congr_of_eventuallyEq
    by_cases hs' : s < 0
    · filter_upwards [isOpen_Iio.mem_nhds hs'] with t ht
      change t < 0 at ht
      simp only [positiveDyadicPower, ite_eq_right (not_lt.mpr ht.le)]
    · have he : s = 0 := by linarith
      subst s
      filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      apply positiveDyadicPower_zero_near
      exact le_of_lt (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)

theorem hasCompactSupport_positiveDyadicPower (δ : ℝ) : HasCompactSupport (positiveDyadicPower δ) := by
  apply (isCompact_closedBall (0 : ℝ) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro s hs
  simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra h
  exact hs (positiveDyadicPower_zero_far δ (le_of_lt (lt_of_not_ge h)))

theorem hasCompactSupport_complexDyadicPower (δ : ℝ) :
    HasCompactSupport (fun s ↦ (positiveDyadicPower δ s : ℂ)) := by
  change IsCompact (tsupport (fun s ↦ (positiveDyadicPower δ s : ℂ)))
  have he : (Function.support (fun s ↦ (positiveDyadicPower δ s : ℂ))) =
      Function.support (positiveDyadicPower δ) := by
    ext s
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero]
  change IsCompact (closure (Function.support (fun s ↦ (positiveDyadicPower δ s : ℂ))))
  rw [he]
  exact hasCompactSupport_positiveDyadicPower δ

def dyadicPowerProfile (δ : ℝ) : SchwartzMap ℝ ℂ :=
  (hasCompactSupport_complexDyadicPower δ).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_positiveDyadicPower δ))

theorem dyadicPowerProfile_apply (δ s : ℝ) :
    dyadicPowerProfile δ s = (positiveDyadicPower δ s : ℂ) := rfl

theorem hasCompactSupport_dyadicPowerProfile (δ : ℝ) :
    HasCompactSupport (dyadicPowerProfile δ : ℝ → ℂ) := by
  change HasCompactSupport (fun s ↦ (positiveDyadicPower δ s : ℂ))
  exact hasCompactSupport_complexDyadicPower δ

theorem dyadicPower_term (δ : ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ j * s) =
      s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ j * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (j + 1) * s)) := by
  have hj : 0 < (2 : ℝ) ^ j := by positivity
  rw [positiveDyadicPower, ite_eq_left (mul_pos hj hs), Real.mul_rpow hj.le hs.le]
  have he : 2 * ((2 : ℝ) ^ j * s) = (2 : ℝ) ^ (j + 1) * s := by rw [pow_succ]; ring
  rw [he]
  calc
    _ = (((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ δ) *
        (s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ j * s) -
          radialPartitionCutoff ((2 : ℝ) ^ (j + 1) * s))) := by ring
    _ = _ := by rw [← Real.rpow_add hj, neg_add_cancel, Real.rpow_zero, one_mul]

theorem dyadicPower_partial_sum (δ : ℝ) {s : ℝ} (hs : 0 < s) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) =
      s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ J * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, dyadicPower_term δ hs]
    rw [show J + (N + 1) = J + N + 1 by omega]
    ring

theorem dyadicPower_partial_sum_all {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) =
      (max s 0) ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ J * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s)) := by
  by_cases hs : 0 < s
  · simpa only [max_eq_left hs.le] using dyadicPower_partial_sum δ hs J N
  · have hs' : s ≤ 0 := le_of_not_gt hs
    have he (j : ℕ) : positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) = 0 := by
      have hn : (2 : ℝ) ^ (J + j) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs'
      simp only [positiveDyadicPower, ite_eq_right (not_lt.mpr hn)]
    simp only [he, mul_zero, Finset.sum_const_zero, max_eq_right hs', Real.zero_rpow hδ.ne', zero_mul]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open Set Metric Filter _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem contDiffAt_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : Space n} (hξ : ‖ξ‖ ≠ 1) :
    ContDiffAt ℝ ∞ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1) ξ := by
  rcases lt_or_gt_of_ne hξ with hin | hout
  · have hbase : (1 : ℝ) - ‖ξ‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ξ]
    have H : ContDiffAt ℝ ∞ (fun y : Space n ↦ (1 - ‖y‖ ^ 2) ^ δ) ξ :=
      (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).rpow_const_of_ne hbase
    apply H.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hin] with y hy
    change ‖y‖ < 1 at hy
    have hb : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_left hb]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hout] with y hy
    change 1 < ‖y‖ at hy
    have hb : 1 - ‖y‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg y]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_right hb, Real.zero_rpow hδ.ne']

def brInteriorReal {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) : ℝ :=
  OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ * (1 - radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)))

theorem two_pow_ge_four {J : ℕ} (hJ : 2 ≤ J) : (4 : ℝ) ≤ 2 ^ J := by
  calc
    (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hJ

theorem contDiff_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) : ContDiff ℝ ∞ (brInteriorReal (n := n) δ J) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hzero : ξ = 0
  · subst ξ
    have H := contDiffAt_bochnerRieszSymbol_unit (n := n) hδ (ξ := 0) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    apply H.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Space n) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have hy' : ‖y‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hy
    have harg : 2 ≤ (2 : ℝ) ^ J * (1 - ‖y‖) := by
      nlinarith [two_pow_ge_four hJ, norm_nonneg y]
    have hz : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖y‖)) = 0 :=
      radialPartitionCutoff.zero_of_le_dist (by
        simpa only [radialPartitionCutoff, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ J * (1 - ‖y‖))] using harg)
    simp only [brInteriorReal, hz, sub_zero, mul_one]
  · by_cases hunit : ‖ξ‖ = 1
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hcont : Continuous (fun y : Space n ↦ |(2 : ℝ) ^ J * (1 - ‖y‖)|) := by fun_prop
      have hlt : |(2 : ℝ) ^ J * (1 - ‖ξ‖)| < 1 := by simp [hunit]
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with y hy
      change |(2 : ℝ) ^ J * (1 - ‖y‖)| < 1 at hy
      have ho : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖y‖)) = 1 :=
        radialPartitionCutoff.one_of_mem_closedBall (by
          simpa only [radialPartitionCutoff, mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hy.le)
      simp only [brInteriorReal, ho, sub_self, mul_zero]
    · exact (contDiffAt_bochnerRieszSymbol_unit hδ hunit).mul
        (contDiffAt_const.sub (radialPartitionCutoff.contDiff.contDiffAt.comp ξ
          (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_norm ℝ hzero)))))

theorem hasCompactSupport_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    HasCompactSupport (brInteriorReal (n := n) δ J) := by
  apply (isCompact_closedBall (0 : Space n) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro ξ hξ
  simp only [mem_closedBall, dist_zero_right]
  by_contra h
  have hn : 1 < ‖ξ‖ := lt_of_not_ge h
  have hb : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg ξ]
  exact hξ (by simp only [brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_right hb,
    Real.zero_rpow hδ.ne', zero_mul])

def brExteriorSymbol {n : ℕ} (δ : ℝ) (χ : Space n → ℂ) (ξ : Space n) : ℂ :=
  χ ξ * ((1 + ‖ξ‖) ^ δ : ℝ)

theorem contDiff_brExteriorSymbol {n : ℕ} (δ : ℝ) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ContDiff ℝ ∞ (brExteriorSymbol δ χ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hs : ξ ∈ tsupport χ
  · have hξ : ξ ≠ 0 := by intro h; subst ξ; exact hzero hs
    have hpos : 0 < 1 + ‖ξ‖ := by positivity
    exact hχ.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const.add (contDiffAt_norm ℝ hξ)).rpow_const_of_ne hpos.ne'))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
    simp only [brExteriorSymbol, hy, Pi.zero_apply, zero_mul]

theorem hasCompactSupport_brExteriorSymbol {n : ℕ} (δ : ℝ) {χ : Space n → ℂ}
    (hc : HasCompactSupport χ) : HasCompactSupport (brExteriorSymbol δ χ) := hc.mul_right

theorem radialCutoff_support_annulus {n : ℕ} {J : ℕ} (hJ : 2 ≤ J) {ξ : Space n}
    (hξ : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) ≠ 0) :
    1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 := by
  have hm : (2 : ℝ) ^ J * (1 - ‖ξ‖) ∈ Function.support radialPartitionCutoff := hξ
  rw [radialPartitionCutoff.support_eq] at hm
  have ha : |(2 : ℝ) ^ J * (1 - ‖ξ‖)| < 2 := by
    simpa only [radialPartitionCutoff, mem_ball, dist_zero_right, Real.norm_eq_abs] using hm
  have hs := abs_lt.mp ha
  have hpow := two_pow_ge_four hJ
  constructor <;> nlinarith [norm_nonneg ξ]

theorem bochnerRieszSymbol_unit_factor {n : ℕ} (δ : ℝ) (ξ : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ = (1 + ‖ξ‖) ^ δ * (max (1 - ‖ξ‖) 0) ^ δ := by
  have hbase : max (1 - ‖ξ‖ ^ 2) 0 = (1 + ‖ξ‖) * max (1 - ‖ξ‖) 0 := by
    by_cases h : ‖ξ‖ ≤ 1
    · rw [max_eq_left (by nlinarith [norm_nonneg ξ]), max_eq_left (by linarith)]
      ring
    · have hn : 1 < ‖ξ‖ := lt_of_not_ge h
      rw [max_eq_right (by nlinarith [norm_nonneg ξ]), max_eq_right (by linarith), mul_zero]
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, hbase]
  exact Real.mul_rpow (by positivity) (le_max_right _ _)

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open Set Metric Filter _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem bochnerRieszSymbol_unit_mem_Icc {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ξ : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ ∈ Icc (0 : ℝ) 1 := by
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, mem_Icc]
  have h0 : 0 ≤ max (1 - ‖ξ‖ ^ 2) 0 := le_max_right _ _
  have h1 : max (1 - ‖ξ‖ ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)
  exact ⟨Real.rpow_nonneg h0 _, Real.rpow_le_one h0 h1 hδ⟩

theorem brInteriorReal_mem_Icc {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (J : ℕ) (ξ : Space n) :
    brInteriorReal δ J ξ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := bochnerRieszSymbol_unit_mem_Icc hδ ξ
  have hc0 : 0 ≤ radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) := radialPartitionCutoff.nonneg
  have hc1 : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) ≤ 1 := radialPartitionCutoff.le_one
  constructor
  · exact mul_nonneg h0 (sub_nonneg.mpr hc1)
  · dsimp only [brInteriorReal]
    nlinarith

theorem eventually_brInteriorReal_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) (ξ : Space n) :
    ∀ᶠ N : ℕ in atTop, brInteriorReal δ (J + N) ξ = OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ := by
  by_cases hunit : ‖ξ‖ = 1
  · exact Eventually.of_forall (fun N ↦ by
      simp only [brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, hunit, one_pow, sub_self,
        max_self, Real.zero_rpow hδ.ne', zero_mul])
  · have hs : 0 < |1 - ‖ξ‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hunit))
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 / |1 - ‖ξ‖|) (by norm_num : (1 : ℝ) < 2)
    filter_upwards [eventually_ge_atTop M] with N hN
    have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (J + N) := pow_le_pow_right₀ (by norm_num) (by omega)
    have harg : 2 ≤ |(2 : ℝ) ^ (J + N) * (1 - ‖ξ‖)| := by
      rw [abs_mul, abs_of_pos (pow_pos (by norm_num) _)]
      exact ((div_lt_iff₀ hs).mp hM).le.trans (mul_le_mul_of_nonneg_right hpow hs.le)
    have hz : radialPartitionCutoff ((2 : ℝ) ^ (J + N) * (1 - ‖ξ‖)) = 0 :=
      radialPartitionCutoff.zero_of_le_dist (by
        simpa only [radialPartitionCutoff, dist_zero_right, Real.norm_eq_abs] using harg)
    simp only [brInteriorReal, hz, sub_zero, mul_one]

theorem tendsto_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) (ξ : Space n) :
    Tendsto (fun N : ℕ ↦ brInteriorReal δ (J + N) ξ) atTop (𝓝 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_brInteriorReal_eq hδ J ξ] with N hN
  exact hN.symm

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open Set Metric Filter _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem exterior_times_radial_cutoff {n : ℕ} (δ : ℝ) {J : ℕ} (hJ : 2 ≤ J)
    {χ : Space n → ℂ} (hχ : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1) (ξ : Space n) :
    brExteriorSymbol δ χ ξ * (((max (1 - ‖ξ‖) 0) ^ δ *
      radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖))) : ℝ) =
      ((OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ * radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖))) : ℝ) := by
  by_cases hz : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) = 0
  · simp only [hz, mul_zero, Complex.ofReal_zero]
  · obtain ⟨hlo, hhi⟩ := radialCutoff_support_annulus hJ hz
    rw [brExteriorSymbol, hχ ξ hlo hhi, one_mul, bochnerRieszSymbol_unit_factor]
    simp only [Complex.ofReal_mul]
    ring

theorem bochnerRiesz_symbol_finite_partition {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {χ : Space n → ℂ}
    (hχ : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1) (N : ℕ) (ξ : Space n) :
    (brInteriorReal δ J ξ : ℂ) +
      ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
        dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖)) =
      (brInteriorReal δ (J + N) ξ : ℂ) := by
  have hs : (∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
        dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖))) =
      brExteriorSymbol δ χ ξ *
        ((∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) *
          positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖))) : ℝ) := by
    simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, dyadicPowerProfile_apply]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs, dyadicPower_partial_sum_all hδ]
  rw [mul_sub, Complex.ofReal_sub, mul_sub]
  rw [exterior_times_radial_cutoff δ hJ hχ,
    exterior_times_radial_cutoff δ (show 2 ≤ J + N by omega) hχ]
  simp only [brInteriorReal, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open FourierTransform
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem bochnerRieszSymbol_nonneg {n : ℕ} (δ R : ℝ) (ξ : Space n) :
    0 ≤ OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ξ :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem bochnerRieszSymbol_le_one {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (ξ : Space n) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ξ ≤ 1 := by
  apply Real.rpow_le_one (le_max_right _ _) _ hδ
  exact max_le (by nlinarith [sq_nonneg (‖ξ‖ / R)]) zero_le_one

theorem continuous_bochnerRieszSymbol {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) δ R) := by
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
  exact (Real.continuous_rpow_const hδ).comp (by fun_prop)

/-- The angular-frequency symbol in the cycles-frequency coordinate used by mathlib. -/
def bochnerRieszCyclesSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℂ :=
  OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ((2 * Real.pi) • ξ)

theorem measurable_bochnerRieszCyclesSymbol {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) : AEStronglyMeasurable (bochnerRieszCyclesSymbol (n := n) δ R) volume := by
  apply Continuous.aestronglyMeasurable
  exact Complex.continuous_ofReal.comp
    ((continuous_bochnerRieszSymbol hδ R).comp (by fun_prop))

theorem norm_bochnerRieszCyclesSymbol_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (ξ : Space n) : ‖bochnerRieszCyclesSymbol δ R ξ‖ ≤ 1 := by
  rw [bochnerRieszCyclesSymbol, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bochnerRieszSymbol_nonneg _ _ _)]
  exact bochnerRieszSymbol_le_one hδ _ _

theorem bochnerRiesz_eq_fourierInv {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f =
      𝓕⁻ (fun ξ ↦ bochnerRieszCyclesSymbol δ R ξ * 𝓕 f ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply congrArg (fun g : Space n → ℂ ↦ 𝓕⁻ g x)
  funext ξ
  simp only [OAI.Analysis.Fourier.Wave.angularFourier_scaled, bochnerRieszCyclesSymbol, Complex.real_smul]

theorem integrable_bochnerRieszSymbol_mul {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (g : Space n → ℂ) (hg : Integrable g) :
    Integrable (fun ξ ↦ bochnerRieszCyclesSymbol δ R ξ * g ξ) := by
  apply hg.norm.mono'
  · exact (measurable_bochnerRieszCyclesSymbol hδ R).mul hg.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      simpa only [norm_mul, one_mul] using
        mul_le_mul_of_nonneg_right (norm_bochnerRieszCyclesSymbol_le hδ R ξ) (norm_nonneg (g ξ))

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Filter
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

def brInteriorSymbol {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) : ℂ :=
  brInteriorReal δ J ξ

theorem contDiff_brInteriorSymbol {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {J : ℕ} (hJ : 2 ≤ J) :
    ContDiff ℝ ∞ (brInteriorSymbol (n := n) δ J) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_brInteriorReal hδ hJ)

theorem hasCompactSupport_brInteriorSymbol {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    HasCompactSupport (brInteriorSymbol (n := n) δ J) := by
  have he : tsupport (brInteriorSymbol (n := n) δ J) = tsupport (brInteriorReal (n := n) δ J) := by
    apply congrArg (closure : Set (Space n) → Set (Space n))
    ext ξ
    simp [Function.mem_support, brInteriorSymbol]
  unfold HasCompactSupport
  rw [he]
  exact hasCompactSupport_brInteriorReal hδ J

theorem integrable_smooth_cycles_mul {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b) :
    Integrable (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ) * b ξ) := by
  let aS : SchwartzMap (Space n) ℂ := hc.toSchwartzMap ha
  apply integrable_mul_of_bounded_left
    (show AEStronglyMeasurable (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ)) (volume : Measure (Space n)) from
      (show Continuous (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ)) from by fun_prop).aestronglyMeasurable)
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 aS from by positivity)
    (fun ξ ↦ SchwartzMap.norm_le_seminorm ℝ aS _) hb

def brInteriorCycles {n : ℕ} (δ : ℝ) (J : ℕ) (f : SchwartzMap (Space n) ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ brInteriorSymbol δ J ((2 * Real.pi) • ξ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ)

def brShellPacket {n : ℕ} (δ : ℝ) (χ : Space n → ℂ) (j : ℕ)
    (f : SchwartzMap (Space n) ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ brExteriorSymbol δ χ ((2 * Real.pi) • ξ) *
    (dyadicPowerProfile δ ((2 : ℝ) ^ j - (2 * Real.pi * (2 : ℝ) ^ j) * ‖ξ‖) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ))

theorem bochnerRiesz_unit_fourierInv {n : ℕ} (δ : ℝ) (f : SchwartzMap (Space n) ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f = 𝓕⁻ (fun ξ : Space n ↦
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ((2 * Real.pi) • ξ) : ℂ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  rw [Complex.real_smul, OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  rfl

theorem brInteriorCycles_finite_partition {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : 0 ∉ tsupport χ)
    (hone : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1)
    (N : ℕ) (f : SchwartzMap (Space n) ℂ) :
    brInteriorCycles δ (J + N) f = fun x ↦ brInteriorCycles δ J f x +
      ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x := by
  have ha := contDiff_brExteriorSymbol δ hχ hzero
  have hca := hasCompactSupport_brExteriorSymbol δ hc
  let b (j : ℕ) (ξ : Space n) : ℂ := brExteriorSymbol δ χ ((2 * Real.pi) • ξ) *
    (dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) - (2 * Real.pi * (2 : ℝ) ^ (J + j)) * ‖ξ‖) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ)
  have hb (j : ℕ) : Integrable (b j) :=
    integrable_smooth_cycles_mul ha hca (integrable_dilatedShellSymbol _ _ _ f)
  have he : (fun ξ : Space n ↦ brInteriorSymbol δ (J + N) ((2 * Real.pi) • ξ) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ) = fun ξ ↦
      brInteriorSymbol δ J ((2 * Real.pi) • ξ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ +
        ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * b j ξ := by
    funext ξ
    rw [brInteriorSymbol, ← bochnerRiesz_symbol_finite_partition hδ hJ hone N]
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [show (2 : ℝ) ^ (J + j) * (1 - 2 * Real.pi * ‖ξ‖) =
      (2 : ℝ) ^ (J + j) - (2 * Real.pi * (2 : ℝ) ^ (J + j)) * ‖ξ‖ by ring]
    ring
  change 𝓕⁻ _ = _
  rw [he, fourierInv_add_integrable
    (integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable)
    (integrable_finsetSum _ (fun j _ ↦ (hb j).const_mul _)),
    fourierInv_finset_sum _ _ (fun j _ ↦ (hb j).const_mul _)]
  simp_rw [fourierInv_const_mul]
  rfl

theorem continuous_brInteriorCycles {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) :
    Continuous (brInteriorCycles δ J f) :=
  continuous_fourierInv_of_integrable (integrable_smooth_cycles_mul
    (contDiff_brInteriorSymbol hδ hJ) (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable)

theorem continuous_bochnerRiesz_schwartz {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (f : SchwartzMap (Space n) ℂ) : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) := by
  rw [bochnerRiesz_eq_fourierInv]
  exact continuous_fourierInv_of_integrable (integrable_bochnerRieszSymbol_mul hδ R
    (⇑(𝓕 f : SchwartzMap (Space n) ℂ)) (𝓕 f).integrable)

theorem tendsto_brInteriorCycles {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦ brInteriorCycles δ (J + N) f x) atTop (𝓝 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x)) := by
  rw [bochnerRiesz_unit_fourierInv]
  refine tendsto_fourierInv_bounded_symbols
    (m := fun N ξ ↦ brInteriorSymbol δ (J + N) ((2 * Real.pi) • ξ))
    (C := 1) ?_ ?_ (𝓕 f).integrable ?_ x
  · intro N
    apply Continuous.aestronglyMeasurable
    exact (contDiff_brInteriorSymbol hδ (show 2 ≤ J + N by omega)).continuous.comp
      (show Continuous (fun ξ : Space n ↦ (2 * Real.pi) • ξ) from by fun_prop)
  · intro N ξ
    rw [brInteriorSymbol, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (brInteriorReal_mem_Icc hδ.le (J + N) _).1]
    exact (brInteriorReal_mem_Icc hδ.le (J + N) _).2
  · intro ξ
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_brInteriorReal hδ J ((2 * Real.pi) • ξ))

theorem eLpNorm_brInteriorCycles_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (brInteriorCycles δ J f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (brInteriorSymbol (n := n) δ J)) 1 volume * eLpNorm f p volume := by
  have H := eLpNorm_frequencyHalfWave_zero_le
    (contDiff_brInteriorSymbol hδ hJ).continuous (hasCompactSupport_brInteriorSymbol hδ J)
    (show (0 : ℝ) < 1 by norm_num) f.integrable hp hpt
  rw [frequencyHalfWave_zero_eq_fourierInv] at H
  rw [← SchwartzMap.fourier_coe] at H
  simpa only [one_smul, brInteriorCycles, SchwartzMap.fourier_coe] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
/-! Differentiating positive-part powers across their support boundary. -/

open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

def positivePower (p x : ℝ) : ℝ := (max x 0) ^ p

theorem continuous_positivePower {p : ℝ} (hp : 0 ≤ p) : Continuous (positivePower p) := by
  exact (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp)

theorem hasDerivAt_positivePower_of_ne {p x : ℝ} (hp : 1 < p) (hx : x ≠ 0) :
    HasDerivAt (positivePower p) (p * positivePower (p - 1) x) x := by
  rcases lt_or_gt_of_ne hx with hn | hn
  · have H : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (p * positivePower (p - 1) x) x := by
      simpa only [positivePower, max_eq_right hn.le, Real.zero_rpow (by linarith : p - 1 ≠ 0),
        mul_zero] using hasDerivAt_const x (0 : ℝ)
    apply H.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp only [positivePower, max_eq_right (le_of_lt hy), Real.zero_rpow (by linarith : p ≠ 0)]
  · have H : HasDerivAt (fun y : ℝ => y ^ p) (p * positivePower (p - 1) x) x := by
      simpa only [positivePower, max_eq_left hn.le] using
        (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx))
    apply H.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hn] with y hy
    simp only [positivePower, max_eq_left (le_of_lt hy)]

theorem hasDerivAt_positivePower {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (positivePower p) (p * positivePower (p - 1) x) x := by
  by_cases hx : x = 0
  · subst x
    apply hasDerivAt_of_hasDerivAt_of_ne (fun y hy => hasDerivAt_positivePower_of_ne hp hy)
    · exact (continuous_positivePower (by linarith)).continuousAt
    · exact (continuous_const.mul (continuous_positivePower (by linarith))).continuousAt
  · exact hasDerivAt_positivePower_of_ne hp hx

theorem contDiff_positivePower {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (positivePower p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_positivePower hp x).differentiableAt, ?_⟩
  have hd : deriv (positivePower p) = fun x => p * positivePower (p - 1) x :=
    funext (fun x => (hasDerivAt_positivePower hp x).deriv)
  rw [hd]
  exact continuous_const.mul (continuous_positivePower (by linarith))

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The compact Bochner--Riesz weight and its first derivative. -/

open _root_.MeasureTheory Metric Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem bochnerRieszSymbol_unit_eq_positivePower {n : ℕ} (p : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x = positivePower p (1 - ‖x‖ ^ 2) := by
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, positivePower, div_one]

theorem bochnerRieszSymbol_unit_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    {x : Space n} (hx : 1 ≤ ‖x‖) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x = 0 := by
  rw [bochnerRieszSymbol_unit_eq_positivePower]
  have hbase : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
  simp only [positivePower, max_eq_right hbase, Real.zero_rpow hp.ne']

theorem hasCompactSupport_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 0 < p) :
    HasCompactSupport (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1)
  intro x hx
  apply bochnerRieszSymbol_unit_zero hp
  have h : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  exact h.le

theorem integrable_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 0 < p) :
    Integrable (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) :=
  (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1).integrable_of_hasCompactSupport
    (hasCompactSupport_bochnerRieszSymbol_unit hp)

theorem contDiff_one_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) := by
  have hs : ContDiff ℝ 1 (fun x : Space n => (1 : ℝ) - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have H := (contDiff_positivePower hp).comp hs
  simpa only [Function.comp_def, ← bochnerRieszSymbol_unit_eq_positivePower] using H

theorem hasFDerivAt_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Space n) :
    HasFDerivAt (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1)
      ((-2 * p * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p - 1) 1 x) • innerSL ℝ x) x := by
  have H := (hasDerivAt_positivePower hp (1 - ‖x‖ ^ 2)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1)
  have hfun : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1 =
      positivePower p ∘ fun x : Space n => 1 - ‖x‖ ^ 2 := by
    funext y
    exact bochnerRieszSymbol_unit_eq_positivePower p y
  rw [hfun]
  refine H.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, neg_apply, ← bochnerRieszSymbol_unit_eq_positivePower]
  ring

theorem fderiv_bochnerRieszSymbol_unit_apply {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x v : Space n) :
    fderiv ℝ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x v =
      -2 * p * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p - 1) 1 x * inner ℝ x v := by
  rw [(hasFDerivAt_bochnerRieszSymbol_unit hp x).fderiv]
  rfl

theorem bochnerRieszSymbol_succ {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 x =
      (1 - ‖x‖ ^ 2) * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x := by
  by_cases hx : ‖x‖ < 1
  · have hbase : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_left hbase.le,
      Real.rpow_add hbase, Real.rpow_one]
    ring
  · rw [bochnerRieszSymbol_unit_zero (by linarith : 0 < p + 1) (le_of_not_gt hx),
      bochnerRieszSymbol_unit_zero hp (le_of_not_gt hx), mul_zero]

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Radial Fourier kernels of continuous weights on the unit ball. -/

open _root_.MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

def unitBallVolume (n : ℕ) : Measure (Space n) :=
  volume.restrict (closedBall 0 1)

theorem integrable_unitBallVolume {n : ℕ} {w : Space n → ℝ} (hw : Continuous w) :
    Integrable w (unitBallVolume n) :=
  hw.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)

theorem ae_unitBall_inner_bound {n : ℕ} (v : Space n) :
    ∀ᵐ ξ ∂unitBallVolume n, |inner ℝ v ξ| ≤ ‖v‖ := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space n)))
    measurableSet_closedBall] with ξ hξ
  have hnorm : ‖ξ‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hξ
  exact (abs_real_inner_le_norm v ξ).trans (by nlinarith [norm_nonneg v])

theorem measurePreserving_unitBall_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving e (unitBallVolume n) (unitBallVolume n) := by
  have he : e ⁻¹' closedBall (0 : Space n) 1 = closedBall 0 1 := by
    ext x
    simp only [mem_preimage, mem_closedBall, dist_zero_right, e.norm_map]
  simpa only [unitBallVolume, he] using e.measurePreserving.restrict_preimage
    (s := closedBall 0 1) measurableSet_closedBall

def ballCosineKernel {n : ℕ} (w : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ ξ, w ξ * Real.cos (inner ℝ x ξ) ∂unitBallVolume n

def ballCosineLineDeriv {n : ℕ} (w : Space n → ℝ) (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ξ, -(w ξ * inner ℝ v ξ) * Real.sin (inner ℝ (x + t • v) ξ) ∂unitBallVolume n

def ballCosineLineSecond {n : ℕ} (w : Space n → ℝ) (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ξ, -(w ξ * (inner ℝ v ξ) ^ 2) * Real.cos (inner ℝ (x + t • v) ξ) ∂unitBallVolume n

theorem ballCosineKernel_orthogonal {n : ℕ} {w : Space n → ℝ}
    (hw : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    (e : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    ballCosineKernel w (e x) = ballCosineKernel w x := by
  have H := (measurePreserving_unitBall_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ξ => w ξ * Real.cos (inner ℝ (e x) ξ))
  simpa only [ballCosineKernel, e.inner_map_map, hw] using H.symm

theorem ballCosineKernel_radial {n : ℕ} {w : Space n → ℝ}
    (hw : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v : Space n} (hv : ‖v‖ = 1) (x : Space n) :
    ballCosineKernel w x = ballCosineKernel w (‖x‖ • v) := by
  have hn : ‖x‖ = ‖‖x‖ • v‖ := by simp only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x), hv, mul_one]
  let e : Space n ≃ₗᵢ[ℝ] Space n := (ℝ ∙ (x - ‖x‖ • v))ᗮ.reflection
  have he : e x = ‖x‖ • v := Submodule.reflection_sub hn
  rw [← he]
  exact (ballCosineKernel_orthogonal hw e x).symm

theorem hasDerivAt_ballCosineLine {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (x v : Space n) (t : ℝ) :
    HasDerivAt (fun s => ballCosineKernel w (x + s • v))
      (ballCosineLineDeriv w x v t) t := by
  have H := hasDerivAt_cosineIntegral (integrable_unitBallVolume hw)
    (a := fun ξ => inner ℝ x ξ) (b := fun ξ => inner ℝ v ξ)
    (by fun_prop) (by fun_prop) (ae_unitBall_inner_bound v) t
  simpa only [ballCosineKernel, ballCosineLineDeriv, inner_add_left, neg_mul,
    real_inner_smul_left] using H

theorem hasDerivAt_ballCosineLineDeriv {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (x v : Space n) (t : ℝ) :
    HasDerivAt (ballCosineLineDeriv w x v) (ballCosineLineSecond w x v t) t := by
  have hi : Integrable (fun ξ => -(w ξ * inner ℝ v ξ)) (unitBallVolume n) :=
    integrable_unitBallVolume (by fun_prop)
  have H := hasDerivAt_sineIntegral hi
    (a := fun ξ => inner ℝ x ξ) (b := fun ξ => inner ℝ v ξ)
    (by fun_prop) (by fun_prop) (ae_unitBall_inner_bound v) t
  refine (H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [ballCosineLineDeriv, inner_add_left, real_inner_smul_left]
  · apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [inner_add_left, real_inner_smul_left]
    ring

theorem ballCosine_transverse_deriv {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (hrot : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v z : Space n} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hvz : inner ℝ v z = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ballCosineLineDeriv w (r • v) z t =
      ballCosineLineDeriv w 0 v (radialTransverseCurve r t) * (t / radialTransverseCurve r t) := by
  have ha : HasDerivAt (fun s => ballCosineKernel w (s • v))
      (ballCosineLineDeriv w 0 v (radialTransverseCurve r t)) (radialTransverseCurve r t) := by
    simpa only [zero_add] using hasDerivAt_ballCosineLine hw 0 v (radialTransverseCurve r t)
  have H := ha.comp t (hasDerivAt_radialTransverseCurve hr t)
  apply (hasDerivAt_ballCosineLine hw (r • v) z t).unique
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext s
  rw [ballCosineKernel_radial hrot hv, norm_orthogonal_line hv hz hvz]
  rfl

theorem ballCosine_transverse_second {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (hrot : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v z : Space n} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hvz : inner ℝ v z = 0)
    {r : ℝ} (hr : 0 < r) :
    ballCosineLineSecond w (r • v) z 0 = ballCosineLineDeriv w 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr (hasDerivAt_ballCosineLineDeriv hw 0 v r)
  apply (hasDerivAt_ballCosineLineDeriv hw (r • v) z 0).unique
  have he : ballCosineLineDeriv w (r • v) z =
      (fun t => ballCosineLineDeriv w 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact ballCosine_transverse_deriv hw hrot hv hz hvz hr t
  rw [he]
  exact H

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Integration by parts for the compact Bochner--Riesz weight. -/

open _root_.MeasureTheory Metric Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem integral_bochnerRiesz_mul_eq_ball {n : ℕ} {p : ℝ} (hp : 0 < p)
    (f : Space n → ℝ) :
    (∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * f ξ) =
      ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * f ξ ∂unitBallVolume n := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hn : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  rw [bochnerRieszSymbol_unit_zero hp hn.le, zero_mul]

theorem integral_mul_fderiv_compact_real {n : ℕ} {K f : Space n → ℝ}
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (v : Space n) :
    (∫ y, K y * fderiv ℝ f y v) = -∫ y, fderiv ℝ K y v * f y := by
  have hDK : Continuous (fun y => fderiv ℝ K y v) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDK.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    ((hK.continuous.mul hDf).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ v).mul_left)
    ((hK.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    (fun y _ => hK.differentiable one_ne_zero y) (fun y _ => hf.differentiable one_ne_zero y)

theorem fderiv_sine_inner_unit {n : ℕ} {v : Space n} (hv : ‖v‖ = 1)
    (r : ℝ) (y : Space n) :
    fderiv ℝ (fun z => Real.sin (inner ℝ (r • v) z)) y v =
      r * Real.cos (inner ℝ (r • v) y) := by
  have H := ((innerSL ℝ (r • v)).hasFDerivAt (x := y)).sin
  change HasFDerivAt (fun z => Real.sin (inner ℝ (r • v) z))
    (Real.cos (inner ℝ (r • v) y) • innerSL ℝ (r • v)) y at H
  rw [H.fderiv]
  change Real.cos (inner ℝ (r • v) y) * inner ℝ (r • v) v = _
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  ring

theorem bochnerRiesz_ball_integration_by_parts {n : ℕ} {p : ℝ} (hp : 0 < p)
    {v : Space n} (hv : ‖v‖ = 1) (r : ℝ) :
    r * ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • v) =
      -2 * (p + 1) * ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r := by
  have hp1 : 1 < p + 1 := by linarith
  have hK : ContDiff ℝ 1 (fun y : Space n => Real.sin (inner ℝ (r • v) y)) :=
    (innerSL ℝ (r • v)).contDiff.sin
  have H := integral_mul_fderiv_compact_real hK (contDiff_one_bochnerRieszSymbol_unit hp1)
    (hasCompactSupport_bochnerRieszSymbol_unit (by linarith : 0 < p + 1)) v
  simp_rw [fderiv_bochnerRieszSymbol_unit_apply hp1, fderiv_sine_inner_unit hv,
    show p + 1 - 1 = p by ring] at H
  have hleft : (fun y : Space n => Real.sin (inner ℝ (r • v) y) *
      (-2 * (p + 1) * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y * inner ℝ y v)) =
      (fun y => (2 * (p + 1)) * (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y *
        (-(inner ℝ v y) * Real.sin (inner ℝ (r • v) y)))) := by
    funext y
    rw [real_inner_comm y v]
    ring
  have hright : (fun y : Space n => (r * Real.cos (inner ℝ (r • v) y)) *
      OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 y) =
      (fun y => r * (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 y *
        Real.cos (inner ℝ (r • v) y))) := by funext y; ring
  rw [hleft, hright, integral_const_mul, integral_const_mul,
    integral_bochnerRiesz_mul_eq_ball hp,
    integral_bochnerRiesz_mul_eq_ball (by linarith : 0 < p + 1)] at H
  have hg : (∫ y, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y *
      (-(inner ℝ v y) * Real.sin (inner ℝ (r • v) y)) ∂unitBallVolume n) =
      ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r := by
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [zero_add]
    ring
  rw [hg] at H
  change 2 * (p + 1) * ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r =
    -(r * ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • v)) at H
  linarith

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The exact radial Bessel equation for the Bochner--Riesz kernel. -/

open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem bochnerRiesz_ball_trace {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (x : Space n) :
    ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) x =
      ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x +
        ∑ j, ballCosineLineSecond (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x (b j) 0 := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hi (j : Fin n) : Integrable (fun ξ => -(w ξ * (inner ℝ (b j) ξ) ^ 2) *
      Real.cos (inner ℝ x ξ)) (unitBallVolume n) := integrable_unitBallVolume (by fun_prop)
  change _ = ballCosineKernel w x + ∑ j, ballCosineLineSecond w x (b j) 0
  simp only [ballCosineKernel, ballCosineLineSecond, zero_smul, add_zero]
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_add
    (integrable_unitBallVolume (by fun_prop)) (MeasureTheory.integrable_finsetSum _ (fun j _ => hi j))]
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hs : (∑ j, -(w ξ * (inner ℝ (b j) ξ) ^ 2) * Real.cos (inner ℝ x ξ)) =
      -(w ξ * Real.cos (inner ℝ x ξ)) * ‖ξ‖ ^ 2 := by
    rw [← b.sum_sq_inner_right ξ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs, bochnerRieszSymbol_succ hp]
  change (1 - ‖ξ‖ ^ 2) * w ξ * Real.cos (inner ℝ x ξ) = _
  ring

theorem bochnerRiesz_ball_bessel_equation {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    ballCosineLineSecond (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r =
      -((n : ℝ) + 2 * p + 1) / r *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r -
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hrot (e : Space n ≃ₗᵢ[ℝ] Space n) (ξ : Space n) : w (e ξ) = w ξ := by
    simp only [w, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, e.norm_map]
  have H := bochnerRiesz_ball_trace hp b (r • b i)
  have heq (j : Fin n) : ballCosineLineSecond w (r • b i) (b j) 0 =
      ballCosineLineDeriv w 0 (b i) r / r +
        if j = i then ballCosineLineSecond w 0 (b i) r -
          ballCosineLineDeriv w 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      simp only [ballCosineLineSecond, zero_smul, add_zero, zero_add, ite_true, if_true]
      ring
    · rw [ite_eq_right hji, add_zero]
      exact ballCosine_transverse_second hw hrot (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  change _ = ballCosineKernel w (r • b i) + ∑ j, ballCosineLineSecond w (r • b i) (b j) 0 at H
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true] at H
  have HI := bochnerRiesz_ball_integration_by_parts hp (b.norm_eq_one i) r
  have Hnext : ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • b i) =
      -2 * (p + 1) / r * ballCosineLineDeriv w 0 (b i) r := by
    apply (mul_left_cancel₀ hr.ne')
    rw [HI]
    dsimp only [w]
    field_simp
  rw [Hnext] at H
  change ballCosineLineSecond w 0 (b i) r =
    -((n : ℝ) + 2 * p + 1) / r * ballCosineLineDeriv w 0 (b i) r -
      ballCosineKernel w (r • b i)
  linear_combination -H

theorem hasDerivAt_bochnerRiesz_ball_bessel {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i))
      (-((n : ℝ) + 2 * p + 1) / r *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r -
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i)) r := by
  rw [← bochnerRiesz_ball_bessel_equation hp b i hr]
  exact hasDerivAt_ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1) 0 (b i) r

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Nonzero leading oscillations of the Bochner--Riesz radial integral. -/

open _root_.MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem bochnerRiesz_weight_integral_pos {n : ℕ} {p : ℝ} (hp : 0 < p) :
    0 < ∫ ξ : Space n, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  apply hw.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (hasCompactSupport_bochnerRieszSymbol_unit hp)
    (fun x => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 x)
  simp [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol]

theorem bochnerRiesz_ball_kernel_one_pos {n : ℕ} {p : ℝ} (hp : 0 < p)
    {v : Space n} (hv : ‖v‖ = 1) :
    0 < ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) v := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hwpos : 0 < ∫ ξ, w ξ ∂unitBallVolume n := by
    have H := integral_bochnerRiesz_mul_eq_ball (n := n) hp (fun _ => 1)
    simp only [mul_one] at H
    rw [← H]
    exact bochnerRiesz_weight_integral_pos hp
  have hb : ∀ᵐ ξ ∂unitBallVolume n, w ξ / 2 ≤ w ξ * Real.cos (inner ℝ v ξ) := by
    filter_upwards [ae_unitBall_inner_bound v] with ξ hξ
    rw [hv] at hξ
    have hsq : (inner ℝ v ξ) ^ 2 ≤ 1 := by
      have H := (sq_le_sq₀ (abs_nonneg (inner ℝ v ξ)) zero_le_one).mpr hξ
      simpa only [sq_abs, one_pow] using H
    have hc : (1 / 2 : ℝ) ≤ Real.cos (inner ℝ v ξ) := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := inner ℝ v ξ)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hc
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
  have H := integral_mono_ae ((integrable_unitBallVolume hw).div_const 2)
    (integrable_unitBallVolume (by fun_prop)) hb
  rw [integral_div] at H
  exact (half_pos hwpos).trans_le H

theorem bochnerRiesz_ball_axis_asymptotic {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) -
        (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r +
        (((n : ℝ) + 2 * p + 1) / 2) * r ^ (((n : ℝ) + 2 * p + 1) / 2 - 1) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply bessel_normalized_asymptotic
  · intro t _
    simpa only [zero_add] using hasDerivAt_ballCosineLine
      (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1) 0 (b i) t
  · intro t ht
    convert hasDerivAt_bochnerRiesz_ball_bessel hp b i (by linarith : 0 < t) using 1
    all_goals try with_reducible_and_instances rfl
    ring
  · left
    simpa only [one_smul] using (bochnerRiesz_ball_kernel_one_pos hp (b.norm_eq_one i)).ne'

theorem bochnerRiesz_ball_radial_asymptotic {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      |‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨A, B, C, hC, hAB, h⟩ := bochnerRiesz_ball_axis_asymptotic hp b i
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [ballCosineKernel_radial (fun e ξ => by
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, e.norm_map]) (b.norm_eq_one i)]
  exact (h ‖x‖ hx).1

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Identification of the radial cosine integral with the exact
angular-normalized Bochner--Riesz convolution kernel. -/

open _root_.MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

def bochnerRieszKernel {n : ℕ} (p : ℝ) (x : Space n) : ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) x

theorem integral_ball_bochnerRiesz_sine_eq_zero {n : ℕ} (p : ℝ) (x : Space n) :
    (∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.sin (inner ℝ x ξ)
      ∂unitBallVolume n) = 0 := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := LinearIsometryEquiv.neg ℝ
  have H := (measurePreserving_unitBall_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ *
      Real.sin (inner ℝ x ξ))
  have he (ξ : Space n) : e ξ = -ξ := rfl
  simp only [he, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_neg, inner_neg_right,
    Real.sin_neg, mul_neg, integral_neg] at H
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
  linarith

theorem ball_bochnerRiesz_exp_eq_cosine {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) =
      (ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x : ℂ) := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  have hi : Integrable (fun ξ : Space n => Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) (unitBallVolume n) := by
    have hc : Continuous (fun ξ : Space n => Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) := by fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  apply Complex.ext
  · change RCLike.re (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) = _
    rw [← integral_re hi]
    change (∫ ξ, (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)).re ∂unitBallVolume n) = _
    simp [Complex.exp_re, ballCosineKernel, mul_comm]
  · change RCLike.im (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) = 0
    rw [← integral_im hi]
    change (∫ ξ, (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)).im ∂unitBallVolume n) = 0
    simpa [Complex.exp_im, mul_comm] using integral_ball_bochnerRiesz_sine_eq_zero p x

theorem bochnerRieszKernel_eq_cosine {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    bochnerRieszKernel p x = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      (ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x : ℂ) := by
  unfold bochnerRieszKernel OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  congr 1
  rw [← ball_bochnerRiesz_exp_eq_cosine hp]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro ξ hξ
  have hn : 1 < ‖ξ‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hξ
  rw [bochnerRieszSymbol_unit_zero hp hn.le, Complex.ofReal_zero, mul_zero]

theorem abs_bochnerRiesz_ballKernel_le_mass {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    |ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x| ≤
      ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ ∂unitBallVolume n := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  change ‖∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.cos (inner ℝ x ξ)
    ∂unitBallVolume n‖ ≤ _
  calc
    _ ≤ ∫ ξ, ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.cos (inner ℝ x ξ)‖
        ∂unitBallVolume n := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono_ae (integrable_unitBallVolume (by fun_prop)) (integrable_unitBallVolume hw)
      filter_upwards [] with ξ
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)]
      exact mul_le_of_le_one_right (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
        (Real.abs_cos_le_one _)

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Sharp kernel decay and nonzero leading oscillations for Bochner--Riesz. -/

open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem bochnerRiesz_ballKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      |ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x| ≤
        C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2) := by
  obtain ⟨A, B, D, hD, _, h⟩ := bochnerRiesz_ball_radial_asymptotic hn hp
  let M := ∫ ξ : Space n, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ ∂unitBallVolume n
  let K := D + |A| + |B|
  have hM : 0 ≤ M := integral_nonneg (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  have hm : 0 ≤ ((n : ℝ) + 2 * p + 1) / 2 := by positivity
  refine ⟨(M + K + 1) * (2 : ℝ) ^ (((n : ℝ) + 2 * p + 1) / 2), by positivity, ?_⟩
  intro x
  convert decay_from_normalized_bound hm hM hK (norm_nonneg x)
    (abs_bochnerRiesz_ballKernel_le_mass hp x)
    (fun hx => normalized_asymptotic_bound hx hD (h x hx)) using 1
  all_goals try with_reducible_and_instances rfl
  ring_nf

theorem bochnerRieszKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖bochnerRieszKernel p x‖ ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2) := by
  obtain ⟨C, hC, h⟩ := bochnerRiesz_ballKernel_polynomial_decay hn hp
  let c : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hc : 0 < c := by dsimp [c] <;> positivity
  refine ⟨c * C, mul_pos hc hC, fun x => ?_⟩
  rw [bochnerRieszKernel_eq_cosine hp, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ c * (C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2)) :=
      mul_le_mul_of_nonneg_left (h x) hc.le
    _ = _ := by ring

theorem bochnerRieszKernel_asymptotic {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖((‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) : ℝ) : ℂ) * bochnerRieszKernel p x -
        ((A * Real.cos ‖x‖ + B * Real.sin ‖x‖ : ℝ) : ℂ)‖ ≤ C / ‖x‖ := by
  obtain ⟨A, B, C, hC, hAB, h⟩ := bochnerRiesz_ball_radial_asymptotic hn hp
  let c : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hc : 0 < c := by dsimp [c] <;> positivity
  have hABc : 0 < (c * A) ^ 2 + (c * B) ^ 2 := by
    have H := mul_pos (sq_pos_of_pos hc) hAB
    nlinarith
  refine ⟨c * A, c * B, c * C, mul_nonneg hc.le hC, hABc, fun x hx => ?_⟩
  have he : ((‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) : ℝ) : ℂ) * bochnerRieszKernel p x -
      ((c * A * Real.cos ‖x‖ + c * B * Real.sin ‖x‖ : ℝ) : ℂ) =
      ((c * (‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) *
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)) : ℝ) : ℂ) := by
    rw [bochnerRieszKernel_eq_cosine hp]
    change _ * ((c : ℂ) * _) - _ = _
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  calc
    _ ≤ c * (C / ‖x‖) := mul_le_mul_of_nonneg_left (h x hx) hc.le
    _ = _ := by ring

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Sharp integrability threshold for the Bochner--Riesz convolution kernel. -/

open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem integrable_complex_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) := by
  exact Complex.ofRealCLM.integrable_comp (integrable_bochnerRieszSymbol_unit hδ)

theorem continuous_bochnerRieszKernel {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (bochnerRieszKernel (n := n) δ) := by
  exact OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse (integrable_complex_bochnerRieszSymbol_unit hδ)

theorem integrable_bochnerRieszKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : ((n : ℝ) - 1) / 2 < δ) : Integrable (bochnerRieszKernel (n := n) δ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < δ := by linarith
  obtain ⟨C, _, hC⟩ := bochnerRieszKernel_polynomial_decay hn hd
  have hi : Integrable (fun x : Space n => (1 + ‖x‖) ^ (-((n : ℝ) + 2 * δ + 1) / 2)) := by
    have H : Integrable (fun x : Space n => (1 + ‖x‖) ^ (-(((n : ℝ) + 2 * δ + 1) / 2))) := by
      apply integrable_one_add_norm
      simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
      linarith
    convert H using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    congr 1
    ring
  apply (hi.const_mul C).mono' (continuous_bochnerRieszKernel hd).aestronglyMeasurable
  exact Filter.Eventually.of_forall hC

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem bochnerRiesz_eq_frequencyHalfWave {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R)
    (f : Space n → ℂ) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ : Space n ↦ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) R⁻¹ 0 f := by
  funext x
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    div_one, Complex.real_smul]
  rw [div_eq_mul_inv, mul_comm ‖ξ‖ R⁻¹]

theorem bochnerRiesz_unit_schwartzDilate {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R)
    (f : SchwartzMap (Space n) ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 (schwartzDilate R⁻¹ (inv_ne_zero hR.ne') f) =
      fun x ↦ OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f (R⁻¹ • x) := by
  rw [bochnerRiesz_eq_frequencyHalfWave δ (show (0 : ℝ) < 1 by norm_num),
    bochnerRiesz_eq_frequencyHalfWave δ hR]
  funext x
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave _ (1 : ℝ)⁻¹ 0 (fun y ↦ f (R⁻¹ • y)) x = _
  rw [frequencyHalfWave_zero_dilate _ _ _ (inv_pos.mpr hR)]
  simp only [inv_one, one_mul]

theorem bochnerRiesz_uniform_radius_of_unit {n : ℕ} {δ : ℝ} {p : ℝ≥0∞} {C : ℝ}
    (hunit : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume)
    {R : ℝ} (hR : 0 < R) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have H := hunit (schwartzDilate R⁻¹ (inv_ne_zero hR.ne') f)
  rw [bochnerRiesz_unit_schwartzDilate δ hR f,
    eLpNorm_dilate_enormed _ _ (inv_pos.mpr hR),
    eLpNorm_schwartzDilate f p (inv_pos.mpr hR)] at H
  let D : ℝ≥0∞ := ENNReal.ofReal (((R⁻¹) ^ n)⁻¹) ^ (1 / p.toReal)
  have hD0 : D ≠ 0 := by dsimp [D] <;> positivity
  have hDt : D ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · positivity
    · exact ENNReal.ofReal_ne_top
  change D * _ ≤ ENNReal.ofReal C * (D * _) at H
  have H' := mul_le_mul' (le_refl D⁻¹) H
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul,
    show D⁻¹ * ENNReal.ofReal C * D = ENNReal.ofReal C from by
      rw [mul_right_comm, ENNReal.inv_mul_cancel hD0 hDt, one_mul]] using H'

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The high-order Bochner--Riesz theorem including both endpoint spaces. -/

open _root_.MeasureTheory Metric Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem hasCompactSupport_complex_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1)
  intro x hx
  have h : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  simp only [bochnerRieszSymbol_unit_zero hδ h.le, Complex.ofReal_zero]

theorem eLpNorm_complexConvolution_top_le {n : ℕ} {k f : Space n → ℂ}
    (hk : AEStronglyMeasurable k volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (OAI.Analysis.Fourier.WavePackets.complexConvolution k f volume) ∞ volume ≤
      eLpNorm k 1 volume * eLpNorm f ∞ volume := by
  have hm := OAI.Analysis.Fourier.WavePackets.aestronglyMeasurable_complexConvolution hk hf
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  apply Eventually.of_forall
  intro x
  have hbound : ∀ᵐ y ∂(volume : Measure (Space n)),
      ‖f (x - y)‖ₑ ≤ eLpNorm f ∞ volume := by
    have H := ((volume : Measure (Space n)).measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (enorm_ae_le_eLpNormEssSup f volume)
    simpa only [eLpNorm_exponent_top] using H
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ ∫⁻ y, ‖k y * f (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖k y‖ₑ * eLpNorm f ∞ volume := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with y hy
      rw [enorm_mul]
      exact mul_le_mul' le_rfl hy
    _ = _ := lintegral_mul_const'' _ hk.enorm

theorem eLpNorm_frequencyHalfWave_zero_top_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) ∞ volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f ∞ volume := by
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hscaled : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have he : OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => φ (h • ξ))) f volume := by
    funext x
    exact OAI.Analysis.Fourier.BochnerRiesz.frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [he, ← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one hi hh]
  exact eLpNorm_complexConvolution_top_le
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hscaled).aestronglyMeasurable hf.aestronglyMeasurable

theorem eLpNorm_frequencyHalfWave_zero_all_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f p volume := by
  by_cases ht : p = ∞
  · subst p
    exact eLpNorm_frequencyHalfWave_zero_top_le hφ hc hh hf
  · exact OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_frequencyHalfWave_zero_le hφ hc hh hf hp ht

theorem bochnerRiesz_high_order_all_exponents {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : ((n : ℝ) - 1) / 2 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ R : ℝ, 0 < R →
      ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
        eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤
          ENNReal.ofReal C * eLpNorm f p volume := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < δ := by linarith
  let φ : Space n → ℂ := fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ
  have hφ : Continuous φ := Complex.continuous_ofReal.comp
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hd.le 1)
  have hc : HasCompactSupport φ := hasCompactSupport_complex_bochnerRieszSymbol_unit hd
  let A := eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume
  have hA : A ≠ ∞ := (memLp_one_iff_integrable.mpr (integrable_bochnerRieszKernel hn hδ)).eLpNorm_ne_top
  have hb : A ≤ ENNReal.ofReal (A.toReal + 1) := by
    calc
      A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
      _ ≤ ENNReal.ofReal (A.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨A.toReal + 1, by positivity, fun p hp R hR f => ?_⟩
  have he := OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz_eq_frequencyHalfWave δ hR f
  have H : eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ A * eLpNorm f p volume := by
    rw [he]
    exact eLpNorm_frequencyHalfWave_zero_all_le hφ hc (inv_pos.mpr hR) f.integrable hp
  have H' := H.trans (mul_le_mul' hb le_rfl)
  exact ⟨⟨(OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRiesz_schwartz hd.le R f).aestronglyMeasurable,
    H'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top)⟩, H'⟩

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- Testing against Schwartz functions already detects the `Lᵖ` norm.
The integrability hypothesis is useful for smooth multiplier approximants. -/
theorem eLpNorm_le_of_schwartz_pairing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) {A : ℝ≥0∞}
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      ‖∫ x, g x * f x‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ A := by
  by_cases hAt : A = ⊤
  · simp [hAt]
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have := hpq.symm.ennrealOfReal
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (Real.holderConjugate_iff.mp hpq.symm).1.le
  apply eLpNorm_le_of_integral_mul_bound volume hp hf
  intro g hg
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η, hη, hηbound⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := A + eLpNorm f (ENNReal.ofReal p) volume) (ENNReal.add_ne_top.mpr ⟨hAt, hf.eLpNorm_ne_top⟩) hε
  obtain ⟨u, hu⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hq1 ENNReal.ofReal_ne_top hg hη
  have hnormu : eLpNorm u (ENNReal.ofReal (p / (p - 1))) volume ≤
      eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume + ENNReal.ofReal η := by
    have he : (u : Space n → ℂ) = g - (g - (u : Space n → ℂ)) := by ext x; simp
    rw [he]
    exact (eLpNorm_sub_le hg.aestronglyMeasurable
      (hg.aestronglyMeasurable.sub u.continuous.aestronglyMeasurable) hq1).trans (add_le_add le_rfl hu)
  have hui : Integrable (fun x ↦ u x * f x) :=
    memLp_one_iff_integrable.mp (MeasureTheory.MemLp.mul hf (u.memLp (ENNReal.ofReal (p / (p - 1))) volume))
  have hri : Integrable (fun x ↦ (g - (u : Space n → ℂ)) x * f x) :=
    memLp_one_iff_integrable.mp (MeasureTheory.MemLp.mul hf (hg.sub (u.memLp (ENNReal.ofReal (p / (p - 1))) volume)))
  have he : (∫ x, g x * f x) =
      (∫ x, u x * f x) + ∫ x, (g - (u : Space n → ℂ)) x * f x := by
    rw [← integral_add hui hri]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Pi.sub_apply]
    ring
  calc
    _ = ‖(∫ x, u x * f x) + ∫ x, (g - (u : Space n → ℂ)) x * f x‖ₑ := congrArg (fun z : ℂ ↦ ‖z‖ₑ) he
    _ ≤ ‖∫ x, u x * f x‖ₑ + ‖∫ x, (g - (u : Space n → ℂ)) x * f x‖ₑ := enorm_add_le _ _
    _ ≤ A * eLpNorm u (ENNReal.ofReal (p / (p - 1))) volume +
        eLpNorm (g - (u : Space n → ℂ)) (ENNReal.ofReal (p / (p - 1))) volume *
          eLpNorm f (ENNReal.ofReal p) volume :=
      add_le_add (hbound u) (enorm_integral_mul_le_eLpNorm volume
        (hg.aestronglyMeasurable.sub u.continuous.aestronglyMeasurable) hf.aestronglyMeasurable hpq.symm)
    _ ≤ A * (eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume + ENNReal.ofReal η) +
        ENNReal.ofReal η * eLpNorm f (ENNReal.ofReal p) volume :=
      add_le_add (mul_le_mul' le_rfl hnormu) (mul_le_mul' hu le_rfl)
    _ = A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume +
        (A + eLpNorm f (ENNReal.ofReal p) volume) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl hηbound

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem schwartz_fourierInv_apply_eq_fourier_neg {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) : (𝓕⁻ f) ξ = (𝓕 f) (-ξ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  exact congrFun (SchwartzMap.fourier_coe f).symm (-ξ)

theorem even_multiplier_integral_pairing {n : ℕ} {m : Space n → ℂ}
    (heven : ∀ ξ, m (-ξ) = m ξ) (f g : SchwartzMap (Space n) ℂ)
    (hf : Integrable (fun ξ ↦ m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ))
    (hg : Integrable (fun ξ ↦ m ξ * (𝓕 g : SchwartzMap (Space n) ℂ) ξ)) :
    (∫ x, g x * 𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) x) =
      ∫ x, f x * 𝓕⁻ (fun ξ ↦ m ξ * (𝓕 g : SchwartzMap (Space n) ℂ) ξ) x := by
  rw [← OAI.Analysis.Fourier.Wave.inverseFourier_integral_pairing _ hf g, ← OAI.Analysis.Fourier.Wave.inverseFourier_integral_pairing _ hg f]
  rw [← integral_neg_eq_self (fun ξ : Space n ↦ (𝓕⁻ g : SchwartzMap (Space n) ℂ) ξ *
    (m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ)) volume]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [heven, schwartz_fourierInv_apply_eq_fourier_neg, neg_neg,
    schwartz_fourierInv_apply_eq_fourier_neg]
  ring

theorem even_brInteriorSymbol {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) :
    brInteriorSymbol δ J (-ξ) = brInteriorSymbol δ J ξ := by
  simp only [brInteriorSymbol, brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_neg]

theorem brInteriorCycles_integral_pairing {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f g : SchwartzMap (Space n) ℂ) :
    (∫ x, g x * brInteriorCycles δ J f x) = ∫ x, f x * brInteriorCycles δ J g x := by
  apply even_multiplier_integral_pairing
    (fun ξ ↦ by rw [smul_neg, even_brInteriorSymbol]) f g
  · exact integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable
  · exact integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 g).integrable

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem sum_geometric_shift_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ (J + j) ≤ (1 - q)⁻¹ := by
  have hpow : ∀ j : ℕ, q ^ j ≤ 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      nlinarith [pow_nonneg hq0 j]
  have hgeom : ∀ k : ℕ, (1 - q) * (∑ j ∈ Finset.range k, q ^ j) = 1 - q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  have hb : (∑ j ∈ Finset.range N, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    nlinarith [hgeom N, pow_nonneg hq0 N]
  apply le_trans _ hb
  apply Finset.sum_le_sum
  intro j hj
  rw [pow_add]
  nlinarith [pow_nonneg hq0 j, hpow J]

theorem dyadic_rpow_product {δ σ : ℝ} (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ σ = ((2 : ℝ) ^ (σ - δ)) ^ j := by
  rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    show (j : ℝ) * (-δ + σ) = (σ - δ) * j by ring,
    Real.rpow_mul_natCast (by norm_num)]

theorem sum_dyadic_rpow_product_le {δ σ : ℝ} (h : σ < δ) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ ≤
      (1 - (2 : ℝ) ^ (σ - δ))⁻¹ := by
  simp_rw [dyadic_rpow_product]
  exact sum_geometric_shift_le (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) J N

theorem dyadic_rpow_sum_constant_pos {δ σ : ℝ} (h : σ < δ) :
    0 < (1 - (2 : ℝ) ^ (σ - δ))⁻¹ :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem aesm_fourierInv_of_continuous {n : ℕ} {g : Space n → ℂ} (hg : Continuous g) :
    AEStronglyMeasurable (FourierTransformInv.fourierInv g : Space n → ℂ) volume := by
  have e : (FourierTransformInv.fourierInv g : Space n → ℂ) =
      fun x => ∫ ξ, Real.fourierChar (inner ℝ ξ x) • g ξ :=
    funext (Real.fourierInv_eq g)
  rw [e]
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
    (f := fun p : Space n × Space n => Real.fourierChar (inner ℝ p.2 p.1) • g p.2)
    (Continuous.stronglyMeasurable (by
      exact (Real.continuous_fourierChar.comp (by fun_prop)).smul (hg.comp continuous_snd)))).aestronglyMeasurable

theorem finite_dyadic_eLpNorm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a : X → ℂ) (T : ℕ → X → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {A B δ σ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hgap : σ < δ)
    (J N : ℕ) (F : ℝ≥0∞) (hma : AEStronglyMeasurable a μ)
    (hmT : ∀ j, AEStronglyMeasurable (T j) μ) (ha : eLpNorm a p μ ≤ ENNReal.ofReal B * F)
    (hT : ∀ j, eLpNorm (T j) p μ ≤
      ENNReal.ofReal (A * (((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ)) * F) :
    eLpNorm (fun x ↦ a x + ∑ j ∈ Finset.range N, T j x) p μ ≤
      ENNReal.ofReal (B + A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F := by
  let w (j : ℕ) : ℝ := ((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w] <;> positivity
  have hs : eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, T j x) p μ ≤
      ∑ j ∈ Finset.range N, eLpNorm (T j) p μ := by
    have he : (∑ j ∈ Finset.range N, T j) = fun x ↦ ∑ j ∈ Finset.range N, T j x := by
      funext x
      simp only [Finset.sum_apply]
    rw [← he]
    exact eLpNorm_sum_le (hfs := fun j _ => hmT j) hp
  have hsum : (∑ j ∈ Finset.range N, eLpNorm (T j) p μ) ≤
      ENNReal.ofReal (A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (A * w j) * F :=
        Finset.sum_le_sum (fun j _ ↦ hT j)
      _ = ENNReal.ofReal (A * (∑ j ∈ Finset.range N, w j)) * F := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg hA (hw j)),
          ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (sum_dyadic_rpow_product_le hgap J N) hA)) le_rfl
  calc
    _ ≤ eLpNorm a p μ + eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, T j x) p μ :=
      eLpNorm_add_le hma (Finset.aestronglyMeasurable_fun_sum _ fun j _ => hmT j) hp
    _ ≤ ENNReal.ofReal B * F + ENNReal.ofReal (A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F :=
      add_le_add ha (hs.trans hsum)
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add hB (mul_nonneg hA (dyadic_rpow_sum_constant_pos hgap).le)]

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem eLpNorm_weighted_brShellPacket_le {n : ℕ} {δ σ C K : ℝ}
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hzero : 0 ∉ tsupport χ) (hK : 0 ≤ K) (_ : 0 ≤ C)
    (hkernel : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (brExteriorSymbol δ χ)) 1 volume ≤ ENNReal.ofReal K)
    (j : ℕ) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hshell : eLpNorm (maximalShellCycles (dyadicPowerProfile δ) ((2 : ℝ) ^ j) f) p volume ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ σ) * eLpNorm f p volume) :
    eLpNorm (fun x ↦ Complex.ofReal (((2 : ℝ) ^ j) ^ (-δ)) * brShellPacket δ χ j f x) p volume ≤
      ENNReal.ofReal ((K * C) * (((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ σ)) * eLpNorm f p volume := by
  have H := eLpNorm_smooth_dilatedShell_le (contDiff_brExteriorSymbol δ hχ hzero)
    (hasCompactSupport_brExteriorSymbol δ hc) (dyadicPowerProfile δ) ((2 : ℝ) ^ j)
    (show 0 < 2 * Real.pi * (2 : ℝ) ^ j by positivity) f hp hpt
  have H' : eLpNorm (brShellPacket δ χ j f) p volume ≤
      ENNReal.ofReal K * (ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ σ) * eLpNorm f p volume) :=
    H.trans (mul_le_mul' hkernel hshell)
  change eLpNorm ((Complex.ofReal (((2 : ℝ) ^ j) ^ (-δ))) • brShellPacket δ χ j f) p volume ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ j) ^ (-δ))]
  apply (mul_le_mul' le_rfl H').trans_eq
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

theorem exists_angularInverse_kernel_bound {n : ℕ} {a : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ K : ℝ, 0 < K ∧ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume ≤ ENNReal.ofReal K := by
  let D := eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume
  have hD : D ≠ ⊤ := (memLp_one_iff_integrable.mpr (integrable_angularInverse_cutoff ha hc)).eLpNorm_ne_top
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  calc
    D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem brInteriorCycles_dual_bound {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {p : ℝ} (hp : 1 < p) {C : ℝ}
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (brInteriorCycles δ J g) (ENNReal.ofReal (p / (p - 1))) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume)
    (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (brInteriorCycles δ J f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ hJ) (hasCompactSupport_brInteriorSymbol hδ J)
  have hfp : MemLp (brInteriorCycles δ J f) (ENNReal.ofReal p) volume := by
    have H := (eLpNorm_brInteriorCycles_le hδ hJ f hp1 ENNReal.ofReal_ne_top).trans
      (mul_le_mul' hkernel le_rfl)
    exact ⟨(continuous_brInteriorCycles hδ hJ f).aestronglyMeasurable,
      H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩
  apply eLpNorm_le_of_schwartz_pairing hp hfp
  intro g
  rw [brInteriorCycles_integral_pairing hδ hJ f g]
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  calc
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        eLpNorm (brInteriorCycles δ J g) (ENNReal.ofReal (p / (p - 1))) volume :=
      enorm_integral_mul_le_eLpNorm volume f.continuous.aestronglyMeasurable
        (continuous_brInteriorCycles hδ hJ g).aestronglyMeasurable hpq
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :=
      mul_le_mul' le_rfl (hbound g)
    _ = _ := by ring

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- The local-smoothing proof bounds the smooth interior partial sums
uniformly, before taking their limit. -/
theorem localSmoothing_brInteriorCycles_uniform (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (brInteriorCycles δ (J + N) f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδ
  let ε : ℝ := (δ - OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) / 2
  have hε : 0 < ε := by dsimp [ε] <;> linarith
  have hgap : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε < δ := by dsimp [ε] <;> linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨χ, hχ, hc, hzero, hone, _⟩ := exists_annular_cutoff (n := n)
    (a := 1 / 4) (b := 1 / 2) (c := 2) (d := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, L, hL, hmax⟩ := localSmoothing_maximalShellCycles hls hn
    (dyadicPowerProfile δ) (hasCompactSupport_dyadicPowerProfile δ) hp hε
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  let J : ℕ := J₀ + 2
  have hJ : 2 ≤ J := by dsimp [J]; omega
  have hlarge (j : ℕ) : L ≤ (2 : ℝ) ^ (J + j) := by
    exact hJ₀.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [J]; omega))
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brExteriorSymbol δ hχ hzero) (hasCompactSupport_brExteriorSymbol δ hc)
  obtain ⟨B, hB, hinterior⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ0 hJ) (hasCompactSupport_brInteriorSymbol hδ0 J)
  let G : ℝ := (1 - (2 : ℝ) ^ ((OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - δ))⁻¹
  have hG : 0 < G := dyadic_rpow_sum_constant_pos hgap
  refine ⟨J, hJ, B + (K * C₀) * G, by positivity, ?_⟩
  intro N f
  rw [brInteriorCycles_finite_partition hδ0 hJ hχ hc hzero hone N f]
  apply finite_dyadic_eLpNorm_bound volume (brInteriorCycles δ J f)
    (fun j x ↦ Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x)
    hp1 (mul_nonneg hK.le hC₀.le) hB.le hgap J N (eLpNorm f (ENNReal.ofReal p) volume)
    (continuous_brInteriorCycles hδ0 hJ f).aestronglyMeasurable
    (fun j => by
      unfold brShellPacket
      refine (aesm_fourierInv_of_continuous ?_).const_mul _
      have h1 := (contDiff_brExteriorSymbol δ hχ hzero).continuous
      have h2 := (dyadicPowerProfile δ).continuous
      have h3 := (FourierTransform.fourier f : SchwartzMap (Space n) ℂ).continuous
      fun_prop)
  · exact (eLpNorm_brInteriorCycles_le hδ0 hJ f hp1 ENNReal.ofReal_ne_top).trans
      (mul_le_mul' hinterior le_rfl)
  · intro j
    exact eLpNorm_weighted_brShellPacket_le hχ hc hzero hK.le hC₀.le hkernel
      (J + j) f hp1 ENNReal.ofReal_ne_top (hmax _ (hlarge j) f).2

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- The positive-loss local-smoothing conjecture implies the strict-range
Bochner--Riesz estimate at unit radius for every finite exponent at least two. -/
theorem localSmoothing_bochnerRiesz_unit (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδ
  let ε : ℝ := (δ - OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) / 2
  have hε : 0 < ε := by dsimp [ε] <;> linarith
  have hgap : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε < δ := by dsimp [ε] <;> linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨χ, hχ, hc, hzero, hone, _⟩ := exists_annular_cutoff (n := n)
    (a := 1 / 4) (b := 1 / 2) (c := 2) (d := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, L, hL, hmax⟩ := localSmoothing_maximalShellCycles hls hn
    (dyadicPowerProfile δ) (hasCompactSupport_dyadicPowerProfile δ) hp hε
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  let J : ℕ := J₀ + 2
  have hJ : 2 ≤ J := by dsimp [J]; omega
  have hlarge (j : ℕ) : L ≤ (2 : ℝ) ^ (J + j) := by
    exact hJ₀.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [J]; omega))
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brExteriorSymbol δ hχ hzero) (hasCompactSupport_brExteriorSymbol δ hc)
  obtain ⟨B, hB, hinterior⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ0 hJ) (hasCompactSupport_brInteriorSymbol hδ0 J)
  let G : ℝ := (1 - (2 : ℝ) ^ ((OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - δ))⁻¹
  have hG : 0 < G := dyadic_rpow_sum_constant_pos hgap
  refine ⟨B + (K * C₀) * G, by positivity, ?_⟩
  intro f
  have hfinite (N : ℕ) : eLpNorm (brInteriorCycles δ (J + N) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (B + (K * C₀) * G) * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [brInteriorCycles_finite_partition hδ0 hJ hχ hc hzero hone N f]
    apply finite_dyadic_eLpNorm_bound volume (brInteriorCycles δ J f)
      (fun j x ↦ Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x)
      hp1 (mul_nonneg hK.le hC₀.le) hB.le hgap J N (eLpNorm f (ENNReal.ofReal p) volume)
      (continuous_brInteriorCycles hδ0 hJ f).aestronglyMeasurable
      (fun j => by
        unfold brShellPacket
        refine (aesm_fourierInv_of_continuous ?_).const_mul _
        have h1 := (contDiff_brExteriorSymbol δ hχ hzero).continuous
        have h2 := (dyadicPowerProfile δ).continuous
        have h3 := (FourierTransform.fourier f : SchwartzMap (Space n) ℂ).continuous
        fun_prop)
    · exact (eLpNorm_brInteriorCycles_le hδ0 hJ f hp1 ENNReal.ofReal_ne_top).trans
        (mul_le_mul' hinterior le_rfl)
    · intro j
      exact eLpNorm_weighted_brShellPacket_le hχ hc hzero hK.le hC₀.le hkernel
        (J + j) f hp1 ENNReal.ofReal_ne_top (hmax _ (hlarge j) f).2
  have H : eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (B + (K * C₀) * G) * eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_le_of_tendsto_pointwise volume
      (fun N ↦ (continuous_brInteriorCycles hδ0 (show 2 ≤ J + N by omega) f).aestronglyMeasurable)
      (continuous_bochnerRiesz_schwartz hδ0.le 1 f).aestronglyMeasurable
      (tendsto_brInteriorCycles hδ0 hJ f) (by linarith) hfinite
  exact ⟨⟨(continuous_bochnerRiesz_schwartz hδ0.le 1 f).aestronglyMeasurable,
    H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

/-- Local smoothing gives Bochner--Riesz in the full strict range above
two, uniformly over all positive radii. -/
theorem localSmoothing_bochnerRiesz_ge_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hunit⟩ := localSmoothing_bochnerRiesz_unit hls hn hp hδ
  refine ⟨C, hC, ?_⟩
  intro R hR f
  have H := bochnerRiesz_uniform_radius_of_unit (fun g ↦ (hunit g).2) hR f
  exact ⟨⟨(continuous_bochnerRiesz_schwartz (lt_of_le_of_lt (le_max_left _ _) hδ).le R f).aestronglyMeasurable,
    H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩

theorem bochnerRieszIndex_ofReal_ge_two (n : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) = OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hp0 : 0 ≤ p := by linarith
  have hi : p⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0, abs_of_nonpos (by linarith), max_comm 0]
  congr 1
  ring

theorem localSmoothing_bochnerRiesz_strict_ge_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ⊤) {δ : ℝ}
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have hpR : 2 ≤ p.toReal := by
    have H := ENNReal.toReal_mono hpt hp
    norm_num at H
    exact H
  have he : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have hδR : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p.toReal < δ := by
    rw [← bochnerRieszIndex_ofReal_ge_two n hpR, he]
    exact hδ
  simpa only [he] using localSmoothing_bochnerRiesz_ge_two hls hn hpR hδR

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem bochnerRieszIndex_ofReal_le_two (n : ℕ) {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) = OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hi : 1 / 2 ≤ p⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp0 hp2
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hqi : (p / (p - 1))⁻¹ = 1 - p⁻¹ := by
    have H := (Real.holderConjugate_iff.mp hpq).2
    linarith
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, abs_of_nonneg (by linarith), max_comm 0]
  rw [show (n : ℝ) / (p / (p - 1)) = (n : ℝ) * (1 - p⁻¹) by rw [div_eq_mul_inv, hqi]]
  congr 1
  ring

/-- The conjugate-exponent argument extends the Bochner--Riesz implication
to every strict exponent between one and two. -/
theorem localSmoothing_bochnerRiesz_le_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hq2 : 2 ≤ p / (p - 1) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hδq : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n (p / (p - 1)) < δ := by
    rwa [← bochnerRieszIndex_ofReal_le_two n hp hp2]
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδq
  obtain ⟨J, hJ, C, hC, hpartial⟩ := localSmoothing_brInteriorCycles_uniform hls hn hq2 hδq
  have hunit (f : SchwartzMap (Space n) ℂ) :
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
    apply eLpNorm_le_of_tendsto_pointwise volume
      (fun N ↦ (continuous_brInteriorCycles hδ0 (show 2 ≤ J + N by omega) f).aestronglyMeasurable)
      (continuous_bochnerRiesz_schwartz hδ0.le 1 f).aestronglyMeasurable
      (tendsto_brInteriorCycles hδ0 hJ f) (by linarith)
    intro N
    exact brInteriorCycles_dual_bound hδ0 (by omega) hp (hpartial N) f
  refine ⟨C, hC, ?_⟩
  intro R hR f
  have H := bochnerRiesz_uniform_radius_of_unit hunit hR f
  exact ⟨⟨(continuous_bochnerRiesz_schwartz hδ0.le R f).aestronglyMeasurable,
    H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩

/-- Local smoothing implies the Bochner--Riesz conjecture throughout the
conjectured strict range for all finite exponents strictly greater than one. -/
theorem localSmoothing_bochnerRiesz_strict_finite (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {δ : ℝ}
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  by_cases hp2 : 2 ≤ p
  · exact localSmoothing_bochnerRiesz_strict_ge_two hls hn hp2 hpt hδ
  have he : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have hpR : 1 < p.toReal := by
    by_contra h
    have H := ENNReal.ofReal_le_ofReal (le_of_not_gt h)
    rw [he, ENNReal.ofReal_one] at H
    exact (not_le_of_gt hp) H
  have hpR2 : p.toReal ≤ 2 := by
    have H := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (le_of_not_ge hp2)
    simpa using H
  have hδR : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p.toReal) < δ := by simpa only [he] using hδ
  simpa only [he] using localSmoothing_bochnerRiesz_le_two hls hn hpR hpR2 hδR

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
/-! The complete Bochner--Riesz consequence, including p=1 and p=∞. -/

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial

theorem bochnerRieszIndex_one {n : ℕ} (hn : 1 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n 1 = ((n : ℝ) - 1) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex]
  rw [max_eq_left (by linarith)]
  ring

theorem bochnerRieszIndex_top {n : ℕ} (hn : 1 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n ∞ = ((n : ℝ) - 1) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex]
  rw [max_eq_left (by linarith)]
  ring

/-- The local-smoothing conjecture implies the full strict Bochner--Riesz
conjecture, with the endpoint cases supplied by sharp kernel integrability. -/
theorem localSmoothing_bochnerRieszConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.Analysis.Fourier.BochnerRiesz.BochnerRieszConjecture := by
  intro n hn p hp δ hδ
  have hn1 : 1 ≤ n := by omega
  by_cases ht : p = ∞
  · subst p
    rw [bochnerRieszIndex_top hn1] at hδ
    obtain ⟨C, hC, h⟩ := bochnerRiesz_high_order_all_exponents hn1 hδ
    exact ⟨C, hC, fun R hR f => h ∞ (by simp) R hR f⟩
  by_cases h1 : p = 1
  · subst p
    rw [bochnerRieszIndex_one hn1] at hδ
    obtain ⟨C, hC, h⟩ := bochnerRiesz_high_order_all_exponents hn1 hδ
    exact ⟨C, hC, fun R hR f => h 1 le_rfl R hR f⟩
  exact OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_bochnerRiesz_strict_finite hls hn
    (lt_of_le_of_ne hp (Ne.symm h1)) ht hδ

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

theorem norm_convolveKernel_sub_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) {B : ℝ}
    (hB : ∀ x, ‖K x‖ ≤ B) {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) {ε : ℝ} (hε : 0 ≤ ε)
    (he : eLpNorm (f - g) 1 volume ≤ ENNReal.ofReal ε) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x - OAI.Analysis.Fourier.SquareFunction.convolveKernel K g x‖ ≤ ε * B := by
  have hBb : BddAbove (range fun x => ‖K x‖) :=
    ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  have hB0 : 0 ≤ B := (norm_nonneg (K 0)).trans (hB 0)
  have hei : (∫ y, ‖(f - g) y‖) ≤ ε := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg)] at he
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp he
  have hid : f = g + (f - g) := by ext y; simp
  have hsum := congrFun ((congrArg (OAI.Analysis.Fourier.SquareFunction.convolveKernel K) hid).trans
    (OAI.Analysis.Fourier.SquareFunction.convolveKernel_add hK hBb hg (hf.sub hg))) x
  rw [hsum, add_sub_cancel_left]
  exact (OAI.Analysis.Fourier.SquareFunction.norm_convolveKernel_le (hf.sub hg) hK hB x).trans
    (mul_le_mul_of_nonneg_right hei hB0)

/-- Compact support permits simultaneous `L¹` and `Lᵖ` approximation, so an
integrability assumption on the convolution kernel is unnecessary. -/
theorem convolution_bound_of_schwartz_compact {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfi : Integrable f) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k) : 0 < ε k := by dsimp [ε] <;> positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hgp hg1 using fun k =>
    exists_schwartz_compact_approx_two_norms hp hpt hfi.aestronglyMeasurable hfp hR hs (hε k)
  obtain ⟨B, hB⟩ := hKb
  have hB' (x) : ‖K x‖ ≤ B := hB (mem_range_self x)
  have hKb : BddAbove (range fun x => ‖K x‖) := ⟨B, hB⟩
  have hlim (x) : Tendsto (fun k => OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k) x) atTop
      (𝓝 (OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun k => norm_nonneg _) _ (by simpa using hεlim.mul_const B)
    intro k
    rw [norm_sub_rev]
    exact norm_convolveKernel_sub_le hK hB' hfi (g k).integrable (hε k).le (hg1 k) x
  have hnorm (k) : eLpNorm (g k) p volume ≤ eLpNorm f p volume + ENNReal.ofReal (ε k) := by
    have hid : (g k : Space n → ℂ) = f - (f - (g k : Space n → ℂ)) := by ext x; simp
    rw [hid]
    exact (eLpNorm_sub_le (hf := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (hg := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) hp).trans (add_le_add le_rfl (hgp k))
  have hb (k) : eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k)) p volume ≤
      A * (eLpNorm f p volume + ENNReal.ofReal (ε k)) :=
    (hbound (g k)).trans (mul_le_mul' le_rfl (hnorm k))
  have hright : Tendsto (fun k => A * (eLpNorm f p volume + ENNReal.ofReal (ε k)))
      atTop (𝓝 (A * eLpNorm f p volume)) := by
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hεlim
    simpa using ENNReal.Tendsto.const_mul
      ((tendsto_const_nhds (x := eLpNorm f p volume)).add he) (Or.inr hA)
  calc
    _ ≤ atTop.liminf (fun k => eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k)) p volume) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun k => (OAI.Analysis.Fourier.SquareFunction.continuous_convolveKernel (g k).integrable hK hKb).aestronglyMeasurable)
        _
        (Eventually.of_forall hlim)
    _ ≤ atTop.liminf (fun k => A * (eLpNorm f p volume + ENNReal.ofReal (ε k))) :=
      liminf_le_liminf (Eventually.of_forall hb)
    _ = _ := hright.liminf_eq

theorem convolveKernel_bochnerRiesz_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : Space n → ℂ} (hf : Integrable f) :
    OAI.Analysis.Fourier.SquareFunction.convolveKernel (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f = OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f := by
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz_eq_frequencyHalfWave δ (by norm_num : (0 : ℝ) < 1)]
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.frequencyHalfWave_zero_eq_convolution
    (φ := fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ))
    (Complex.continuous_ofReal.comp (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hδ.le 1))
    (OAI.Analysis.Fourier.Radial.hasCompactSupport_complex_bochnerRieszSymbol_unit hδ) (by norm_num) hf]
  simp only [inv_one, one_smul]
  rw [OAI.Analysis.Fourier.SquareFunction.convolveKernel_commuted]
  unfold OAI.Analysis.Fourier.WavePackets.complexConvolution OAI.Analysis.Fourier.Radial.bochnerRieszKernel
  congr 1
  funext y
  simp only [smul_eq_mul, mul_comm]

theorem bddAbove_norm_bochnerRieszKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove (range fun x : Space n => ‖OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ x‖) := by
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Fourier.Radial.bochnerRieszKernel_polynomial_decay hn hδ
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply (hb x).trans
  calc
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)) hC.le
    _ = C := mul_one _

/-- The classical unit-radius convolution estimate on compactly supported
`L¹ ∩ Lᵖ` inputs. The constant is independent of the support radius. -/
theorem localSmoothing_bochnerRiesz_compact_convolution (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {δ : ℝ} (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ, Integrable f → MemLp f p volume →
      ∀ R : ℝ, 0 ≤ R → (∀ x, R < ‖x‖ → f x = 0) →
      MemLp (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) p volume ∧
      eLpNorm (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  have hd : 0 < δ := lt_of_le_of_lt (le_max_right _ _) hδ
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Fourier.Radial.localSmoothing_bochnerRieszConjecture hls n hn p hp δ hδ
  refine ⟨C, hC, fun f hf hfp R hR hs => ?_⟩
  have he : (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) =
      OAI.Analysis.Fourier.SquareFunction.convolveKernel (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f := by
    funext x
    unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
    congr 1
    funext y
    simp only [smul_eq_mul, mul_comm]
  rw [he]
  have H := convolution_bound_of_schwartz_compact
    (OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hd) (bddAbove_norm_bochnerRieszKernel (by omega) hd)
    hp hpt ENNReal.ofReal_ne_top
    (fun g => by
      rw [convolveKernel_bochnerRiesz_eq hd g.integrable]
      exact (hb 1 (by norm_num) g).2) hf hfp hR hs
  exact ⟨⟨by
      first | rw [he] | skip
      exact (OAI.Analysis.Fourier.SquareFunction.continuous_convolveKernel hf
        (OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hd)
        (bddAbove_norm_bochnerRieszKernel (by omega) hd)).aestronglyMeasurable,
    H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top)⟩, H⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The two-radius extraction for the actual Bochner--Riesz kernel. -/
theorem bochnerRiesz_farField_norm {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ R : ℝ, 0 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ y, R < ‖y‖ → f y = 0) →
      ∀ p T : ℝ, 1 ≤ p → 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal c * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) *
        T ^ (((n : ℝ) + 2 * δ + 1) / 2 - (n : ℝ) / p)) *
        eLpNorm (sphericalKernelConvolution (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f) (ENNReal.ofReal p) volume +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / p) := by
  obtain ⟨A, B, C, hC, hAB, hAs⟩ := OAI.Analysis.Fourier.Radial.bochnerRieszKernel_asymptotic hn hδ
  obtain ⟨M, hM⟩ := OAI.Analysis.Fourier.BochnerRiesz.bddAbove_norm_bochnerRieszKernel hn hδ
  have hKb (x : Space n) : ‖OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ x‖ ≤ M := hM (mem_range_self x)
  have hβ : 0 ≤ ((n : ℝ) + 2 * δ + 1) / 2 := by positivity
  obtain ⟨D, hD, H⟩ := twoRadius_fourier_norm_bound hn
    (OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hδ).measurable hKb
    (((n : ℝ) + 2 * δ + 1) / 2) A B C hβ hC hAs
  refine ⟨‖(A : ℂ) - Complex.I * (B : ℂ)‖, D,
    norm_pos_iff.mpr (outgoing_coefficient_ne_zero hAB), hD, ?_⟩
  intro R hR f hfm hfi hfs p T hp hT hRT hpi
  exact annular_inequality_normalize hn (by linarith) (by linarith)
    (((n : ℝ) + 2 * δ + 1) / 2) _ _ _ _ _ (H R hR f hfm hfi hfs p T hp hT hRT hpi)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def restrictionInputExponent (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)

theorem restrictionInputExponent_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 < restrictionInputExponent n ∧ restrictionInputExponent n < 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold restrictionInputExponent
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

theorem div_restrictionInputExponent {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / restrictionInputExponent n = ((n : ℝ) + 1) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold restrictionInputExponent
  field_simp

theorem bochnerRieszIndex_restrictionInputExponent {n : ℕ} (hn : 2 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal (restrictionInputExponent n)) = 0 := by
  have hp := restrictionInputExponent_bounds hn
  have hp0 : 0 < restrictionInputExponent n := by linarith
  have hi : 0 ≤ (restrictionInputExponent n)⁻¹ - 1 / 2 := by
    have : 1 / 2 < 1 / restrictionInputExponent n := by
      exact one_div_lt_one_div_of_lt hp0 hp.2
    simpa only [one_div] using sub_nonneg.mpr this.le
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, abs_of_nonneg hi]
  have he : (n : ℝ) * ((restrictionInputExponent n)⁻¹ - 1 / 2) - 1 / 2 = 0 := by
    have H := div_restrictionInputExponent hn
    rw [div_eq_mul_inv] at H
    linarith
  rw [he, max_self]

theorem bochnerRiesz_critical_farField (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D B : ℝ, 0 < c ∧ 0 ≤ D ∧ 0 < B ∧ ∀ R : ℝ, 0 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ T : ℝ, 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal c * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n))
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (B * T ^ δ) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / restrictionInputExponent n) := by
  have hp := restrictionInputExponent_bounds hn
  obtain ⟨c, D, hc, hD, H⟩ := bochnerRiesz_farField_norm (by omega : 1 ≤ n) hδ
  obtain ⟨B, hB, HB⟩ := OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_bochnerRiesz_compact_convolution hls hn
    (ENNReal.one_le_ofReal.mpr hp.1.le) ENNReal.ofReal_ne_top
    (show OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal (restrictionInputExponent n)) < δ by
      rw [bochnerRieszIndex_restrictionInputExponent hn]; exact hδ)
  refine ⟨c, D, 2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) * B, hc, hD, by positivity, ?_⟩
  intro R hR f hfm hfi hfp hfs T hT hRT hpi
  have he : ((n : ℝ) + 2 * δ + 1) / 2 - (n : ℝ) / restrictionInputExponent n = δ := by
    rw [div_restrictionInputExponent hn]
    ring
  have H := H R hR f hfm hfi hfs (restrictionInputExponent n) T hp.1.le hT hRT hpi
  rw [he] at H
  have HB := (HB f hfi hfp R hR hfs).2
  change eLpNorm (sphericalKernelConvolution (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f) _ _ ≤ _ at HB
  apply H.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ ENNReal.ofReal (2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) * T ^ δ) *
        (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) :=
      mul_le_mul' le_rfl HB
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem eLpNorm_compact_eq_restrict {n : ℕ} {f : Space n → ℂ} {R : ℝ}
    (hs : ∀ x, R < ‖x‖ → f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict (closedBall 0 R)) := by
  have he : (closedBall (0 : Space n) R).indicator f = f := by
    funext x
    by_cases hx : x ∈ closedBall (0 : Space n) R
    · simp only [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hs x (by simpa only [mem_closedBall, dist_zero_right, not_le] using hx)]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall, he]

theorem integral_norm_le_compact_Lp {n : ℕ} {f : Space n → ℂ} {R p : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0) (hp : 1 ≤ p) :
    ENNReal.ofReal (∫ x, ‖f x‖) ≤ eLpNorm f (ENNReal.ofReal p) volume *
      volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) := by
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.one_le_ofReal.mpr hp)
    (hf.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self (s := closedBall (0 : Space n) R)))
  rw [← eLpNorm_compact_eq_restrict hs 1,
    ← eLpNorm_compact_eq_restrict hs (ENNReal.ofReal p),
    Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith),
    div_one, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hf] at H
  exact H

theorem compact_ball_volume_factor {n : ℕ} {R p : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) :
    volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) ≤
      ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) := by
  have hs : 0 ≤ 1 - 1 / p := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
    simpa only [div_one] using sub_nonneg.mpr this
  rw [Measure.addHaar_closedBall volume _ (by linarith : 0 ≤ R)]
  simp only [Space, finrank_euclideanSpace_fin]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs]
  apply mul_le_mul' _ le_rfl
  calc
    _ ≤ ENNReal.ofReal (R ^ n) ^ (1 : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_le
        (ENNReal.one_le_ofReal.mpr (one_le_pow₀ hR)) (sub_le_self _ (by positivity))
    _ = _ := ENNReal.rpow_one _

theorem integral_norm_le_compact_Lp_polynomial {n : ℕ} {f : Space n → ℂ} {R p : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ENNReal.ofReal (∫ x, ‖f x‖) ≤ ENNReal.ofReal (R ^ n) *
      volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  calc
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume * volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) :=
      integral_norm_le_compact_Lp hf hs hp
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        (ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p)) :=
      mul_le_mul' le_rfl (compact_ball_volume_factor hR hp)
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def restrictionObservationRadius (n : ℕ) (R : ℝ) : ℝ := (2 + Real.pi) * R ^ (n + 2)

theorem restrictionObservationRadius_bounds (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    2 ≤ restrictionObservationRadius n R ∧ 2 * R ≤ restrictionObservationRadius n R ∧
      Real.pi / 2 ≤ restrictionObservationRadius n R := by
  have h1 : 1 ≤ R ^ (n + 2) := one_le_pow₀ hR
  have h2 : R ≤ R ^ (n + 2) := by
    calc
      R = R ^ 1 := (pow_one R).symm
      _ ≤ _ := pow_le_pow_right₀ hR (by omega)
  have hpi := Real.pi_pos
  unfold restrictionObservationRadius
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem restrictionObservationRadius_error (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (1 + R ^ 2) / restrictionObservationRadius n R * R ^ n ≤ 1 := by
  have hT : 0 < restrictionObservationRadius n R := by
    have := (restrictionObservationRadius_bounds n hR).1
    linarith
  rw [div_mul_eq_mul_div, div_le_one hT]
  have h1 : R ^ n ≤ R ^ (n + 2) := pow_le_pow_right₀ hR (by omega)
  have h2 : R ^ 2 * R ^ n = R ^ (n + 2) := by rw [← pow_add]; congr 1; omega
  unfold restrictionObservationRadius
  have hpi := mul_nonneg Real.pi_pos.le (pow_nonneg (by linarith : 0 ≤ R) (n + 2))
  nlinarith

theorem restrictionObservationRadius_power (n : ℕ) {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    restrictionObservationRadius n R ^ δ =
      (2 + Real.pi) ^ δ * R ^ (((n : ℝ) + 2) * δ) := by
  unfold restrictionObservationRadius
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le]
  norm_num

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem restriction_local_error_bound {n : ℕ} {f : Space n → ℂ} {R p D : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hR : 1 ≤ R) (hp : 1 ≤ p) (hD : 0 ≤ D) (S : ℝ≥0∞) :
    ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R * ∫ y, ‖f y‖) * S ≤
      ENNReal.ofReal D * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hT : 0 < restrictionObservationRadius n R := by
    have := (restrictionObservationRadius_bounds n hR).1
    linarith
  have he : D * (1 + R ^ 2) / restrictionObservationRadius n R * R ^ n ≤ D := by
    calc
      _ = D * ((1 + R ^ 2) / restrictionObservationRadius n R * R ^ n) := by ring
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left (restrictionObservationRadius_error n hR) hD
      _ = D := mul_one D
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * (1 + R ^ 2) / restrictionObservationRadius n R)]
  calc
    _ ≤ ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R) *
        (ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) *
          eLpNorm f (ENNReal.ofReal p) volume) * S := by
      gcongr
      exact integral_norm_le_compact_Lp_polynomial hf hs hR hp
    _ = (ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R) *
        ENNReal.ofReal (R ^ n)) *
        (volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S * eLpNorm f (ENNReal.ofReal p) volume) := by ring
    _ ≤ ENNReal.ofReal D *
        (volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S * eLpNorm f (ENNReal.ofReal p) volume) := by
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal he
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Local smoothing gives the critical diagonal restriction estimate on each
spatial ball, with an arbitrarily small power of its radius. -/
theorem localSmoothing_local_restriction_critical (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume →
      (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  let p := restrictionInputExponent n
  have hp : 1 < p := (restrictionInputExponent_bounds hn).1
  have hp0 : 0 < p := by linarith
  let δ := ε / ((n : ℝ) + 2)
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  have hδε : ((n : ℝ) + 2) * δ = ε := by
    dsimp [δ]
    field_simp
  obtain ⟨c, D, B, hc, hD, hB, H⟩ := bochnerRiesz_critical_farField hls hn hδ
  let A := ENNReal.ofReal (B * (2 + Real.pi) ^ δ)
  let S := OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / p)
  let V := volume (ball (0 : Space n) 1) ^ (1 - 1 / p)
  let E := ENNReal.ofReal D * V * S
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hs0 : 0 ≤ 1 - 1 / p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp.le
    simpa only [div_one] using sub_nonneg.mpr hh
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0
    (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne
  have hS : S ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (measure_lt_top (OAI.Analysis.Fourier.Restriction.sphereMeasure n) univ).ne
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) hS
  refine ⟨(ENNReal.ofReal c)⁻¹ * (A + E),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hE⟩), ?_⟩
  intro R hR f hfm hfi hfp hfs
  have hR0 : 0 < R := by linarith
  obtain ⟨hT, hRT, hpi⟩ := restrictionObservationRadius_bounds n hR
  have H := H R hR0.le f hfm hfi hfp hfs (restrictionObservationRadius n R) hT hRT hpi
  have HE := restriction_local_error_bound hfi hfs hR hp.le hD S
  change _ ≤ E * eLpNorm f (ENNReal.ofReal p) volume at HE
  rw [restrictionObservationRadius_power n hR0 δ, hδε] at H
  have hmain : ENNReal.ofReal (B * ((2 + Real.pi) ^ δ * R ^ ε)) =
      A * ENNReal.ofReal (R ^ ε) := by
    dsimp [A]
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  rw [hmain] at H
  have HQ : 1 ≤ ENNReal.ofReal (R ^ ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hR hε.le)
  have HH : ENNReal.ofReal c *
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (A + E) * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ A * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume +
          E * eLpNorm f (ENNReal.ofReal p) volume := H.trans (add_le_add le_rfl HE)
      _ ≤ A * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume +
          (E * ENNReal.ofReal (R ^ ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
        gcongr
        simpa only [mul_one] using mul_le_mul' (le_refl E) HQ
      _ = _ := by ring
  calc
    _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c *
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * ((A + E) * ENNReal.ofReal (R ^ ε) *
        eLpNorm f (ENNReal.ofReal p) volume) := mul_le_mul' le_rfl HH
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem localSmoothing_local_restriction (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, H⟩ := localSmoothing_local_restriction_critical hls hn hε
  refine ⟨C + 1, by finiteness, ?_⟩
  intro R hR f hfm hfi hfs
  by_cases hp : MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume
  · exact (H R hR f hfm hfi hp hfs).trans (by gcongr; exact le_self_add)
  · have he : eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume = ⊤ :=
      top_le_iff.mp (not_lt.mp (fun h => hp ⟨hfm.aestronglyMeasurable, h⟩))
    have hpos : 0 < R ^ ε := Real.rpow_pos_of_pos (by linarith) ε
    have hc0 : C + 1 ≠ 0 := by positivity
    rw [he, ENNReal.mul_top (mul_ne_zero hc0 (ENNReal.ofReal_pos.mpr hpos).ne')]
    exact le_top

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (x : Space n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ x v : ℝ) : ℂ)) * f x

theorem norm_restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (x : Space n) :
    ‖restrictionModulate v f x‖ = ‖f x‖ := by
  simp [restrictionModulate, Complex.norm_exp]

theorem measurable_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Measurable f) : Measurable (restrictionModulate v f) := by
  unfold restrictionModulate
  fun_prop

theorem integrable_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Integrable f) : Integrable (restrictionModulate v f) := by
  apply hf.norm.mono'
  · exact ((show Continuous (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x v : ℝ) : ℂ)))
      by fun_prop).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ (norm_restrictionModulate v f x).le

theorem eLpNorm_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (restrictionModulate v f) p volume = eLpNorm f p volume := by
  exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall (norm_restrictionModulate v f))

theorem angularFourier_restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (restrictionModulate v f) ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ξ + v) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier restrictionModulate
  apply integral_congr_ae
  filter_upwards [] with x
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem localSmoothing_local_restriction_translated (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) → ∀ v : Space n,
      eLpNorm (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω + v)) (ENNReal.ofReal (restrictionInputExponent n))
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, H⟩ := localSmoothing_local_restriction hls hn hε
  refine ⟨C, hC, ?_⟩
  intro R hR f hfm hfi hfs v
  have HM := H R hR (restrictionModulate v f) (measurable_restrictionModulate v hfm)
    (integrable_restrictionModulate v hfi) (fun x hx ↦ by simp [restrictionModulate, hfs x hx])
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularFourier (restrictionModulate v f) = fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω + v) :=
    funext (angularFourier_restrictionModulate v f)
  rwa [he, eLpNorm_restrictionModulate v hfm] at HM

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) (R : ℝ) (v : Space n) : Space n → ℂ :=
  restrictionModulate (-v) (fun x ↦ f (R⁻¹ • x))

theorem angularFourier_translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) {R : ℝ}
    (hR : 0 < R) (v ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump f R v) ξ =
      (R ^ n : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (R • (ξ - v)) := by
  rw [translatedFrequencyBump, angularFourier_restrictionModulate,
    OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate f (inv_pos.mpr hR)]
  simp only [inv_pow, inv_inv, sub_eq_add_neg]

theorem norm_translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) (R : ℝ) (v x : Space n) :
    ‖translatedFrequencyBump f R v x‖ = ‖f (R⁻¹ • x)‖ := norm_restrictionModulate _ _ _

theorem integrable_translatedFrequencyBump {n : ℕ} {f : Space n → ℂ} (hf : Integrable f)
    {R : ℝ} (hR : 0 < R) (v : Space n) : Integrable (translatedFrequencyBump f R v) :=
  integrable_restrictionModulate _ (hf.comp_smul (inv_ne_zero hR.ne'))

theorem translatedFrequencyBump_weight_bound {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (v : Space n) :
    Integrable (fun x ↦ ‖translatedFrequencyBump f R v x‖ * (1 + ‖x‖) ^ a) ∧
    (∫ x, ‖translatedFrequencyBump f R v x‖ * (1 + ‖x‖) ^ a) ≤
      (R ^ n * R ^ a) * ∫ x, ‖f x‖ * (1 + ‖x‖) ^ a := by
  simp only [norm_translatedFrequencyBump]
  exact dilated_schwartz_weight_bound f hR ha

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem translatedFrequencyBump_product_decay {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (Space n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ v w x : Space n,
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump f R v) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump g R w) ω) x‖ ≤
      C * (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, HC⟩ := sphericalExtension_fourier_product_decay hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 ≤ a := by
    dsimp [a]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let If : ℝ := ∫ y : Space n, ‖f y‖ * (1 + ‖y‖) ^ a
  let Ig : ℝ := ∫ y : Space n, ‖g y‖ * (1 + ‖y‖) ^ a
  have hIf : 0 ≤ If := by dsimp [If] <;> positivity
  have hIg : 0 ≤ Ig := by dsimp [Ig] <;> positivity
  refine ⟨C * If * Ig, by positivity, ?_⟩
  intro R hR v w x
  have hR0 : 0 < R := by linarith
  obtain ⟨hfi, hf⟩ := translatedFrequencyBump_weight_bound f hR ha v
  obtain ⟨hgi, hg⟩ := translatedFrequencyBump_weight_bound g hR ha w
  have H := HC _ _ (integrable_translatedFrequencyBump f.integrable hR0 v)
    (integrable_translatedFrequencyBump g.integrable hR0 w) hfi hgi x
  apply H.trans
  have hIfR : 0 ≤ ∫ y, ‖translatedFrequencyBump f R v y‖ * (1 + ‖y‖) ^ a := by positivity
  have hIgR : 0 ≤ ∫ y, ‖translatedFrequencyBump g R w y‖ * (1 + ‖y‖) ^ a := by positivity
  simp only [neg_div]
  change C * (∫ y, ‖translatedFrequencyBump f R v y‖ * (1 + ‖y‖) ^ a) *
      (∫ y, ‖translatedFrequencyBump g R w y‖ * (1 + ‖y‖) ^ a) * (1 + ‖x‖) ^ (-a) ≤ _
  calc
    _ ≤ C * ((R ^ n * R ^ a) * If) * ((R ^ n * R ^ a) * Ig) * (1 + ‖x‖) ^ (-a) := by
      gcongr
    _ = _ := by dsimp [a] <;> ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The positive-kernel quadratic form of Schur's test. Both integrals
are allowed to be infinite, so the lemma does not presuppose the bound
that it proves. -/
theorem schur_quadratic_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {k : X × X → ℝ≥0∞} (hk : Measurable k)
    {a : X → ℝ} (ha : Measurable a) (han : ∀ x, 0 ≤ a x)
    {A : ℝ≥0∞} (hrow : ∀ x, (∫⁻ z, k (x, z) ∂μ) ≤ A)
    (hcol : ∀ z, (∫⁻ x, k (x, z) ∂μ) ≤ A) :
    (∫⁻ w, ENNReal.ofReal (a w.1) * ENNReal.ofReal (a w.2) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
  have hsq (x : X) : ENNReal.ofReal (a x) ^ (2 : ℝ) = ENNReal.ofReal ((a x) ^ 2) := by
    simp only [ENNReal.rpow_two, pow_two, ENNReal.ofReal_mul (han x)]
  have hm1 : Measurable (fun w : X × X ↦ ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w) := by
    fun_prop
  have hm2 : Measurable (fun w : X × X ↦ ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) := by
    fun_prop
  have H1 : (∫⁻ w, ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod _ hm1.aemeasurable,
      ← lintegral_const_mul _ (ha.ennreal_ofReal.pow_const 2)]
    apply lintegral_mono
    intro x
    change (∫⁻ z, ENNReal.ofReal (a x) ^ (2 : ℝ) * k (x, z) ∂μ) ≤ _
    have hkr : Measurable (fun z ↦ k (x, z)) := by fun_prop
    rw [lintegral_const_mul _ hkr]
    calc
      _ ≤ ENNReal.ofReal (a x) ^ (2 : ℝ) * A := mul_le_mul le_rfl (hrow x) zero_le zero_le
      _ = _ := mul_comm _ _
  have H2 : (∫⁻ w, ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod_symm _ hm2.aemeasurable,
      ← lintegral_const_mul _ (ha.ennreal_ofReal.pow_const 2)]
    apply lintegral_mono
    intro z
    change (∫⁻ x, ENNReal.ofReal (a z) ^ (2 : ℝ) * k (x, z) ∂μ) ≤ _
    have hkc : Measurable (fun x ↦ k (x, z)) := by fun_prop
    rw [lintegral_const_mul _ hkc]
    calc
      _ ≤ ENNReal.ofReal (a z) ^ (2 : ℝ) * A := mul_le_mul le_rfl (hcol z) zero_le zero_le
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w + ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) ∂μ.prod μ := by
      apply lintegral_mono
      intro w
      have H : ENNReal.ofReal (a w.1) * ENNReal.ofReal (a w.2) ≤
          ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal (a w.1) ^ (2 : ℝ) + ENNReal.ofReal (a w.2) ^ (2 : ℝ)) := by
        rw [hsq, hsq, ← ENNReal.ofReal_mul (han _),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (a w.1 - a w.2)]
      calc
        _ ≤ (ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal (a w.1) ^ (2 : ℝ) + ENNReal.ofReal (a w.2) ^ (2 : ℝ))) * k w :=
          mul_le_mul H le_rfl zero_le zero_le
        _ = _ := by ring
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        ((∫⁻ w, ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w ∂μ.prod μ) +
          ∫⁻ w, ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w ∂μ.prod μ) := by
      have hm12 : Measurable (fun w : X × X ↦
          ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w + ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) := by
        fun_prop
      rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        (A * (∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ) +
          A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ) := by gcongr
    _ = _ := by
      rw [mul_add, ← add_mul]
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num

theorem schur_complex_quadratic_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K : X × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : Measurable f)
    {A : ℝ≥0∞} (hrow : ∀ x, (∫⁻ z, ‖K (x, z)‖ₑ ∂μ) ≤ A)
    (hcol : ∀ z, (∫⁻ x, ‖K (x, z)‖ₑ ∂μ) ≤ A) :
    ‖∫ w, f w.1 * star (f w.2) * K w ∂μ.prod μ‖ₑ ≤
      A * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have H := schur_quadratic_bound μ hK.enorm hf.norm (fun x ↦ norm_nonneg _) hrow hcol
  simp only [ofReal_norm] at H
  calc
    _ ≤ ∫⁻ w, ‖f w.1 * star (f w.2) * K w‖ₑ ∂μ.prod μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w, ‖f w.1‖ₑ * ‖f w.2‖ₑ * ‖K w‖ₑ ∂μ.prod μ := by
      apply lintegral_congr
      intro w
      simp
    _ ≤ _ := H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def integralKernel {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Y × X → ℂ) (f : X → ℂ) (y : Y) : ℂ :=
  ∫ x, K (y, x) * f x ∂μ

theorem integralKernel_congr_ae {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Y × X → ℂ) {f g : X → ℂ} (h : f =ᵐ[μ] g) :
    integralKernel μ K f = integralKernel μ K g := by
  funext y
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem measurable_integralKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {K : Y × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    Measurable (integralKernel μ K f) := by
  rw [integralKernel_congr_ae μ K hf.ae_eq_mk]
  have hm : StronglyMeasurable (fun z : Y × X ↦ K z * hf.mk f z.2) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact hm.integral_prod_right'.measurable

theorem integrable_kernel_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) (y : Y) :
    Integrable (fun x ↦ K (y, x) * f x) μ := by
  have hKm : Measurable (fun x ↦ K (y, x)) := by fun_prop
  apply (hf.norm.const_mul M).mono' (hKm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖K (y, x) * f x‖ ≤ M * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound (y, x)) (norm_nonneg _)

theorem integralKernel_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (y : Y) :
    integralKernel μ K (fun x ↦ f x + g x) y =
      integralKernel μ K f y + integralKernel μ K g y := by
  simp only [integralKernel, mul_add]
  exact integral_add (integrable_kernel_mul μ hK hbound hf y)
    (integrable_kernel_mul μ hK hbound hg y)

theorem lintegral_integralKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {A : ℝ≥0∞} (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hm : AEMeasurable (fun z : Y × X ↦ ‖K z‖ₑ * ‖f z.2‖ₑ) (ν.prod μ) :=
    hK.enorm.aemeasurable.mul hf.comp_snd.enorm
  calc
    _ ≤ ∫⁻ y, ∫⁻ x, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂μ ∂ν := by
      apply lintegral_mono
      intro y
      simpa only [integralKernel, enorm_mul] using
        (enorm_integral_le_lintegral_enorm (fun x ↦ K (y, x) * f x) (μ := μ))
    _ = ∫⁻ x, ∫⁻ y, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂ν ∂μ := lintegral_lintegral_swap hm
    _ ≤ ∫⁻ x, A * ‖f x‖ₑ ∂μ := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂ν) ≤ A * ‖f x‖ₑ
      have hKm : Measurable (fun y ↦ ‖K (y, x)‖ₑ) := by fun_prop
      rw [lintegral_mul_const _ hKm]
      exact mul_le_mul (hcol x) le_rfl zero_le zero_le
    _ = _ := lintegral_const_mul'' _ hf.enorm

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def gramKernel {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (K : Y × X → ℂ) (w : X × X) : ℂ :=
  ∫ y, K (y, w.1) * star (K (y, w.2)) ∂ν

theorem gramKernel_swap {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (K : Y × X → ℂ) (x z : X) :
    gramKernel ν K (z, x) = star (gramKernel ν K (x, z)) := by
  unfold gramKernel
  change _ = (starRingEnd ℂ) (∫ y, K (y, x) * star (K (y, z)) ∂ν)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with y
  simp [mul_comm]

theorem measurable_gramKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {K : Y × X → ℂ} (hK : Measurable K) :
    Measurable (gramKernel ν K) := by
  have hm : StronglyMeasurable (fun z : (X × X) × Y ↦
      K (z.2, z.1.1) * star (K (z.2, z.1.2))) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact hm.integral_prod_right'.measurable

theorem integralKernel_mul_star {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (K : Y × X → ℂ) (f : X → ℂ) (y : Y) :
    integralKernel μ K f y * star (integralKernel μ K f y) =
      ∫ w : X × X, (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂μ.prod μ := by
  unfold integralKernel
  change (∫ x, K (y, x) * f x ∂μ) *
    (starRingEnd ℂ) (∫ x, K (y, x) * f x ∂μ) = _
  rw [← integral_conj]
  exact (integral_prod_mul _ _).symm

theorem integrable_gram_integrand
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun z : Y × (X × X) ↦
      (K (z.1, z.2.1) * f z.2.1) * star (K (z.1, z.2.2) * f z.2.2))
      (ν.prod (μ.prod μ)) := by
  have hdom : Integrable (fun z : Y × (X × X) ↦ M ^ 2 * (‖f z.2.1‖ * ‖f z.2.2‖))
      (ν.prod (μ.prod μ)) :=
    (integrable_const (M ^ 2 : ℝ)).mul_prod (hf.norm.mul_prod hf.norm)
  have hF1 : AEStronglyMeasurable (fun z : Y × (X × X) ↦ f z.2.1) (ν.prod (μ.prod μ)) :=
    hf.aestronglyMeasurable.comp_fst.comp_snd
  have hF2 : AEStronglyMeasurable (fun z : Y × (X × X) ↦ f z.2.2) (ν.prod (μ.prod μ)) :=
    hf.aestronglyMeasurable.comp_snd.comp_snd
  have hK1 : Measurable (fun z : Y × (X × X) ↦ K (z.1, z.2.1)) := by fun_prop
  have hK2 : Measurable (fun z : Y × (X × X) ↦ K (z.1, z.2.2)) := by fun_prop
  apply hdom.mono' ((hK1.aestronglyMeasurable.mul hF1).mul (hK2.aestronglyMeasurable.mul hF2).star)
  filter_upwards [] with z
  change ‖(K (z.1, z.2.1) * f z.2.1) * star (K (z.1, z.2.2) * f z.2.2)‖ ≤
    M ^ 2 * (‖f z.2.1‖ * ‖f z.2.2‖)
  simp only [norm_mul, norm_star]
  calc
    _ ≤ (M * ‖f z.2.1‖) * (M * ‖f z.2.2‖) := by gcongr <;> apply hbound
    _ = _ := by ring

/-- The `TT*` identity for the actual integral operator, justified by
absolute integrability of the three-variable integrand. -/
theorem integralKernel_gram_identity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫ y, integralKernel μ K f y * star (integralKernel μ K f y) ∂ν) =
      ∫ w : X × X, f w.1 * star (f w.2) * gramKernel ν K w ∂μ.prod μ := by
  calc
    _ = ∫ y, (∫ w : X × X,
        (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂μ.prod μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact integralKernel_mul_star μ K f y
    _ = ∫ w : X × X, (∫ y,
        (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂ν) ∂μ.prod μ :=
      integral_integral_swap (integrable_gram_integrand μ ν hK hM hbound hf)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with w
      rw [gramKernel, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [star_mul]
      ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z ω ξ : Space n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω

theorem localizedFourierKernel_eq {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    localizedFourierKernel u R z ω ξ =
      Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
        ((R ^ n : ℝ) : ℂ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • (ω - ξ)) := by
  rw [localizedFourierKernel, angularFourier_translatedFrequencyBump u hR]
  simp only [Complex.real_smul, mul_assoc]

theorem continuous_localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z : Space n) :
    Continuous (fun p : Space n × Space n ↦ localizedFourierKernel u R z p.1 p.2) := by
  simp_rw [localizedFourierKernel_eq u hR]
  have hF := continuous_angularFourier u.integrable
  fun_prop

theorem norm_localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    ‖localizedFourierKernel u R z ω ξ‖ = R ^ n * ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • (ω - ξ))‖ := by
  rw [localizedFourierKernel_eq u hR]
  simp [Complex.norm_exp, abs_of_pos hR]

theorem star_fourier_translatedFrequencyBump {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    {R : ℝ} (hR : 0 < R) (ξ ω : Space n) :
    star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω) =
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω := by
  rw [angularFourier_translatedFrequencyBump u hR]
  simp only [star_smul, star_trivial, hu]

theorem localizedFourierKernel_gram {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    {R : ℝ} (hR : 0 < R) (z w ξ η : Space n) :
    (∫ ω, localizedFourierKernel u R z ω ξ *
      star (localizedFourierKernel u R w ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R η) ω) (w - z) := by
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [localizedFourierKernel, localizedFourierKernel, star_mul,
    star_fourier_translatedFrequencyBump u hu hR]
  have hstar : star (Complex.exp (-Complex.I * ((inner ℝ w ω : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ)) := by
    simp [← Complex.exp_conj]
  rw [hstar]
  change _ = Complex.exp (Complex.I * ((inner ℝ (w - z) ω : ℝ) : ℂ)) * _
  rw [inner_sub_left, Complex.ofReal_sub]
  have hexp : Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((inner ℝ w ω : ℝ) : ℂ) - ((inner ℝ z ω : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ))) *
      (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R η) ω) := by ring
    _ = _ := by rw [hexp]

theorem localizedFourierKernel_gram_decay {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z w ξ η : Space n,
      ‖∫ ω, localizedFourierKernel u R z ω ξ *
        star (localizedFourierKernel u R w ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      C * (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
        (1 + dist z w) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, H⟩ := translatedFrequencyBump_product_decay hn u u
  refine ⟨C, hC, ?_⟩
  intro R hR z w ξ η
  rw [localizedFourierKernel_gram u hu (by linarith)]
  simpa only [dist_eq_norm, norm_sub_rev] using H R hR ξ η (w - z)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem packetCap_subset_nearby_ball {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {x : Space n} (hx : |‖x‖ - 1| ≤ δ) :
    OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x) ⊆ ball x (2 * δ) := by
  have hx0 : 0 < ‖x‖ := by have := (abs_le.mp hx).1; linarith
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have hxu : x = ‖x‖ • u := by simp [u, smul_smul, hx0.ne']
  have hdist : dist u x = |‖x‖ - 1| := by
    rw [dist_eq_norm]
    nth_rw 1 [hxu]
    rw [show u - ‖x‖ • u = (1 - ‖x‖) • u by simp [sub_smul], norm_smul, hu,
      mul_one, Real.norm_eq_abs, abs_sub_comm]
  intro ω hω
  rw [mem_ball]
  have hcap : dist ω u ≤ δ / 32 := by simpa only [dist_eq_norm] using hω.2
  calc
    dist ω x ≤ dist ω u + dist u x := dist_triangle _ _ _
    _ ≤ δ / 32 + δ := add_le_add hcap (by simpa only [hdist] using hx)
    _ < 2 * δ := by linarith

theorem sphere_neighborhood_mass_lower {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ x : Space n,
      |‖x‖ - 1| ≤ δ → ENNReal.ofReal (c * δ ^ (n - 1)) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x (2 * δ)) := by
  obtain ⟨c, C, hc, hC, H⟩ := packetCap_real_comparable hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf x hx
  have hx0 : 0 < ‖x‖ := by have := (abs_le.mp hx).1; linarith
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have HL := (H δ (‖x‖⁻¹ • x) hδ (by linarith) hu).1
  calc
    _ ≤ ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x))) :=
      ENNReal.ofReal_le_ofReal HL
    _ = OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x)) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := measure_mono (packetCap_subset_nearby_ball hδ hδhalf hx)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sphere_ball_mass_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ x : Space n,
      OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
  obtain ⟨c, A, hc, hA, H⟩ := packetCap_real_comparable hn
  let m := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let C := (A + m + 1) * 64 ^ (n - 1)
  refine ⟨C, by dsimp [C] <;> positivity, ?_⟩
  intro ρ hρ x
  have hcoeff : A ≤ A + m + 1 := by linarith
  have hfull : OAI.Analysis.Fourier.Restriction.sphereMeasure n univ = ENNReal.ofReal m := by
    dsimp [m]
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases hsmall : 64 * ρ ≤ 1
  · by_cases hex : ∃ v : Space n, ‖v‖ = 1 ∧ dist v x < ρ
    · obtain ⟨v, hv, hvx⟩ := hex
      have hsub : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v) := by
        apply measure_mono_ae
        filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
        intro hωx
        refine ⟨hω, ?_⟩
        have ht := dist_triangle ω x v
        have hωx' : dist ω x < ρ := hωx
        rw [dist_comm x v] at ht
        rw [← dist_eq_norm]
        linarith
      have hcap := (H (64 * ρ) v (by positivity) hsmall hv).2
      calc
        _ ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v) := hsub
        _ = ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v)) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (A * (64 * ρ) ^ (n - 1)) := ENNReal.ofReal_le_ofReal hcap
        _ ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [C]
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    · have hzero : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) = 0 := by
        have hle : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n ∅ := by
          apply measure_mono_ae
          filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
          intro hmem
          exact False.elim (hex ⟨ω, hω, hmem⟩)
        simpa only [measure_empty, nonpos_iff_eq_zero] using hle
      rw [hzero]
      exact bot_le
  · have hone : 1 ≤ (64 * ρ) ^ (n - 1) := one_le_pow₀ (by linarith)
    calc
      _ ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal m := hfull
      _ ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        rw [mul_assoc, ← mul_pow]
        calc
          m ≤ A + m + 1 := by linarith
          _ ≤ (A + m + 1) * (64 * ρ) ^ (n - 1) := le_mul_of_one_le_right (by positivity) hone

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem localizedFourierKernel_eq_zero {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) (h : R⁻¹ ≤ dist ω ξ) :
    localizedFourierKernel u R z ω ξ = 0 := by
  rw [localizedFourierKernel_eq u hR, hu, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm]
  have H := mul_le_mul_of_nonneg_left h hR.le
  rw [mul_inv_cancel₀ hR.ne'] at H
  linarith

theorem enorm_localizedFourierKernel_le_indicator {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    ‖localizedFourierKernel u R z ω ξ‖ₑ ≤
      (ball ξ R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ω := by
  by_cases h : ω ∈ ball ξ R⁻¹
  · rw [indicator_of_mem h, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_localizedFourierKernel u hR]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu (R • (ω - ξ))) (pow_nonneg hR.le n)
  · rw [indicator_of_notMem h, localizedFourierKernel_eq_zero u hs hR z ω ξ (by
      simpa only [mem_ball, not_lt] using h)]
    simp

theorem lintegral_localizedFourierKernel_le_ball {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    (μ : Measure (Space n)) {R : ℝ} (hR : 0 < R) (z ξ : Space n) :
    (∫⁻ ω, ‖localizedFourierKernel u R z ω ξ‖ₑ ∂μ) ≤
      ENNReal.ofReal (R ^ n) * μ (ball ξ R⁻¹) := by
  calc
    _ ≤ ∫⁻ ω, (ball ξ R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ω ∂μ :=
      lintegral_mono (enorm_localizedFourierKernel_le_indicator u hu hs hR z · ξ)
    _ = _ := by rw [lintegral_indicator measurableSet_ball]; simp

theorem localizedFourierKernel_column {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ z ξ : Space n,
      (∫⁻ ω, ‖localizedFourierKernel u R z ω ξ‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, HC⟩ := sphere_ball_mass_upper hn
  refine ⟨C, hC, ?_⟩
  intro R hR z ξ
  have hp : R ^ n = R ^ (n - 1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have he : R ^ n * (C * (R⁻¹) ^ (n - 1)) = C * R := by
    rw [hp, inv_pow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (R ^ n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ R⁻¹) :=
      lintegral_localizedFourierKernel_le_ball u hu hs _ hR z ξ
    _ ≤ ENNReal.ofReal (R ^ n) * ENNReal.ofReal (C * (R⁻¹) ^ (n - 1)) :=
      mul_le_mul' le_rfl (HC R⁻¹ (inv_pos.mpr hR) ξ)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), he]

theorem localizedFourierKernel_row {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω : Space n) :
    (∫⁻ ξ, ‖localizedFourierKernel u R z ω ξ‖ₑ) ≤ volume (ball (0 : Space n) 1) := by
  have hpoint (ξ : Space n) : ‖localizedFourierKernel u R z ω ξ‖ₑ ≤
      (ball ω R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ξ := by
    have H := enorm_localizedFourierKernel_le_indicator u hu hs hR z ω ξ
    by_cases h : ξ ∈ ball ω R⁻¹
    · have h' : ω ∈ ball ξ R⁻¹ := by simpa only [mem_ball, dist_comm] using h
      simpa only [indicator_of_mem h, indicator_of_mem h'] using H
    · have h' : ω ∉ ball ξ R⁻¹ := by simpa only [mem_ball, dist_comm] using h
      simpa only [indicator_of_notMem h, indicator_of_notMem h'] using H
  calc
    _ ≤ ∫⁻ ξ, (ball ω R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ξ := lintegral_mono hpoint
    _ = ENNReal.ofReal (R ^ n) * volume (ball ω R⁻¹) := by
      rw [lintegral_indicator measurableSet_ball]; simp
    _ = volume (ball (0 : Space n) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ (inv_pos.mpr hR)]
      simp only [Space, finrank_euclideanSpace_fin]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le n), ← mul_pow,
        mul_inv_cancel₀ hR.ne', one_pow, ENNReal.ofReal_one, one_mul]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem lintegral_gramKernel_le_of_row_column
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {K : Y × X → ℂ} (hK : Measurable K) {A B : ℝ≥0∞}
    (hrow : ∀ y, (∫⁻ z, ‖K (y, z)‖ₑ ∂μ) ≤ B)
    (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A) (x : X) :
    (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B * A := by
  have hm : Measurable (fun w : X × Y ↦ ‖K (w.2, x)‖ₑ * ‖K (w.2, w.1)‖ₑ) := by
    fun_prop
  have hx : Measurable (fun y ↦ ‖K (y, x)‖ₑ) := by fun_prop
  calc
    _ ≤ ∫⁻ z, ∫⁻ y, ‖K (y, x)‖ₑ * ‖K (y, z)‖ₑ ∂ν ∂μ := by
      apply lintegral_mono
      intro z
      simpa only [gramKernel, ← ofReal_norm, norm_mul, norm_star,
        ENNReal.ofReal_mul (norm_nonneg _)] using
        enorm_integral_le_lintegral_enorm (μ := ν) (fun y ↦ K (y, x) * star (K (y, z)))
    _ = ∫⁻ y, ∫⁻ z, ‖K (y, x)‖ₑ * ‖K (y, z)‖ₑ ∂μ ∂ν :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, ‖K (y, x)‖ₑ * B ∂ν := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul' le_rfl (hrow y)
    _ = B * ∫⁻ y, ‖K (y, x)‖ₑ ∂ν := by
      simp_rw [mul_comm _ B]
      exact lintegral_const_mul B hx
    _ ≤ B * A := mul_le_mul' le_rfl (hcol x)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem separated_decay_bound {a P D R N d : ℝ}
    (ha : 0 < a) (hP : P ≤ D * a) (hD : 1 ≤ D * a)
    (hR : 1 ≤ R) (hN : 1 ≤ N) (hsep : R ^ D * N ^ D ≤ d) :
    R ^ P * (1 + d) ^ (-a) ≤ N⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hN0 : 0 < N := by linarith
  have hd : 0 < d := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hN0 _)) hsep
  have hden : R ^ P * N ≤ (1 + d) ^ a := by
    calc
      _ ≤ R ^ (D * a) * N ^ (D * a) := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le hR hP
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hD
        · exact hN0.le
        · positivity
      _ = (R ^ D * N ^ D) ^ a := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le,
          ← Real.rpow_mul hN0.le]
      _ ≤ (1 + d) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha.le
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + d)]
  rw [← div_eq_mul_inv, ← one_div N,
    div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1 + d) a) hN0, one_mul]
  exact hden

theorem sparse_dimension_decay {n : ℕ} (hn : 2 ≤ n) {R N d : ℝ}
    (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hsep : R ^ ((16 : ℝ) * n) * N ^ ((16 : ℝ) * n) ≤ d) :
    (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
      (1 + d) ^ (-((n : ℝ) - 1) / 2) ≤ N⁻¹ := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a] <;> linarith
  have hR0 : 0 < R := by linarith
  have hsq : (R ^ n * R ^ a) ^ 2 = R ^ (2 * ((n : ℝ) + a)) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_add hR0, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hR0.le]
    congr 1
    ring
  simp only [neg_div]
  change (R ^ n * R ^ a) ^ 2 * (1 + d) ^ (-a) ≤ _
  rw [hsq]
  apply separated_decay_bound ha (D := 16 * n) _ _ hR hN hsep
  · dsimp [a]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  · dsimp [a]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def indexedLocalizedKernel {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Fin N → Space n) (p : Space n × (Fin N × Space n)) : ℂ :=
  localizedFourierKernel u R (z p.2.1) p.1 p.2.2

theorem measurable_indexedLocalizedKernel {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z : Fin N → Space n) :
    Measurable (indexedLocalizedKernel u R z) := by
  have hz : Measurable z := measurable_of_finite z
  have hF := (continuous_angularFourier u.integrable).measurable
  unfold indexedLocalizedKernel
  simp_rw [localizedFourierKernel_eq u hR]
  fun_prop

theorem norm_indexedLocalizedKernel_le {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (z : Fin N → Space n) (p : Space n × (Fin N × Space n)) :
    ‖indexedLocalizedKernel u R z p‖ ≤ R ^ n := by
  rw [indexedLocalizedKernel, norm_localizedFourierKernel u hR]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hu _) (pow_nonneg hR.le n)

theorem finite_diagonal_sum_le {N : ℕ} (i : Fin N) (f : Fin N → ℝ≥0∞)
    {A D : ℝ≥0∞} (hi : f i ≤ A) (hj : ∀ j, j ≠ i → f j ≤ D) :
    ∑ j, f j ≤ A + (N : ℝ≥0∞) * D := by
  have H (j : Fin N) : f j ≤ (if j = i then A else 0) + D := by
    by_cases h : j = i
    · subst j
      simpa only [ite_eq_left] using hi.trans (le_add_right le_rfl)
    · simpa only [ite_eq_right h, zero_add] using hj j h
  calc
    _ ≤ ∑ j, ((if j = i then A else 0) + D) := Finset.sum_le_sum (fun j _ ↦ H j)
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem indexedLocalizedKernel_gram_bound {n : ℕ} (hn : 2 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hr : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ ν : Measure (Space n), SFinite ν → ν ≤ volume → ∀ x : Fin N × Space n,
      (∫⁻ y, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (indexedLocalizedKernel u R z) (x, y)‖ₑ
        ∂(Measure.count.prod ν)) ≤
        volume (ball (0 : Space n) 1) * ENNReal.ofReal (A * R) +
          ENNReal.ofReal B * ν univ := by
  obtain ⟨A, hA, HA⟩ := localizedFourierKernel_column (by omega : 1 ≤ n) u hu hs
  obtain ⟨B, hB, HB⟩ := localizedFourierKernel_gram_decay (by omega : 1 ≤ n) u hr
  refine ⟨A, B, hA, hB, ?_⟩
  intro N R hR z hsep ν hνfinite hν x
  let := hνfinite
  have hR0 : 0 < R := by linarith
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt x.1.isLt)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt x.1.isLt)
  have hNm : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let K := indexedLocalizedKernel u R z
  have hK : Measurable K := measurable_indexedLocalizedKernel u hR0 z
  have hG : Measurable (fun y : Fin N × Space n ↦ ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, y)‖ₑ) := by
    have := measurable_gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hK
    fun_prop
  rw [lintegral_prod _ hG.aemeasurable, lintegral_count, tsum_fintype]
  have hdiag : (∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (x.1, η))‖ₑ ∂ν) ≤
      volume (ball (0 : Space n) 1) * ENNReal.ofReal (A * R) := by
    have hrow (ω : Space n) : (∫⁻ η, ‖localizedFourierKernel u R (z x.1) ω η‖ₑ ∂ν) ≤
        volume (ball (0 : Space n) 1) :=
      (lintegral_mono' hν le_rfl).trans (localizedFourierKernel_row u hu hs hR0 (z x.1) ω)
    exact lintegral_gramKernel_le_of_row_column ν (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
      (K := fun p : Space n × Space n ↦ localizedFourierKernel u R (z x.1) p.1 p.2)
      (continuous_localizedFourierKernel u hR0 (z x.1)).measurable hrow (HA R hR0 (z x.1)) x.2
  have hoff (j : Fin N) (hj : j ≠ x.1) :
      (∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (j, η))‖ₑ ∂ν) ≤
      ENNReal.ofReal (B / N) * ν univ := by
    calc
      _ ≤ ∫⁻ _η : Space n, ENNReal.ofReal (B / N) ∂ν := by
        apply lintegral_mono
        intro η
        dsimp only
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have H := HB R hR (z x.1) (z j) x.2 η
        have hsep' : R ^ ((16 : ℝ) * n) * (N : ℝ) ^ ((16 : ℝ) * n) ≤ dist (z x.1) (z j) := by
          rw [show (16 : ℝ) * n = ((16 * n : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast, Real.rpow_natCast]
          exact hsep x.1 j (Ne.symm hj)
        have Hd := sparse_dimension_decay hn hR hNm hsep'
        change ‖∫ ω, localizedFourierKernel u R (z x.1) ω x.2 *
          star (localizedFourierKernel u R (z j) ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤ B / N
        apply H.trans
        calc
          _ = B * ((R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
            (1 + dist (z x.1) (z j)) ^ (-((n : ℝ) - 1) / 2)) := by ring
          _ ≤ B * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left Hd hB
          _ = _ := by rw [div_eq_mul_inv]
      _ = _ := lintegral_const _
  have Hsum := finite_diagonal_sum_le x.1
    (fun j ↦ ∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (j, η))‖ₑ ∂ν) hdiag hoff
  apply Hsum.trans
  have hscale : (N : ℝ≥0∞) * ENNReal.ofReal (B / N) = ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  rw [← mul_assoc, hscale]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem norm_integralKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) (y : Y) :
    ‖integralKernel μ K f y‖ ≤ M * ∫ x, ‖f x‖ ∂μ := by
  calc
    _ ≤ ∫ x, ‖K (y, x) * f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖f x‖ ∂μ := by
      apply integral_mono (integrable_kernel_mul μ hK hbound hf y).norm (hf.norm.const_mul M)
      intro x
      change ‖K (y, x) * f x‖ ≤ M * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

theorem lintegral_sq_eq_enorm_integral_mul_star
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {u : Y → ℂ} (hu : MemLp u 2 ν) :
    (∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν) = ‖∫ y, u y * star (u y) ∂ν‖ₑ := by
  have hi : Integrable (fun y ↦ ‖u y‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hu.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have he (y : Y) : u y * star (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
    change u y * (starRingEnd ℂ) (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ)
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' (u y)
  simp_rw [he]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun y ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun y ↦ sq_nonneg _))]
  apply lintegral_congr
  intro y
  simp only [ENNReal.rpow_two, pow_two, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]

theorem lintegral_sq_integralKernel_le_of_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {B : ℝ≥0∞} (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hfm : Measurable f) (hf : Integrable f μ) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ^ (2 : ℝ) ∂ν) ≤
      B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hT : MemLp (integralKernel μ K f) 2 ν :=
    MemLp.of_bound (measurable_integralKernel μ hK hf.aestronglyMeasurable).aestronglyMeasurable
      (M * ∫ x, ‖f x‖ ∂μ) (Filter.Eventually.of_forall (norm_integralKernel_le μ hK hbound hf))
  rw [lintegral_sq_eq_enorm_integral_mul_star ν hT,
    integralKernel_gram_identity μ ν hK hM hbound hf]
  apply schur_complex_quadratic_bound μ (measurable_gramKernel ν hK) hfm hgram
  intro z
  have he (x : X) : ‖gramKernel ν K (x, z)‖ₑ = ‖gramKernel ν K (z, x)‖ₑ := by
    rw [gramKernel_swap ν K z x]
    simp
  simp_rw [he]
  exact hgram z

theorem lintegral_sq_integralKernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {B : ℝ≥0∞} (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ^ (2 : ℝ) ∂ν) ≤
      B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Integrable g μ := hf.congr hfg
  rw [integralKernel_congr_ae μ K hfg]
  have H := lintegral_sq_integralKernel_le_of_measurable μ ν hK hM hbound hgram
    hf.aestronglyMeasurable.measurable_mk hg
  have he : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx]
  rwa [he] at H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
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

/-- The low-amplitude term in Marcinkiewicz interpolation, evaluated by
Tonelli. Together with the weighted-tail identity this gives the complete
`L1`/`L2` interpolation estimate. -/
theorem lintegral_weighted_head_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
        ENNReal.ofReal t ^ (p - 3)) =
      ENNReal.ofReal (1 / (2 - p)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | f z.1 ≤ z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.1) ^ (2 : ℝ) * ENNReal.ofReal z.2 ^ (p - 3))
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const (2 : ℝ)).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - 3))).indicator
      (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have hleft (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
        ENNReal.ofReal t ^ (p - 3) := by
    change (∫⁻ x, {x | f x ≤ t}.indicator
      (fun x ↦ ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const (2 : ℝ))]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (2 - p)) * ENNReal.ofReal (f x) ^ p := by
    by_cases hx0 : f x = 0
    · simp [F, Set.indicator_apply, hx0, show 0 < p by linarith]
    have hx : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx0)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (f x)).indicator
      (fun t ↦ ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (by intro t ht; exact hx.trans_le ht),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
      lintegral_power_Ici hx (by linarith)]
    have hd : 0 < 2 - p := by linarith
    simp only [show p - 3 + 1 = p - 2 by ring, show -(p - 3) - 1 = 2 - p by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_pos hx,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal (f x) ^ (p - 2) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top]
      congr 1
      ring
    simp only [div_eq_mul_inv, one_mul]
    rw [← mul_assoc, he, mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x, t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t ↦ F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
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

/-- The layer-cake part of Marcinkiewicz interpolation between exponents
one and two. The domain and target measures may differ; no a priori
integrability of the target is assumed. -/
theorem power_moment_le_of_two_truncations
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {A B : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
      B / ENNReal.ofReal t ^ (2 : ℝ) *
        (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have htail : Measurable (fun t : ℝ ↦
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2)) := by
    convert (measurable_tailMoment μ hf 1).mul
      (measurable_id.ennreal_ofReal.pow_const (p - 2)) using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    simp only [Pi.mul_apply, ENNReal.rpow_one, id_eq]
  have hhead : Measurable (fun t : ℝ ↦
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) * ENNReal.ofReal t ^ (p - 3)) := by
    convert (measurable_headMoment μ hf 2).mul
      (measurable_id.ennreal_ofReal.pow_const (p - 3)) using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    rfl
  have hAtail : Measurable (fun t : ℝ ↦ (A * ENNReal.ofReal p) *
      ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2))) := by
    convert (measurable_const (a := A * ENNReal.ofReal p)).mul htail using 1
    all_goals try with_reducible_and_instances rfl
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (A * ENNReal.ofReal p) *
          ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2)) +
        (B * ENNReal.ofReal p) *
          ((∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) * ENNReal.ofReal t ^ (p - 3)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 := ENNReal.ofReal_ne_zero_iff.mpr ht
      have he1 : ENNReal.ofReal t ^ (p - 2) = ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t := by
        simpa only [show p - 1 - 1 = p - 2 by ring, ENNReal.rpow_one] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 1 ht0 ENNReal.ofReal_ne_top
      have he2 : ENNReal.ofReal t ^ (p - 3) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ (2 : ℝ) := by
        simpa only [show p - 1 - 2 = p - 3 by ring] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 2 ht0 ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
            B / ENNReal.ofReal t ^ (2 : ℝ) *
              (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ)) *
            ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by gcongr; exact hweak t ht
        _ = _ := by
          rw [he1, he2]
          simp only [div_eq_mul_inv]
          ring
    _ = (A * ENNReal.ofReal p) * (ENNReal.ofReal (1 / (p - 1)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) +
        (B * ENNReal.ofReal p) * (ENNReal.ofReal (1 / (2 - p)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by
      rw [lintegral_add_left hAtail,
        lintegral_const_mul _ htail, lintegral_const_mul _ hhead,
        OAI.Analysis.Fourier.SquareFunction.lintegral_weighted_tail μ hf hfn (by linarith : -1 < p - 2),
        lintegral_weighted_head_square μ hf hfn hp hp2]
      simp only [show p - 2 + 1 = p - 1 by ring, show p - 2 + 2 = p by ring]
    _ = _ := by
      have h1 : ENNReal.ofReal p * ENNReal.ofReal (1 / (p - 1)) = ENNReal.ofReal (p / (p - 1)) := by
        rw [← ENNReal.ofReal_mul hp0.le]
        congr 1
        ring
      have h2 : ENNReal.ofReal p * ENNReal.ofReal (1 / (2 - p)) = ENNReal.ofReal (p / (2 - p)) := by
        rw [← ENNReal.ofReal_mul hp0.le]
        congr 1
        ring
      simp only [← mul_assoc, add_mul]
      rw [mul_assoc A (ENNReal.ofReal p) (ENNReal.ofReal (1 / (p - 1))), h1,
        mul_assoc B (ENNReal.ofReal p) (ENNReal.ofReal (1 / (2 - p))), h2]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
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
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The actual truncation argument for an additive operator with strong
`L¹` and `L²` bounds. The second constant is the square-energy constant.
No target integrability is assumed. -/
theorem operator_half_moment_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x ↦ g x + h x) y = T g y + T h y)
    {A B : ℝ≥0∞}
    (h1 : ∀ g, Integrable g μ → (∫⁻ y, ‖T g y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (h2 : ∀ g, Integrable g μ → MemLp g 2 μ →
      (∫⁻ y, ‖T g y‖ₑ ^ (2 : ℝ) ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ y, ENNReal.ofReal (‖T f y‖ / 2) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have H := power_moment_le_of_two_truncations μ ν hf.norm
    ((hTm f hf1).norm.div_const 2) (fun x ↦ norm_nonneg _) (fun y ↦ by positivity) hp hp2
      (A := A) (B := B)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hhi := integrable_amplitudeHigh hf hf1 t
  have hlo := integrable_amplitudeLow hf hf1 t
  have hlo2 := memLp_amplitudeLow_two hf hf1 ht.le
  have htriangle (y : Y) : ‖T f y‖ ≤
      ‖T (amplitudeHigh f t) y‖ + ‖T (amplitudeLow f t) y‖ := by
    have heq := hadd (amplitudeHigh f t) (amplitudeLow f t) hhi hlo y
    rw [amplitudeHigh_add_low] at heq
    rw [heq]
    exact norm_add_le _ _
  have hhigh : ν {y | t < ‖T (amplitudeHigh f t) y‖} ≤
      A / ENNReal.ofReal t * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ∂μ := by
    have HM := measure_norm_gt_le_moment ν (hTm _ hhi) (by norm_num : (0 : ℝ) < 1) ht
    simp only [ENNReal.rpow_one] at HM
    calc
      _ ≤ (∫⁻ y, ‖T (amplitudeHigh f t) y‖ₑ ∂ν) / ENNReal.ofReal t := HM
      _ ≤ (A * ∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) / ENNReal.ofReal t := by gcongr; exact h1 _ hhi
      _ = _ := by rw [lintegral_amplitudeHigh μ hf]; simp only [div_eq_mul_inv] <;> ring
  have hlow : ν {y | t < ‖T (amplitudeLow f t) y‖} ≤
      B / ENNReal.ofReal t ^ (2 : ℝ) *
        ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (amplitudeLow f t) y‖ₑ ^ (2 : ℝ) ∂ν) / ENNReal.ofReal t ^ (2 : ℝ) :=
        measure_norm_gt_le_moment ν (hTm _ hlo) (by norm_num) ht
      _ ≤ (B * ∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ (2 : ℝ) ∂μ) /
          ENNReal.ofReal t ^ (2 : ℝ) := by gcongr; exact h2 _ hlo hlo2
      _ = _ := by rw [lintegral_amplitudeLow_sq μ hf]; simp only [div_eq_mul_inv] <;> ring
  calc
    _ ≤ ν ({y | t < ‖T (amplitudeHigh f t) y‖} ∪ {y | t < ‖T (amplitudeLow f t) y‖}) := by
      apply measure_mono
      intro y hy
      change t < ‖T f y‖ / 2 at hy
      by_contra hc
      have hc' := not_or.mp hc
      have hh : ‖T (amplitudeHigh f t) y‖ ≤ t := le_of_not_gt hc'.1
      have hl : ‖T (amplitudeLow f t) y‖ ≤ t := le_of_not_gt hc'.2
      have := htriangle y
      linarith
    _ ≤ ν {y | t < ‖T (amplitudeHigh f t) y‖} + ν {y | t < ‖T (amplitudeLow f t) y‖} :=
      measure_union_le _ _
    _ ≤ _ := add_le_add hhigh hlow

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

/-- A strong `Lᵖ` interpolation estimate for `1 < p < 2`, obtained
directly from additive decomposition and the endpoint energy estimates. -/
theorem eLpNorm_operator_le_of_L1_L2
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x ↦ g x + h x) y = T g y + T h y)
    {A B : ℝ≥0∞}
    (h1 : ∀ g, Integrable g μ → (∫⁻ y, ‖T g y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (h2 : ∀ g, Integrable g μ → MemLp g 2 μ →
      (∫⁻ y, ‖T g y‖ₑ ^ (2 : ℝ) ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      2 * (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ :=
  eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf1) (by linarith)
    (operator_half_moment_le μ ν T hTm hadd h1 h2 hf hf1 hp hp2)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The sparse-summation kernel criterion: a column `L¹` estimate and a
Schur bound for the actual Gram kernel imply the full intermediate `Lᵖ`
estimate. This includes the `TT*` and interpolation arguments. -/
theorem eLpNorm_integralKernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {A B : ℝ≥0∞}
    (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A)
    (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hfm : Measurable f) (hf : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    eLpNorm (integralKernel μ K f) (ENNReal.ofReal p) ν ≤
      2 * (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  apply eLpNorm_operator_le_of_L1_L2 μ ν (integralKernel μ K)
    (fun g hg ↦ measurable_integralKernel μ hK hg.aestronglyMeasurable)
    (fun g h hg hh y ↦ integralKernel_add μ hK hbound hg hh y)
    (fun g hg ↦ lintegral_integralKernel_le μ ν hK hg.aestronglyMeasurable hcol)
    (fun g hg _ ↦ lintegral_sq_integralKernel_le μ ν hK hM hbound hgram hg) hfm hf hp hp2

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sparse_integralKernel_bound {n : ℕ} (hn : 2 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hr : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {V : ℝ≥0∞} (hV : V ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ ν : Measure (Space n), IsFiniteMeasure ν → ν ≤ volume → ν univ ≤ V →
      ∀ f : Fin N × Space n → ℂ, Measurable f → Integrable f (Measure.count.prod ν) →
      eLpNorm (integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) f)
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal R ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) (Measure.count.prod ν) := by
  obtain ⟨a, ha, Ha⟩ := localizedFourierKernel_column (by omega : 1 ≤ n) u hu hs
  obtain ⟨b, d, hb, hd, Hb⟩ := indexedLocalizedKernel_gram_bound hn u hu hr hs
  let E := volume (ball (0 : Space n) 1) * ENNReal.ofReal b + ENNReal.ofReal d * V
  let Q := ENNReal.ofReal a * ENNReal.ofReal (p / (p - 1)) + E * ENNReal.ofReal (p / (2 - p))
  let C := 2 * Q ^ (1 / p)
  have hE : E ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV⟩
  have hQ : Q ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top⟩
  refine ⟨C, ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ), ?_⟩
  intro N R hR z hsep ν hνfinite hν hνV f hfm hfi
  let := hνfinite
  have hR0 : 0 < R := by linarith
  have hRE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hR
  have hcol (x : Fin N × Space n) :
      (∫⁻ ω, ‖indexedLocalizedKernel u R z (ω, x)‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal a * ENNReal.ofReal R := by
    simpa only [indexedLocalizedKernel, ENNReal.ofReal_mul ha.le] using Ha R hR0 (z x.1) x.2
  have hgram (x : Fin N × Space n) :
      (∫⁻ y, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (indexedLocalizedKernel u R z) (x, y)‖ₑ
        ∂(Measure.count.prod ν)) ≤ E * ENNReal.ofReal R := by
    apply (Hb N R hR z hsep ν inferInstance hν x).trans
    rw [ENNReal.ofReal_mul hb.le]
    dsimp [E]
    rw [add_mul, mul_assoc]
    apply add_le_add le_rfl
    calc
      _ ≤ ENNReal.ofReal d * V := mul_le_mul' le_rfl hνV
      _ ≤ (ENNReal.ofReal d * V) * ENNReal.ofReal R := by
        simpa only [mul_one] using mul_le_mul' (le_rfl : ENNReal.ofReal d * V ≤ _) hRE
  have H := eLpNorm_integralKernel_le (Measure.count.prod ν) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (measurable_indexedLocalizedKernel u hR0 z) (pow_nonneg hR0.le n)
    (norm_indexedLocalizedKernel_le u hu hR0 z) hcol hgram hfm hfi hp hp2
  have he : (ENNReal.ofReal a * ENNReal.ofReal R) * ENNReal.ofReal (p / (p - 1)) +
      (E * ENNReal.ofReal R) * ENNReal.ofReal (p / (2 - p)) = Q * ENNReal.ofReal R := by
    dsimp [Q]
    ring
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H
  simpa only [C, mul_assoc] using H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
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

theorem angularInverse_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (x : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u) x = u x := by
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp_rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  change 𝓕⁻ (𝓕 (u : Space n → ℂ)) x = u x
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
  rw [FourierTransform.fourierInv_fourier_eq]

theorem angularFourier_mul_angularInverse {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x * OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, g ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω - ξ) := by
  let F : Space n × Space n → ℂ := fun p ↦
    Complex.exp (-Complex.I * ((inner ℝ p.1 (ω - p.2) : ℝ) : ℂ)) * f p.1 * g p.2
  have hi : Integrable F (volume.prod volume) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun p : Space n × Space n ↦
          Complex.exp (-Complex.I * ((inner ℝ p.1 (ω - p.2) : ℝ) : ℂ))) := by fun_prop
      exact (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
        hg.aestronglyMeasurable.comp_snd
    · filter_upwards [] with p
      simp [F, Complex.norm_exp]
  have hphase (x ξ : Space n) :
      Complex.exp (-Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((inner ℝ x (ω - ξ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ x, ∫ ξ, F (x, ξ) := by
      unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Complex.real_smul]
      simp only [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [F]
      rw [← hphase]
      ring
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ ξ, ∫ x, F (x, ξ) := by
      rw [integral_integral_swap hi]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [F, OAI.Analysis.Fourier.LocalSmoothing.angularFourier]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem angularFourier_mul_schwartz {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ) (ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x * u x) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (ω - ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have H := angularFourier_mul_angularInverse hf (integrable_angularFourier_schwartz u) ω
  simp only [angularInverse_angularFourier_schwartz] at H
  rw [H]
  congr 1
  have he := integral_sub_left_eq_self
    (fun ξ : Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω - ξ)) volume ω
  simpa only [sub_sub_cancel] using he.symm

theorem localizedFourierKernel_reconstruction {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ) {R : ℝ} (hR : 0 < R)
    (z ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, localizedFourierKernel u R z ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  let v := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate R⁻¹ (inv_ne_zero hR.ne') u
  have hv (ξ : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularFourier v ξ =
      (R ^ n : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • ξ) := by
    change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ u (R⁻¹ • x)) ξ = _
    rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate u (inv_pos.mpr hR)]
    simp only [inv_inv, inv_pow]
  have H := angularFourier_translate (fun x ↦ f x * v x) z ω
  change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω = _ at H
  rw [H, angularFourier_mul_schwartz hf v]
  simp_rw [hv, localizedFourierKernel_eq u hR, Complex.real_smul]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem lintegral_ball_add {n : ℕ} (F : Space n → ℝ≥0∞) (ω : Space n) (ρ : ℝ) :
    (∫⁻ v in ball (0 : Space n) ρ, F (ω + v)) = ∫⁻ ξ in ball ω ρ, F ξ := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  rw [← lintegral_add_left_eq_self ((ball ω ρ).indicator F) ω]
  apply lintegral_congr
  intro v
  have he : ω + v ∈ ball ω ρ ↔ v ∈ ball (0 : Space n) ρ := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  by_cases hv : v ∈ ball (0 : Space n) ρ
  · simp only [indicator_of_mem hv, indicator_of_mem (he.mpr hv)]
  · simp only [indicator_of_notMem hv, indicator_of_notMem (mt he.mp hv)]

theorem sphere_ball_average_identity {n : ℕ} {F : Space n → ℝ≥0∞}
    (hF : Measurable F) (ρ : ℝ) :
    (∫⁻ v in ball (0 : Space n) ρ, ∫⁻ ω, F (ω + v) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∫⁻ ξ, F ξ * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ ρ) := by
  have hm : Measurable (fun z : Space n × Space n ↦ F (z.2 + z.1)) := by fun_prop
  let G : Space n × Space n → ℝ≥0∞ := fun z ↦ (ball z.1 ρ).indicator F z.2
  have hG : Measurable G := by
    have hset : MeasurableSet {z : Space n × Space n | z.2 ∈ ball z.1 ρ} := by
      change MeasurableSet {z : Space n × Space n | dist z.2 z.1 < ρ}
      exact (isOpen_lt (show Continuous (fun z : Space n × Space n ↦ dist z.2 z.1) by fun_prop)
        continuous_const).measurableSet
    exact (hF.comp measurable_snd).indicator hset
  calc
    _ = ∫⁻ ω, ∫⁻ v in ball (0 : Space n) ρ, F (ω + v) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      lintegral_lintegral_swap (μ := (volume : Measure (Space n)).restrict (ball 0 ρ))
        (ν := OAI.Analysis.Fourier.Restriction.sphereMeasure n) hm.aemeasurable
    _ = ∫⁻ ω, ∫⁻ ξ, G (ω, ξ) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_congr
      intro ω
      rw [lintegral_ball_add, ← lintegral_indicator measurableSet_ball]
    _ = ∫⁻ ξ, ∫⁻ ω, G (ω, ξ) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      lintegral_lintegral_swap (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (ν := (volume : Measure (Space n))) hG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro ξ
      have he : (fun ω ↦ G (ω, ξ)) = (ball ξ ρ).indicator (fun _ ↦ F ξ) := by
        funext ω
        dsimp [G]
        have hh : ξ ∈ ball ω ρ ↔ ω ∈ ball ξ ρ := by simp only [mem_ball, dist_comm]
        by_cases hw : ω ∈ ball ξ ρ
        · simp only [indicator_of_mem hw, indicator_of_mem (hh.mpr hw)]
        · simp only [indicator_of_notMem hw, indicator_of_notMem (mt hh.mp hw)]
      rw [he, lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def sphericalAnnulus {n : ℕ} (δ : ℝ) : Set (Space n) := {x | |‖x‖ - 1| ≤ δ}

theorem measurableSet_sphericalAnnulus {n : ℕ} (δ : ℝ) : MeasurableSet (sphericalAnnulus (n := n) δ) := by
  exact (isClosed_le (show Continuous (fun x : Space n ↦ |‖x‖ - 1|) by fun_prop)
    continuous_const).measurableSet

theorem sphere_thickening_energy {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ F : Space n → ℝ≥0∞,
      Measurable F → ENNReal.ofReal (c * δ ^ (n - 1)) * (∫⁻ ξ in sphericalAnnulus δ, F ξ) ≤
        ∫⁻ v in ball (0 : Space n) (2 * δ), ∫⁻ ω, F (ω + v) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  obtain ⟨c, hc, Hc⟩ := sphere_neighborhood_mass_lower hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf F hF
  rw [sphere_ball_average_identity hF]
  calc
    _ = ∫⁻ ξ in sphericalAnnulus δ, F ξ * ENNReal.ofReal (c * δ ^ (n - 1)) := by
      rw [lintegral_mul_const'' _ hF.aemeasurable]
      exact mul_comm _ _
    _ ≤ ∫⁻ ξ in sphericalAnnulus δ, F ξ * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ (2 * δ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_sphericalAnnulus δ)] with ξ hξ
      exact mul_le_mul' le_rfl (Hc δ hδ hδhalf ξ hξ)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sphere_thickening_norm {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ (F : Space n → ℂ), Measurable F → ∀ p : ℝ, 0 < p → ∀ B : ℝ≥0∞,
      (∀ v : Space n, eLpNorm (fun ω ↦ F (ω + v)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (sphericalAnnulus δ)) ≤
        ((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) ^ (1 / p) * B := by
  obtain ⟨c, hc, HC⟩ := sphere_thickening_energy hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf F hF p hp B hB
  have H := HC δ hδ hδhalf (fun ξ ↦ ‖F ξ‖ₑ ^ p) (hF.enorm.pow_const p)
  have Hup : (∫⁻ v in ball (0 : Space n) (2 * δ), ∫⁻ ω, ‖F (ω + v)‖ₑ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      B ^ p * volume (ball (0 : Space n) (2 * δ)) := by
    calc
      _ ≤ ∫⁻ _v in ball (0 : Space n) (2 * δ), B ^ p := by
        apply lintegral_mono
        intro v
        change (∫⁻ ω, ‖F (ω + v)‖ₑ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B ^ p
        have hm : AEStronglyMeasurable (fun ω ↦ F (ω + v)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
          (hF.comp (measurable_id.add_const v)).aestronglyMeasurable
        rw [OAI.Analysis.Fourier.BochnerRiesz.lintegral_enorm_rpow_eq_eLpNorm_pow hm hp]
        exact ENNReal.rpow_le_rpow (hB v) hp.le
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hA0 : ENNReal.ofReal (c * δ ^ (n - 1)) ≠ 0 := by positivity
  have HI : (∫⁻ ξ in sphericalAnnulus δ, ‖F ξ‖ₑ ^ p) ≤
      ((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) * B ^ p := by
    calc
      _ = (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ *
          (ENNReal.ofReal (c * δ ^ (n - 1)) * (∫⁻ ξ in sphericalAnnulus δ, ‖F ξ‖ₑ ^ p)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ *
          (B ^ p * volume (ball (0 : Space n) (2 * δ))) := mul_le_mul' le_rfl (H.trans Hup)
      _ = _ := by ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  calc
    _ ≤ (((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) * B ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow HI (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem inverse_ofReal_positive {a : ℝ} (ha : 0 < a) :
    (ENNReal.ofReal a)⁻¹ = ENNReal.ofReal a⁻¹ := by
  have H := ENNReal.ofReal_rpow_of_pos ha (p := -1)
  simpa only [ENNReal.rpow_neg_one, Real.rpow_neg_one] using H

theorem thin_annulus_scale {n : ℕ} (hn : 1 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ)) =
      (ENNReal.ofReal (2 ^ n / c) * volume (ball (0 : Space n) 1)) * ENNReal.ofReal δ := by
  rw [inverse_ofReal_positive (by positivity),
    Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 2 * δ)]
  simp only [Space, finrank_euclideanSpace_fin]
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have he : (c * δ ^ (n - 1))⁻¹ * (2 * δ) ^ n = (2 ^ n / c) * δ := by
    rw [mul_pow, hp]
    field_simp

  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), he, ENNReal.ofReal_mul (by positivity)]
  ring

theorem thin_annulus_norm_of_translated_sphere_bound {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ F : Space n → ℂ,
      Measurable F → ∀ B : ℝ≥0∞,
      (∀ v : Space n, eLpNorm (fun ω ↦ F (ω + v)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (sphericalAnnulus δ)) ≤
        A * ENNReal.ofReal δ ^ (1 / p) * B := by
  obtain ⟨c, hc, HC⟩ := sphere_thickening_norm hn
  let A := (ENNReal.ofReal (2 ^ n / c) * volume (ball (0 : Space n) 1)) ^ (1 / p)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne)
  refine ⟨A, hA, ?_⟩
  intro δ hδ hδhalf F hF B hB
  have H := HC δ hδ hδhalf F hF p hp B hB
  rwa [thin_annulus_scale hn hc hδ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The local critical restriction estimate averaged across a thin spherical
annulus. The width contributes its sharp `1/p` power. -/
theorem localSmoothing_thin_annulus (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n))
        (volume.restrict (sphericalAnnulus δ)) ≤
      C * ENNReal.ofReal δ ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε) *
        eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  have hp : 0 < restrictionInputExponent n := lt_trans zero_lt_one (restrictionInputExponent_bounds hn).1
  obtain ⟨A, hA, HA⟩ := thin_annulus_norm_of_translated_sphere_bound (by omega : 1 ≤ n) hp
  obtain ⟨B, hB, HB⟩ := localSmoothing_local_restriction_translated hls hn hε
  refine ⟨A * B, ENNReal.mul_ne_top hA hB, ?_⟩
  intro R hR f hfm hfi hfs δ hδ hδhalf
  have H := HA δ hδ hδhalf (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (continuous_angularFourier hfi).measurable
    (B * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume)
    (HB R hR f hfm hfi hfs)
  convert H using 1 <;> first | rfl | ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sparse_annulus_width {R : ℝ} (hR : 1 ≤ R) :
    0 < (2 * R)⁻¹ ∧ (2 * R)⁻¹ ≤ 1 / 2 := by
  constructor
  · positivity
  · rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 2 * R)).mpr
    nlinarith

theorem sphericalAnnulus_subset_closedBall {n : ℕ} {δ : ℝ} (hδ : δ ≤ 1) :
    sphericalAnnulus (n := n) δ ⊆ closedBall 0 2 := by
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right]
  change |‖ξ‖ - 1| ≤ δ at hξ
  have H := (abs_le.mp hξ).2
  linarith

theorem localizedFourierKernel_zero_off_annulus {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) (hω : ‖ω‖ = 1)
    (hξ : ξ ∉ sphericalAnnulus ((2 * R)⁻¹)) :
    localizedFourierKernel u R z ω ξ = 0 := by
  rw [localizedFourierKernel_eq u hR, hs, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hd : |‖ξ‖ - 1| ≤ ‖ω - ξ‖ := by
    simpa only [hω, norm_sub_rev] using abs_norm_sub_norm_le ξ ω
  have hx : (2 * R)⁻¹ < |‖ξ‖ - 1| := by
    simpa only [sphericalAnnulus, Set.mem_ofPred_eq, not_le] using hξ
  have he : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have H := mul_lt_mul_of_pos_left (hx.trans_le hd) hR
  rw [he] at H
  linarith

theorem localizedFourierKernel_annulus_reconstruction {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω : Space n) (hω : ‖ω‖ = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ in sphericalAnnulus ((2 * R)⁻¹),
          localizedFourierKernel u R z ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [localizedFourierKernel_reconstruction hf u hR z ω]
  congr 1
  rw [← integral_indicator (measurableSet_sphericalAnnulus _)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  by_cases hξ : ξ ∈ sphericalAnnulus ((2 * R)⁻¹)
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ, localizedFourierKernel_zero_off_annulus u hs hR z ω ξ hω hξ,
      zero_mul]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem eLpNorm_finite_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {N : ℕ} {f : Fin N × X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count.prod μ) =
      (∑ i : Fin N, eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by
  have hi (i : Fin N) : eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ‖f (i, x)‖ₑ ^ p ∂μ := by
    have hfi : Measurable (fun x ↦ f (i, x)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [hi]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    lintegral_prod _ (by fun_prop), lintegral_count, tsum_fintype]

theorem eLpNorm_finite_family_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {N : ℕ} {f : Fin N × X → ℂ}
    (hf : Measurable f) {p : ℝ} (hp : 0 < p) (b : Fin N → ℝ≥0∞) (D : ℝ≥0∞)
    (h : ∀ i, eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ≤ D * b i) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count.prod μ) ≤
      D * (∑ i, b i ^ p) ^ (1 / p) := by
  rw [eLpNorm_finite_prod μ hf hp]
  calc
    _ ≤ (∑ i, (D * b i) ^ p) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (h i) hp.le)
    _ = (D ^ p * ∑ i, b i ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [Finset.mul_sum]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem measurable_finite_fourier {n N : ℕ} (g : Fin N → Space n → ℂ)
    (hg : ∀ i, Integrable (g i)) :
    Measurable (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2) := by
  exact measurable_from_prod_countable_right (fun i ↦ (continuous_angularFourier (hg i)).measurable)

theorem integrable_finite_fourier {n N : ℕ} (g : Fin N → Space n → ℂ)
    (hg : ∀ i, Integrable (g i)) (ν : Measure (Space n)) [IsFiniteMeasure ν] :
    Integrable (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2) (Measure.count.prod ν) := by
  let M : ℝ := ∑ i, ∫ x, ‖g i x‖
  apply (integrable_const M).mono' (measurable_finite_fourier g hg).aestronglyMeasurable
  filter_upwards [] with p
  exact (norm_angularFourier_le_integral_norm (g p.1) p.2).trans
    (Finset.single_le_sum (f := fun i : Fin N ↦ ∫ x, ‖g i x‖)
      (fun i _ ↦ integral_nonneg (fun x ↦ norm_nonneg (g i x))) (Finset.mem_univ p.1))

theorem integralKernel_finite_sum {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (z : Fin N → Space n) (ν : Measure (Space n)) [IsFiniteMeasure ν]
    {f : Fin N × Space n → ℂ} (hf : Integrable f (Measure.count.prod ν)) (ω : Space n) :
    integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) f ω =
      ∑ i, ∫ ξ, localizedFourierKernel u R (z i) ω ξ * f (i, ξ) ∂ν := by
  have hi := integrable_kernel_mul (Measure.count.prod ν)
    (measurable_indexedLocalizedKernel u hR z) (norm_indexedLocalizedKernel_le u hu hR z) hf ω
  rw [integralKernel, integral_prod _ hi]
  simp only [integral_count, indexedLocalizedKernel]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sparse_balls_disjoint {n N : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 1 ≤ R)
    (z : Fin N → Space n)
    (hsep : ∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) :
    Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)) := by
  intro i j hij
  have hN : 2 ≤ N := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    omega
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 ≤ 16 * n := by omega
  have hpowR : R ≤ R ^ (16 * n) := by
    simpa only [pow_one] using pow_le_pow_right₀ hR hD
  have hpowN : (N : ℝ) ≤ (N : ℝ) ^ (16 * n) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) hD
  have hdist : 2 * R ≤ dist (z i) (z j) := by
    apply le_trans _ (hsep i j hij)
    nlinarith [mul_le_mul hpowR hpowN (by linarith : (0 : ℝ) ≤ N) (by positivity : 0 ≤ R ^ (16 * n))]
  rw [Set.disjoint_left]
  intro x hxi hxj
  have H := dist_triangle (z i) x (z j)
  have hxi' : dist (z i) x < R := by simpa only [mem_ball, dist_comm] using hxi
  have hxj' : dist x (z j) < R := hxj
  linarith

theorem sum_ball_indicators_eq {n N : ℕ} (z : Fin N → Space n) (R : ℝ)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    (f : Space n → ℂ) (hs : ∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0) (x : Space n) :
    ∑ i, (ball (z i) R).indicator f x = f x := by
  classical
  by_cases hex : ∃ i, x ∈ ball (z i) R
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hi f
    · intro j hj hji
      exact indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd hji) h hi) f
    · simp
  · have hh : ∀ i, x ∉ ball (z i) R := by simpa only [not_exists] using hex
    simp only [indicator_of_notMem (hh _), Finset.sum_const_zero, hs x hh]

theorem sum_indicator_enorm_rpow_le {X : Type*} {N : ℕ} (s : Fin N → Set X)
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) (f : X → ℂ)
    {p : ℝ} (hp : 0 < p) (x : X) :
    ∑ i, ‖(s i).indicator f x‖ₑ ^ p ≤ ‖f x‖ₑ ^ p := by
  classical
  by_cases hex : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j hj hji
      rw [indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd hji) h hi), enorm_zero,
        ENNReal.zero_rpow_of_pos hp]
    · simp
  · have hh : ∀ i, x ∉ s i := by simpa only [not_exists] using hex
    simp only [indicator_of_notMem (hh _), enorm_zero, ENNReal.zero_rpow_of_pos hp,
      Finset.sum_const_zero]
    exact bot_le

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem exists_schwartz_angularInverse_pair {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ u : SchwartzMap (Space n) ℂ, (u : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ ∧
      ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = χ ξ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  refine ⟨𝓕⁻ g, ?_, ?_⟩
  · funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
    rfl
  · intro ξ
    have he : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
      rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
    conv_lhs => rw [← he]
    rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
    change (𝓕 (𝓕⁻ g) : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
    rw [FourierTransform.fourier_fourierInv_eq]
    change χ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = χ ξ
    rw [he]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set Filter
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem weighted_small_phase_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w θ : X → ℝ} (hw : Integrable w μ) (hw0 : ∀ x, 0 ≤ w x) (hθ : Measurable θ)
    (hsmall : ∀ x, w x ≠ 0 → |θ x| ≤ 1 / 4) :
    (∫ x, w x ∂μ) / 2 ≤ ‖∫ x, Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ) ∂μ‖ := by
  have hm : AEStronglyMeasurable (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)) μ := by
    exact (((Complex.measurable_ofReal.comp hθ).const_mul Complex.I).cexp.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
  have hi : Integrable (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)) μ := by
    apply hw.mono' hm
    filter_upwards [] with x
    simp [Complex.norm_exp, abs_of_nonneg (hw0 x)]
  have hl (x : X) : (1 / 2 : ℝ) * w x ≤
      (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re := by
    by_cases hx : w x = 0
    · simp [hx]
    · have hb := abs_le.mp (hsmall x hx)
      have hc := Real.one_sub_sq_div_two_le_cos (x := θ x)
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (θ x) := by nlinarith
      have he : (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re =
          Real.cos (θ x) * w x := by simp [Complex.mul_re, Complex.exp_re]
      rw [he]
      exact mul_le_mul_of_nonneg_right hcos (hw0 x)
  calc
    _ = ∫ x, (1 / 2 : ℝ) * w x ∂μ := by rw [integral_const_mul]; ring
    _ ≤ ∫ x, (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re ∂μ :=
      integral_mono (hw.const_mul _) hi.re hl
    _ = (∫ x, Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ) ∂μ).re := integral_re hi
    _ ≤ _ := Complex.re_le_norm _

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sparse_cutoff_exists (n : ℕ) :
    ∃ u : SchwartzMap (Space n) ℂ, ∃ c : ℝ, 0 < c ∧
      (∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖) ∧
      (∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) ∧
      (∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) ∧
      (∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) := by
  let b : ContDiffBump (0 : Space n) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let χ : Space n → ℂ := fun ξ ↦ (b ξ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχs : Function.support χ = Function.support b := by
    ext ξ
    simp only [Function.mem_support, χ, ne_eq, Complex.ofReal_eq_zero]
  have hχc : HasCompactSupport χ := by
    change IsCompact (closure (Function.support χ))
    rw [hχs]
    exact b.hasCompactSupport
  have hbi : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hbp : 0 < ∫ ξ, b ξ := by
    apply (integral_pos_iff_support_of_nonneg b.nonneg' hbi).mpr
    rw [b.support_eq]
    exact measure_ball_pos volume _ (by norm_num [b])
  obtain ⟨u, hu, hFu⟩ := exists_schwartz_angularInverse_pair hχ hχc
  let N : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hN : 0 < N := by dsimp [N] <;> positivity
  refine ⟨u, N * (∫ ξ, b ξ) / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hphase : ∀ ξ, b ξ ≠ 0 → |inner ℝ x ξ| ≤ 1 / 4 := by
      intro ξ hξ
      have hb : ‖ξ‖ < 1 / 8 := by
        have : ξ ∈ Function.support b := hξ
        rw [b.support_eq] at this
        simpa only [b, mem_ball, dist_zero_right] using this
      calc
        _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ ≤ 1 / 4 := by linarith
    have H := weighted_small_phase_lower hbi b.nonneg'
      (show Measurable (fun ξ : Space n ↦ inner ℝ x ξ) by fun_prop) hphase
    have hxU := congrFun hu x
    rw [hxU, OAI.Analysis.Fourier.LocalSmoothing.angularInverse, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
    change N * (∫ ξ, b ξ) / 2 ≤ N * ‖∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * (b ξ : ℂ)‖
    nlinarith
  · intro ξ
    rw [hFu]
    simp only [χ, Complex.star_def, Complex.conj_ofReal]
  · intro ξ
    rw [hFu]
    simpa only [χ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg] using b.le_one (x := ξ)
  · intro ξ hξ
    rw [hFu]
    have hb : b ξ = 0 := b.zero_of_le_dist (by simpa only [b, dist_zero_right] using hξ)
    simp only [χ, hb, Complex.ofReal_zero]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ) (R : ℝ)
    (z : Space n) (f : Space n → ℂ) : Space n → ℂ :=
  (ball 0 R).indicator (fun x ↦ f (x + z) / u (R⁻¹ • x))

theorem measurable_sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Space n) {f : Space n → ℂ} (hf : Measurable f) :
    Measurable (sparsePiece u R z f) := by
  apply Measurable.indicator _ measurableSet_ball
  exact (hf.comp (measurable_id.add_const z)).div (u.continuous.measurable.comp (by fun_prop))

theorem sparsePiece_support {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Space n) (f : Space n → ℂ) (x : Space n) (hx : R < ‖x‖) :
    sparsePiece u R z f x = 0 := by
  exact indicator_of_notMem (by simpa only [mem_ball, dist_zero_right, not_lt] using hx.le) _

theorem norm_sparsePiece_le {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) (f : Space n → ℂ) (x : Space n) :
    ‖sparsePiece u R z f x‖ ≤ c⁻¹ * ‖(ball 0 R).indicator (fun x ↦ f (x + z)) x‖ := by
  by_cases hx : x ∈ ball (0 : Space n) R
  · have hx' : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    have hunit : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_le_iff₀ hR).mpr (by linarith)
    have hux := hu _ hunit
    have hpos : 0 < ‖u (R⁻¹ • x)‖ := hc.trans_le hux
    rw [sparsePiece, indicator_of_mem hx, indicator_of_mem hx, norm_div, div_eq_mul_inv, mul_comm c⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hux) (norm_nonneg _)
  · rw [sparsePiece, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, mul_zero]

theorem sparsePiece_recover {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) (f : Space n → ℂ) (x : Space n) :
    sparsePiece u R z f (x - z) * u (R⁻¹ • (x - z)) = (ball z R).indicator f x := by
  by_cases hx : x ∈ ball z R
  · have hx' : x - z ∈ ball (0 : Space n) R := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
    have hunit : ‖R⁻¹ • (x - z)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      apply (inv_mul_le_iff₀ hR).mpr
      have hxnorm : ‖x - z‖ < R := by simpa only [mem_ball, dist_zero_right] using hx'
      simpa only [mul_one] using hxnorm.le
    have hne : u (R⁻¹ • (x - z)) ≠ 0 := norm_pos_iff.mp (hc.trans_le (hu _ hunit))
    rw [sparsePiece, indicator_of_mem hx', indicator_of_mem hx, sub_add_cancel,
      div_mul_cancel₀ _ hne]
  · have hx' : x - z ∉ ball (0 : Space n) R := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
    rw [sparsePiece, indicator_of_notMem hx', indicator_of_notMem hx, zero_mul]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem integrable_sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) {f : Space n → ℂ} (hfm : Measurable f) (hf : Integrable f) :
    Integrable (sparsePiece u R z f) := by
  have ht : Integrable (fun x ↦ f (x + z)) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hf
  have hi : Integrable ((ball (0 : Space n) R).indicator (fun x ↦ f (x + z))) :=
    ht.indicator measurableSet_ball
  apply (hi.norm.const_mul c⁻¹).mono' (measurable_sparsePiece u R z hfm).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_sparsePiece_le u hc hR hu z f)

theorem sparsePiece_indicator_translate {n : ℕ} (R : ℝ) (z : Space n)
    (f : Space n → ℂ) (x : Space n) :
    (ball (0 : Space n) R).indicator (fun y ↦ f (y + z)) x =
      (ball z R).indicator f (x + z) := by
  have he : x ∈ ball (0 : Space n) R ↔ x + z ∈ ball z R := by
    simp only [mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right]
  by_cases hx : x ∈ ball (0 : Space n) R
  · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (he.mpr h))]

theorem eLpNorm_sparsePiece_le {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) {f : Space n → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (sparsePiece u R z f) p volume ≤
      ENNReal.ofReal c⁻¹ * eLpNorm ((ball z R).indicator f) p volume := by
  let g := (ball (0 : Space n) R).indicator (fun x ↦ f (x + z))
  have hg : Measurable g := (hf.comp (measurable_id.add_const z)).indicator measurableSet_ball
  have H : eLpNorm (sparsePiece u R z f) p volume ≤ eLpNorm ((c⁻¹ : ℂ) • g) p volume := by
    apply eLpNorm_mono_ae
    filter_upwards [] with x
    simpa only [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, g] using norm_sparsePiece_le u hc hR hu z f x
  have he : eLpNorm g p volume = eLpNorm ((ball z R).indicator f) p volume := by
    have htranslate : g = ((ball z R).indicator f) ∘ (fun x ↦ x + z) := by
      funext x
      exact sparsePiece_indicator_translate R z f x
    rw [htranslate]
    exact eLpNorm_comp_measurePreserving (hf.indicator measurableSet_ball).aestronglyMeasurable
      (measurePreserving_add_right volume z)
  rw [eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, he] at H
  exact H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem finite_rpow_bound {N : ℕ} (a b : Fin N → ℝ≥0∞) (D : ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) (h : ∀ i, a i ≤ D * b i) :
    (∑ i, a i ^ p) ^ (1 / p) ≤ D * (∑ i, b i ^ p) ^ (1 / p) := by
  calc
    _ ≤ (∑ i, (D * b i) ^ p) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (h i) hp.le)
    _ = (D ^ p * ∑ i, b i ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [Finset.mul_sum]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem disjoint_indicator_Lp_sum_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : ℕ} (s : Fin N → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    {f : X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∑ i, eLpNorm ((s i).indicator f) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) ≤
      eLpNorm f (ENNReal.ofReal p) μ := by
  have hi (i : Fin N) : eLpNorm ((s i).indicator f) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ‖(s i).indicator f x‖ₑ ^ p ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [hi]
  rw [← MeasureTheory.lintegral_finsetSum _ (fun i _ ↦ (hf.indicator (hs i)).enorm.pow_const p),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact lintegral_mono (sum_indicator_enorm_rpow_le s hd f hp)

theorem sparsePiece_Lp_sum_le {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Fin N → Space n)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∑ i, eLpNorm (sparsePiece u R (z i) f) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≤
      ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal p) volume := by
  apply (finite_rpow_bound _ _ (ENNReal.ofReal c⁻¹) hp
    (fun i ↦ eLpNorm_sparsePiece_le u hc hR hu (z i) hf _)).trans
  exact mul_le_mul' le_rfl (disjoint_indicator_Lp_sum_le volume (fun i ↦ ball (z i) R)
    (fun _ ↦ measurableSet_ball) hd hf hp)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sparse_annulus_measure_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    volume (sphericalAnnulus (n := n) ((2 * R)⁻¹)) ≤ volume (closedBall (0 : Space n) 2) := by
  exact measure_mono (sphericalAnnulus_subset_closedBall (by have := (sparse_annulus_width hR).2; linarith))

theorem sparse_annulus_finite {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    IsFiniteMeasure (volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (sparse_annulus_measure_le hR).trans_lt (measure_closedBall_lt_top)

theorem sparse_fourier_identity {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (hF : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hFs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    (z : Fin N → Space n)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0)
    (ω : Space n) (hω : ‖ω‖ = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      integralKernel (Measure.count.prod (volume.restrict (sphericalAnnulus ((2 * R)⁻¹))))
        (indexedLocalizedKernel u R z)
        (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (sparsePiece u R (z p.1) f) p.2) ω := by
  let g (i : Fin N) := sparsePiece u R (z i) f
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  have hR0 : 0 < R := by linarith
  have hg (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hrecover (i : Fin N) : (fun x ↦ g i (x - z i) * u (R⁻¹ • (x - z i))) = (ball (z i) R).indicator f := by
    funext x
    exact sparsePiece_recover u hc hR0 hu (z i) f x
  calc
    _ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ i, (ball (z i) R).indicator f x) ω := by
      congr 1
      funext x
      exact (sum_ball_indicators_eq z R hd f hfs x).symm
    _ = ∑ i, OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (z i) R).indicator f) ω :=
      angularFourier_sum Finset.univ _ (fun i _ ↦ hfi.indicator measurableSet_ball) ω
    _ = ∑ i, (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, localizedFourierKernel u R (z i) ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g i) ξ ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hrecover i]
      exact localizedFourierKernel_annulus_reconstruction (hg i) u hFs hR0 (z i) ω hω
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∑ i, ∫ ξ, localizedFourierKernel u R (z i) ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g i) ξ ∂ν := by
      rw [Finset.smul_sum]
    _ = _ := by
      congr 1
      exact (integralKernel_finite_sum u hF hR0 z ν (integrable_finite_fourier g hg ν) ω).symm

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem localSmoothing_sparse_input_norm (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SchwartzMap (Space n) ℂ) (c : ℝ), 0 < c →
      (∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖) → ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)) →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
      eLpNorm (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (sparsePiece u R (z p.1) f) p.2)
        (ENNReal.ofReal (restrictionInputExponent n))
        (Measure.count.prod (volume.restrict (sphericalAnnulus ((2 * R)⁻¹)))) ≤
      C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) *
        ENNReal.ofReal (R ^ ε) * ENNReal.ofReal c⁻¹ *
        eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, HC⟩ := localSmoothing_thin_annulus hls hn hε
  refine ⟨C, hC, ?_⟩
  intro u c hc hu N R hR z hd f hfm hfi
  let g (i : Fin N) := sparsePiece u R (z i) f
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  have hR0 : 0 < R := by linarith
  have hp : 0 < restrictionInputExponent n := lt_trans zero_lt_one (restrictionInputExponent_bounds hn).1
  have hgi (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hgm (i : Fin N) : Measurable (g i) := measurable_sparsePiece u R (z i) hfm
  have H := eLpNorm_finite_family_bound ν (measurable_finite_fourier g hgi) hp
    (fun i ↦ eLpNorm (g i) (ENNReal.ofReal (restrictionInputExponent n)) volume)
    (C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε))
    (fun i ↦ HC R hR (g i) (hgm i) (hgi i) (sparsePiece_support u R (z i) f)
      ((2 * R)⁻¹) (sparse_annulus_width hR).1 (sparse_annulus_width hR).2)
  apply H.trans
  calc
    _ ≤ (C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε)) *
        (ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) :=
      mul_le_mul' le_rfl (sparsePiece_Lp_sum_le u hc hR0 hu z hd hfm hp)
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem localSmoothing_sparse_restriction_indexed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
      (∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨u, c, hc, hu, hr, hF, hFs⟩ := sparse_cutoff_exists n
  obtain ⟨hp, hp2⟩ := restrictionInputExponent_bounds hn
  let V := volume (closedBall (0 : Space n) 2)
  have hV : V ≠ ⊤ := (measure_closedBall_lt_top).ne
  obtain ⟨A, hA, HA⟩ := sparse_integralKernel_bound hn u hF hr hFs hp hp2 hV
  obtain ⟨B, hB, HB⟩ := localSmoothing_sparse_input_norm hls hn hε
  let t : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have ht : 0 < t := by dsimp [t] <;> positivity
  let C := ENNReal.ofReal t * A * B * ENNReal.ofReal c⁻¹
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hB) ENNReal.ofReal_ne_top, ?_⟩
  intro N R hR z hsep f hfm hfi hfs
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  let g (i : Fin N) := sparsePiece u R (z i) f
  let G : Fin N × Space n → ℂ := fun p ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2
  let T := integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) G
  have hR0 : 0 < R := by linarith
  have hgi (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hGm : Measurable G := measurable_finite_fourier g hgi
  have hGi : Integrable G (Measure.count.prod ν) := integrable_finite_fourier g hgi ν
  have hd := sparse_balls_disjoint hn hR z hsep
  have Hop := HA N R hR z hsep ν inferInstance Measure.restrict_le_self
    (by simpa only [ν, Measure.restrict_apply_univ] using sparse_annulus_measure_le (n := n) hR) G hGm hGi
  have Hin := HB u c hc hu N R hR z hd f hfm hfi
  have heq : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] fun ω ↦ t • T ω := by
    filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
    exact sparse_fourier_identity u hc hR hu hF hFs z hd hfm hfi hfs ω hω
  have hscale : ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
      ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) ≤ 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_mul hR0.le, show R * (2 * R)⁻¹ = (1 / 2 : ℝ) by field_simp]
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1) (by positivity : 0 ≤ 1 / restrictionInputExponent n)
  rw [eLpNorm_congr_ae heq]
  change eLpNorm (t • T) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos ht]
  calc
    _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
        eLpNorm G (ENNReal.ofReal (restrictionInputExponent n)) (Measure.count.prod ν)) :=
      mul_le_mul' le_rfl Hop
    _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
        (B * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε) *
          ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl Hin)
    _ = (C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) *
        (ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
          ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n)) := by dsimp [C] <;> ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul' le_rfl hscale

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem eLpNorm_le_bound_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {g : X → ℂ} (hg : AEStronglyMeasurable g μ)
    {E : Set X} (hE : MeasurableSet E) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, ‖g x‖ ≤ A) (hsupport : ∀ x, x ∉ E → g x = 0)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A * μ E ^ (1 / p) := by
  have hmono : eLpNorm g (ENNReal.ofReal p) μ ≤
      eLpNorm (E.indicator (fun _ ↦ (A : ℂ))) (ENNReal.ofReal p) μ := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ E
    · simpa [hx, Complex.norm_real, abs_of_nonneg hA] using hbound x
    · simp [hx, hsupport x hx]
  calc
    _ ≤ _ := hmono
    _ = ENNReal.ofReal A * μ E ^ (1 / p) := by
      rw [eLpNorm_indicator_const₀ hE.nullMeasurableSet (by positivity) ENNReal.ofReal_ne_top]
      simp [ENNReal.toReal_ofReal hp.le, ← ofReal_norm, Complex.norm_real, abs_of_nonneg hA]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def smallBallBump {n : ℕ} : Space n → ℂ :=
  (ball 0 (1 / 4)).indicator (fun _ ↦ 1)

def separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) : Space n → ℂ :=
  fun x ↦ ∑ z ∈ E, a z * smallBallBump (x - z)

def finitePhaseSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) : Space n → ℂ :=
  fun ξ ↦ ∑ z ∈ E, a z * Complex.exp (-Complex.I * ((inner ℝ z ξ : ℝ) : ℂ))

theorem smallBallBump_translate {n : ℕ} (z x : Space n) :
    smallBallBump (x - z) = (ball z (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) x := by
  have he : x - z ∈ ball (0 : Space n) (1 / 4) ↔ x ∈ ball z (1 / 4) := by
    simp only [mem_ball, dist_eq_norm, sub_zero]
  unfold smallBallBump
  by_cases hx : x ∈ ball z (1 / 4)
  · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h ↦ hx (he.mp h)), indicator_of_notMem hx]

theorem measurable_smallBallBump_translate {n : ℕ} (z : Space n) :
    Measurable (fun x ↦ smallBallBump (x - z)) := by
  simp_rw [smallBallBump_translate]
  exact measurable_const.indicator measurableSet_ball

theorem integrable_smallBallBump_translate {n : ℕ} (z : Space n) :
    Integrable (fun x ↦ smallBallBump (x - z)) := by
  simp_rw [smallBallBump_translate]
  have H : IntegrableOn (fun _ : Space n ↦ (1 : ℂ)) (ball z (1 / 4)) volume :=
    integrableOn_const (measure_ball_lt_top.ne)
  exact (integrable_indicator_iff measurableSet_ball).mpr H

theorem measurable_separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Measurable (separatedBumpSum E a) := by
  apply Finset.measurable_sum
  intro z hz
  exact (measurable_smallBallBump_translate z).const_mul (a z)

theorem integrable_separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Integrable (separatedBumpSum E a) := by
  apply integrable_finsetSum
  intro z hz
  exact (integrable_smallBallBump_translate z).const_mul (a z)

theorem separatedBumpSum_eq_zero {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ)
    (x : Space n) (hx : ∀ z ∈ E, x ∉ ball z (1 / 4)) :
    separatedBumpSum E a x = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  rw [smallBallBump_translate, indicator_of_notMem (hx z hz), mul_zero]

theorem separatedBumpSum_norm_le_one {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ)
    (hsep : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w)
    (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) (x : Space n) :
    ‖separatedBumpSum E a x‖ ≤ 1 := by
  by_cases hx : ∃ z ∈ E, x ∈ ball z (1 / 4)
  · obtain ⟨z, hz, hxz⟩ := hx
    have he : separatedBumpSum E a x = a z := by
      unfold separatedBumpSum
      rw [Finset.sum_eq_single z]
      · rw [smallBallBump_translate, indicator_of_mem hxz, mul_one]
      · intro w hw hwz
        have hxw : x ∉ ball w (1 / 4) := by
          intro hxw
          have H := dist_triangle w x z
          have hwx : dist w x < 1 / 4 := by simpa only [mem_ball, dist_comm] using hxw
          have hxz' : dist x z < 1 / 4 := hxz
          have HS := hsep w hw z hz hwz
          linarith
        rw [smallBallBump_translate, indicator_of_notMem hxw, mul_zero]
      · exact fun h ↦ (h hz).elim
    rw [he]
    exact ha z hz
  · have hz : ∀ z ∈ E, x ∉ ball z (1 / 4) := by simpa only [not_exists, not_and] using hx
    rw [separatedBumpSum_eq_zero E a x hz, norm_zero]
    norm_num

theorem angularFourier_separatedBumpSum {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a) ξ =
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (smallBallBump : Space n → ℂ) ξ * finitePhaseSum E a ξ := by
  change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ z ∈ E, a z * smallBallBump (x - z)) ξ = _
  rw [angularFourier_sum E _
    (fun z _ ↦ (integrable_smallBallBump_translate z).const_mul (a z))]
  simp_rw [angularFourier_const_mul, angularFourier_translate]
  rw [finitePhaseSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem continuous_finitePhaseSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Continuous (finitePhaseSum E a) := by
  unfold finitePhaseSum
  fun_prop

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem volume_finite_ball_union_le {n : ℕ} (E : Finset (Space n)) (r : ℝ) :
    volume (⋃ z ∈ E, ball z r) ≤ (E.card : ℝ≥0∞) * volume (ball (0 : Space n) r) := by
  have he (z : Space n) : volume (ball z r) = volume (ball (0 : Space n) r) := by
    have h := measure_preimage_add (volume : Measure (Space n)) z (ball z r)
    have hs : (fun x ↦ z + x) ⁻¹' ball z r = ball 0 r := by
      ext x
      simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
    rw [hs] at h
    exact h.symm
  calc
    _ ≤ ∑ z ∈ E, volume (ball z r) := measure_biUnion_finset_le E _
    _ = _ := by simp only [he, Finset.sum_const, nsmul_eq_mul]

theorem eLpNorm_separatedBumpSum_le {n : ℕ} {p : ℝ} (hp : 0 < p)
    (E : Finset (Space n)) (a : Space n → ℂ)
    (hsep : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w)
    (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) :
    eLpNorm (separatedBumpSum E a) (ENNReal.ofReal p) volume ≤
      ((E.card : ℝ≥0∞) * volume (ball (0 : Space n) (1 / 4))) ^ (1 / p) := by
  have H := eLpNorm_le_bound_mul_measure volume
    (measurable_separatedBumpSum E a).aestronglyMeasurable
    (E.measurableSet_biUnion (fun _ _ ↦ measurableSet_ball)) (by norm_num : (0 : ℝ) ≤ 1)
    (separatedBumpSum_norm_le_one E a hsep ha)
    (E := ⋃ z ∈ E, ball z (1 / 4))
    (by
      intro x hx
      apply separatedBumpSum_eq_zero
      simpa only [mem_iUnion, not_exists, not_and] using hx) hp
  simp only [ENNReal.ofReal_one, one_mul] at H
  exact H.trans (ENNReal.rpow_le_rpow (volume_finite_ball_union_le E _) (by positivity))

theorem eLpNorm_finitePhaseSum_le_bumps {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (p : ℝ≥0∞) :
    ENNReal.ofReal (volume.real (ball (0 : Space n) (1 / 4)) / 2) *
        eLpNorm (finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  let c := volume.real (ball (0 : Space n) (1 / 4)) / 2
  have hc : 0 ≤ c := by dsimp [c] <;> positivity
  have H : eLpNorm ((c : ℂ) • finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_mono_ae
    filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ξ hξ
    have Hlow := small_ball_fourier_lower (n := n) (r := 1 / 4) le_rfl (le_of_eq hξ)
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      angularFourier_separatedBumpSum, norm_mul]
    exact mul_le_mul_of_nonneg_right Hlow (norm_nonneg _)
  simpa only [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc] using H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Fourier bounds local to a finite measurable cover combine without any
assumption of disjointness of the covering sets. -/
theorem fourier_bound_of_finite_cover {n : ℕ} {ι : Type*}
    (I : Finset ι) (U : ι → Set (Space n)) (hUm : ∀ i, MeasurableSet (U i))
    (B : ι → ℝ≥0∞) {p q : ℝ≥0∞} (hq : 1 ≤ q)
    (hlocal : ∀ i ∈ I, ∀ g : Space n → ℂ, Measurable g → Integrable g →
      (∀ x, x ∉ U i → g x = 0) →
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier g) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B i * eLpNorm g p volume)
    {f : Space n → ℂ} (hf : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ i ∈ I, x ∉ U i) → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (∑ i ∈ I, B i) * eLpNorm f p volume := by
  classical
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have he : f = (fun _ ↦ 0) := funext fun x ↦ hfs x (by simp)
    have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun _ : Space n ↦ (0 : ℂ)) = (fun _ ↦ 0) := by
      funext ξ
      simp [OAI.Analysis.Fourier.LocalSmoothing.angularFourier]
    rw [he, hF]
    simp
  | @insert i I hi ih =>
    let g := (U i).indicator f
    let h := (U i)ᶜ.indicator f
    have hgm : Measurable g := hf.indicator (hUm i)
    have hhm : Measurable h := hf.indicator (hUm i).compl
    have hgi : Integrable g := hfi.indicator (hUm i)
    have hhi : Integrable h := hfi.indicator (hUm i).compl
    have hgsub : eLpNorm g p volume ≤ eLpNorm f p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ U i <;> simp [g, hx]
    have hhsub : eLpNorm h p volume ≤ eLpNorm f p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ U i <;> simp [h, hx]
    have hgs : ∀ x, x ∉ U i → g x = 0 := by
      intro x hx
      simp [g, hx]
    have hhs : ∀ x, (∀ j ∈ I, x ∉ U j) → h x = 0 := by
      intro x hx
      by_cases hxi : x ∈ U i
      · simp [h, hxi]
      · have hz : f x = 0 := hfs x (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hxi
          · exact hx j hj)
        simp [h, hz]
    have Hg := hlocal i (Finset.mem_insert_self _ _) g hgm hgi hgs
    have Hh := ih (fun j hj ↦ hlocal j (Finset.mem_insert_of_mem hj)) hhm hhi hhs
    have hsum : f = (fun x ↦ g x + h x) := by
      funext x
      by_cases hx : x ∈ U i <;> simp [g, h, hx]
    have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f = (fun ξ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ + OAI.Analysis.Fourier.LocalSmoothing.angularFourier h ξ) := by
      funext ξ
      rw [hsum]
      exact angularFourier_add hgi hhi ξ
    rw [hF, Finset.sum_insert hi]
    calc
      _ ≤ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier g) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) + eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier h) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
        eLpNorm_add_le (hf := (continuous_angularFourier hgi).aestronglyMeasurable)
          (hg := (continuous_angularFourier hhi).aestronglyMeasurable) hq
      _ ≤ B i * eLpNorm g p volume + (∑ j ∈ I, B j) * eLpNorm h p volume := add_le_add Hg Hh
      _ ≤ B i * eLpNorm f p volume + (∑ j ∈ I, B j) * eLpNorm f p volume := by gcongr
      _ = _ := (add_mul _ _ _).symm

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Greedy coloring with a local-cardinality bound, in a form convenient
for the sparse-ball decomposition in epsilon removal. -/
theorem finite_relation_coloring {X : Type*} (R : X → X → Prop) [DecidableRel R]
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) (hirr : ∀ x, ¬ R x x) (k : ℕ) (hk : 0 < k)
    (S : Finset X)
    (hdeg : ∀ x ∈ S, (S.filter (R x)).card < k) :
    ∃ c : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨fun _ ↦ ⟨0, hk⟩, by simp⟩
  | @insert x S hx ih =>
      have hdegS : ∀ y ∈ S, (S.filter (R y)).card < k := by
        intro y hy
        exact (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_insert x S))).trans_lt (hdeg y (Finset.mem_insert_of_mem hy))
      obtain ⟨c, hc⟩ := ih hdegS
      let used : Finset (Fin k) := (S.filter (R x)).image c
      have hu : used.card < k := (Finset.card_image_le).trans_lt
        ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert x S))).trans_lt
          (hdeg x (Finset.mem_insert_self x S)))
      have hex : ∃ a : Fin k, a ∉ used := by
        by_contra! h
        have he : used = Finset.univ := Finset.eq_univ_iff_forall.mpr h
        simp [he] at hu
      obtain ⟨a, ha⟩ := hex
      refine ⟨Function.update c x a, ?_⟩
      intro y hy z hz hyz
      by_cases hyx : y = x
      · subst y
        have hzx : z ≠ x := by intro he; subst z; exact hirr x hyz
        have hzS : z ∈ S := Finset.mem_of_mem_insert_of_ne hz hzx
        have hcz : c z ∈ used := Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hyz⟩, rfl⟩
        simpa [Function.update_apply, hzx] using (ne_of_mem_of_not_mem hcz ha).symm
      · by_cases hzx : z = x
        · subst z
          have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
          have hcy : c y ∈ used := Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hsymm hyz⟩, rfl⟩
          simpa [Function.update_apply, hyx] using (ne_of_mem_of_not_mem hcy ha)
        · have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
          have hzS : z ∈ S := Finset.mem_of_mem_insert_of_ne hz hzx
          simpa [Function.update_apply, hyx, hzx] using hc y hyS z hzS hyz

/-- A finite set whose radius-`r` neighborhoods have fewer than `k`
other points splits into `k` families separated by at least `r`. -/
theorem finite_metric_coloring {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) (r : ℝ) (k : ℕ) (hk : 0 < k)
    (hdeg : ∀ x ∈ S, (S.filter (fun y ↦ y ≠ x ∧ dist x y < r)).card < k) :
    ∃ c : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → r ≤ dist x y := by
  classical
  obtain ⟨c, hc⟩ := finite_relation_coloring
    (fun x y ↦ y ≠ x ∧ dist x y < r)
    (by intro x y h; exact ⟨h.1.symm, by simpa [dist_comm] using h.2⟩)
    (by intro x h; exact h.1 rfl) k hk S hdeg
  refine ⟨c, ?_⟩
  intro x hx y hy hxy he
  by_contra h
  exact hc x hx y hy ⟨hxy.symm, lt_of_not_ge h⟩ he

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- A finite set admits a separated net with centers in the set, without
ambient compactness or a pre-existing covering-number estimate. -/
theorem finite_separated_cover {X : Type*} [PseudoMetricSpace X]
    (S : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset X, T ⊆ S ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < r := by
  classical
  let separated (T : Finset X) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y
  let candidates := S.powerset.filter separated
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates, separated]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hsep : separated T := (Finset.mem_filter.mp hT).2
  refine ⟨T, hsub, hsep, ?_⟩
  intro x hx
  by_contra! hfar
  have hxT : x ∉ T := by
    intro h
    have H := hfar x h
    exact hr.not_ge (by simpa using H)
  have hins : separated (insert x T) := by
    intro y hy z hz hyz
    by_cases hyx : y = x
    · subst y
      exact hfar z ((Finset.mem_insert.mp hz).resolve_left hyz.symm)
    · by_cases hzx : z = x
      · subst z
        simpa [dist_comm] using hfar y (Finset.mem_of_mem_insert_of_ne hy hyx)
      · exact hsep y (Finset.mem_of_mem_insert_of_ne hy hyx)
          z (Finset.mem_of_mem_insert_of_ne hz hzx) hyz
  have hinc : insert x T ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsub), hins⟩
  have H := hmax (insert x T) hinc
  rw [Finset.card_insert_of_notMem hxT] at H
  omega

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem card_mul_le_of_disjoint_subsets {ι X : Type*} [DecidableEq X]
    (S : Finset ι) (F : Finset X) (B : ι → Finset X) (m : ℕ)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hsub : ∀ i ∈ S, B i ⊆ F) (hcard : ∀ i ∈ S, m ≤ (B i).card) :
    S.card * m ≤ F.card := by
  calc
    S.card * m = ∑ i ∈ S, m := by simp
    _ ≤ ∑ i ∈ S, (B i).card := Finset.sum_le_sum hcard
    _ = (S.biUnion B).card := (Finset.card_biUnion hdisj).symm
    _ ≤ F.card := Finset.card_le_card (by
      intro x hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      exact hsub i hi hx)

/-- Disjoint small neighborhoods around separated centers convert a
lower local density into an upper bound for the number of nearby centers. -/
theorem separated_local_card_bound {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S E : Finset X) {ρ R : ℝ} (hρR : ρ ≤ R) (x : X) (m : ℕ)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * ρ ≤ dist z w)
    (hlower : ∀ z ∈ S, m ≤ (E.filter (fun y ↦ dist z y < ρ)).card) :
    (S.filter (fun z ↦ dist x z < R)).card * m ≤
      (E.filter (fun y ↦ dist x y < 2 * R)).card := by
  classical
  apply card_mul_le_of_disjoint_subsets
    (S.filter (fun z ↦ dist x z < R))
    (E.filter (fun y ↦ dist x y < 2 * R))
    (fun z ↦ E.filter (fun y ↦ dist z y < ρ)) m
  · intro z hz w hw hzw
    apply Finset.disjoint_left.mpr
    intro y hyz hyw
    have hzS := (Finset.mem_filter.mp hz).1
    have hwS := (Finset.mem_filter.mp hw).1
    have hzy := (Finset.mem_filter.mp hyz).2
    have hwy := (Finset.mem_filter.mp hyw).2
    have htri := dist_triangle z y w
    rw [dist_comm y w] at htri
    have hdist := hsep z hzS w hwS hzw
    linarith
  · intro z hz y hy
    have hxz := (Finset.mem_filter.mp hz).2
    obtain ⟨hyE, hzy⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨hyE, ?_⟩
    have htri := dist_triangle x z y
    linarith
  · intro z hz
    exact hlower z (Finset.mem_filter.mp hz).1

/-- The geometric counting estimate combined with greedy coloring.
Each color consists of centers separated at the larger scale `R`. -/
theorem separated_density_coloring {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S E : Finset X) {ρ R : ℝ} (hρR : ρ ≤ R) (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * ρ ≤ dist z w)
    (hlower : ∀ z ∈ S, m ≤ (E.filter (fun y ↦ dist z y < ρ)).card)
    (hupper : ∀ z ∈ S, (E.filter (fun y ↦ dist z y < 2 * R)).card < k * m) :
    ∃ c : X → Fin k, ∀ z ∈ S, ∀ w ∈ S, z ≠ w → c z = c w → R ≤ dist z w := by
  apply finite_metric_coloring S R k hk
  intro z hz
  have H := (separated_local_card_bound S E hρR z m hsep hlower).trans_lt (hupper z hz)
  have Hcard : (S.filter (fun w ↦ dist z w < R)).card < k :=
    (Nat.mul_lt_mul_right hm).mp H
  apply lt_of_le_of_lt (Finset.card_le_card ?_) Hcard
  intro w hw
  obtain ⟨hwS, hneq, hdist⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwS, hdist⟩

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Every point has a first density scale. This elementary stopping-time
step is the source of the small number of sparse families in epsilon removal. -/
theorem exists_density_layer {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (K N : ℕ) (hN : 0 < N) (hcard : E.card ≤ K ^ N)
    (r : ℕ → ℝ) (hr0 : 0 < r 0) (x : X) (hx : x ∈ E) :
    ∃ j < N,
      K ^ j ≤ (E.filter (fun y ↦ dist x y < 2 * r j)).card ∧
      (E.filter (fun y ↦ dist x y < 2 * r (j + 1))).card ≤ K ^ (j + 1) := by
  classical
  let P (k : ℕ) : Prop := 0 < k ∧ k ≤ N ∧
    (E.filter (fun y ↦ dist x y < 2 * r k)).card ≤ K ^ k
  have hex : ∃ k, P k := ⟨N, hN, le_rfl, (Finset.card_filter_le _ _).trans hcard⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkpos : 0 < k := hk.1
  have hkle : k ≤ N := hk.2.1
  have hnext : k - 1 + 1 = k := by omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · by_cases hkone : k = 1
    · have hcount : 0 < (E.filter (fun y ↦ dist x y < 2 * r 0)).card := by
        apply Finset.card_pos.mpr
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hr0)⟩⟩
      convert Nat.succ_le_of_lt hcount using 1 <;> first | (with_reducible_and_instances rfl) | (simp [hkone])
    · have hnot : ¬ P (k - 1) := Nat.find_min hex (by omega)
      have hkminus : 0 < k - 1 := by omega
      have hkminusN : k - 1 ≤ N := by omega
      have hlarge : K ^ (k - 1) < (E.filter (fun y ↦ dist x y < 2 * r (k - 1))).card := by
        by_contra! h
        exact hnot ⟨hkminus, hkminusN, h⟩
      exact hlarge.le
  · simpa only [hnext] using hk.2.2

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- A finite-set version of Tao's sparse covering lemma. There are `N`
layers and `K+1` colors in each layer. The covering radius is `4*r j`,
while equal-colored centers are separated at the freely prescribed next
scale `r (j+1)`. Taking the scales to grow rapidly gives sparse ball families. -/
theorem finite_sparse_cover {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (hcard : E.card ≤ K ^ N)
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hstep : ∀ j < N, 2 * r j ≤ r (j + 1)) :
    ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w → r (j + 1) ≤ dist z w) ∧
      ∀ x ∈ E, ∃ j : Fin N, ∃ y ∈ T j, dist x y < 4 * r j := by
  classical
  let A (j : Fin N) : Finset X := E.filter (fun x ↦
    K ^ (j : ℕ) ≤ (E.filter (fun y ↦ dist x y < 2 * r j)).card ∧
    (E.filter (fun y ↦ dist x y < 2 * r (j + 1))).card ≤ K ^ ((j : ℕ) + 1))
  have hex (j : Fin N) : ∃ T : Finset X, ∃ c : X → Fin (K + 1),
      T ⊆ E ∧
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → c z = c w → r (j + 1) ≤ dist z w) ∧
      ∀ x ∈ A j, ∃ y ∈ T, dist x y < 4 * r j := by
    obtain ⟨T, hTA, hsep, hcover⟩ := finite_separated_cover (A j)
      (show 0 < 4 * r j from mul_pos (by norm_num) (hr j))
    have hTE : T ⊆ E := hTA.trans (Finset.filter_subset _ _)
    have hsmall : ∀ z ∈ T, K ^ (j : ℕ) ≤
        (E.filter (fun y ↦ dist z y < 2 * r j)).card := by
      intro z hz
      exact (Finset.mem_filter.mp (hTA hz)).2.1
    have hlarge : ∀ z ∈ T, (E.filter (fun y ↦ dist z y < 2 * r (j + 1))).card <
        (K + 1) * K ^ (j : ℕ) := by
      intro z hz
      have H := (Finset.mem_filter.mp (hTA hz)).2.2
      have hpow : 0 < K ^ (j : ℕ) := pow_pos hK _
      rw [pow_succ] at H
      nlinarith
    obtain ⟨c, hc⟩ := separated_density_coloring T E (hstep j j.isLt)
      (K ^ (j : ℕ)) (K + 1) (pow_pos hK _) (by omega)
      (by intro z hz w hw hzw; simpa only [show 2 * (2 * r j) = 4 * r j by ring] using hsep z hz w hw hzw)
      hsmall hlarge
    exact ⟨T, c, hTE, hc, hcover⟩
  choose T c hTE hc hcover using hex
  refine ⟨T, c, hTE, hc, ?_⟩
  intro x hx
  obtain ⟨j, hj, hlo, hhi⟩ := exists_density_layer E K N hN hcard r (hr 0) x hx
  let j' : Fin N := ⟨j, hj⟩
  have hxA : x ∈ A j' := Finset.mem_filter.mpr ⟨hx, hlo, hhi⟩
  obtain ⟨y, hy, hxy⟩ := hcover j' x hxA
  exact ⟨j', y, hy, hxy⟩

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def sparseScale (M D j : ℕ) : ℝ :=
  (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ j)

theorem sparseScale_succ (M D j : ℕ) :
    sparseScale M D (j + 1) = sparseScale M D j ^ (3 * D + 1) := by
  simp only [sparseScale, pow_succ, pow_mul]

theorem sparseScale_base_le (M D j : ℕ) :
    4 * ((M : ℝ) + 1) ≤ sparseScale M D j := by
  apply le_self_pow₀
  · have h := Nat.cast_nonneg (α := ℝ) M
    linarith
  · exact (pow_pos (by omega : 0 < 3 * D + 1) j).ne'

theorem sparseScale_ge_four (M D j : ℕ) : 4 ≤ sparseScale M D j :=
  (by have h := Nat.cast_nonneg (α := ℝ) M; linarith : 4 ≤ 4 * ((M : ℝ) + 1)).trans
    (sparseScale_base_le M D j)

theorem sparseScale_step (M D j : ℕ) (hD : 0 < D) :
    2 * sparseScale M D j ≤ sparseScale M D (j + 1) := by
  rw [sparseScale_succ]
  have hfour := sparseScale_ge_four M D j
  have hsq : 2 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  exact hsq.trans (pow_le_pow_right₀ (by linarith) (by omega))

theorem sparseScale_mono (M D : ℕ) : Monotone (sparseScale M D) := by
  intro i j hij
  apply pow_le_pow_right₀ (by have h := Nat.cast_nonneg (α := ℝ) M; linarith)
  exact pow_le_pow_right₀ (by omega : 1 ≤ 3 * D + 1) hij

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Choose the branching number so that a depth-`N` density decomposition
has only `O(M^(1/N))` colors per layer. -/
theorem exists_sparse_branching (M N : ℕ) (hM : 1 ≤ M) (hN : 0 < N) :
    ∃ K : ℕ, 0 < K ∧ M ≤ K ^ N ∧
      ((K + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) ^ (1 / (N : ℝ)) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a : ℝ := (M : ℝ) ^ (1 / (N : ℝ))
  have ha : 1 ≤ a := Real.one_le_rpow hMr (one_div_nonneg.mpr hNr.le)
  have ha0 : 0 ≤ a := by linarith
  let K := Nat.floor a + 1
  have haK : a ≤ (K : ℝ) := by
    exact le_of_lt (by simpa only [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a)
  have haN : a ^ N = (M : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0,
      one_div_mul_cancel (ne_of_gt hNr), Real.rpow_one]
  have hpower : (M : ℝ) ≤ (K : ℝ) ^ N := by
    rw [← haN]
    exact pow_le_pow_left₀ ha0 haK N
  have hMK : M ≤ K ^ N := by exact_mod_cast hpower
  refine ⟨K, by omega, hMK, ?_⟩
  have hfloor := Nat.floor_le ha0
  simp only [K, Nat.cast_add, Nat.cast_one]
  change (Nat.floor a : ℝ) + 1 + 1 ≤ 3 * a
  linarith

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sparseScale_separation_five (M D j : ℕ) (hM : 1 ≤ M) :
    (5 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ sparseScale M D (j + 1) := by
  have hbase := sparseScale_base_le M D j
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlarge : 8 ≤ sparseScale M D j := by linarith
  have hsmall : (M : ℝ) ≤ sparseScale M D j := by linarith
  have hsq : 5 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  calc
    _ ≤ (sparseScale M D j ^ 2) ^ D * sparseScale M D j ^ D := by gcongr
    _ = sparseScale M D j ^ (3 * D) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ sparseScale M D j ^ (3 * D + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := (sparseScale_succ M D j).symm

/-- The geometric epsilon-removal cover, thickened to the union of
unit balls around the original finite set of centers. -/
theorem unit_ball_sparse_cover {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (M N D : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M)
    (hN : 0 < N) (hD : 0 < D) :
    ∃ K : ℕ, ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      ((N * (K + 1) : ℕ) : ℝ) ≤ 3 * N * (M : ℝ) ^ (1 / (N : ℝ)) ∧
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w →
        (5 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ dist z w) ∧
      (∀ x, (∃ e ∈ E, dist x e < 1) →
        ∃ j : Fin N, ∃ y ∈ T j, dist x y < 5 * sparseScale M D j) ∧
      ∀ j : Fin N, 5 * sparseScale M D j ≤
        5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N) := by
  obtain ⟨K, hK, hMK, hcolor⟩ := exists_sparse_branching M N hM hN
  obtain ⟨T, c, hTE, hsep, hcover⟩ := finite_sparse_cover E K N hK hN (hcard.trans hMK)
    (sparseScale M D)
    (fun j ↦ (by norm_num : (0 : ℝ) < 4).trans_le (sparseScale_ge_four M D j))
    (fun j _ ↦ sparseScale_step M D j hD)
  refine ⟨K, T, c, ?_, hTE, ?_, ?_, ?_⟩
  · have H := mul_le_mul_of_nonneg_left hcolor (Nat.cast_nonneg (α := ℝ) N)
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using H
  · intro j z hz w hw hzw hc
    exact (sparseScale_separation_five M D j hM).trans (hsep j z hz w hw hzw hc)
  · intro x hx
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨j, y, hy, hey⟩ := hcover e he
    refine ⟨j, y, hy, ?_⟩
    have hr := sparseScale_ge_four M D j
    have htri := dist_triangle x e y
    linarith
  · intro j
    exact mul_le_mul_of_nonneg_left (sparseScale_mono M D (Nat.le_of_lt j.isLt)) (by norm_num)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The sparse-ball estimate used in epsilon removal. The separation depends
polynomially on both radius and the actual number of centers. -/
def SparseFourierBound (n : ℕ) (p : ℝ≥0∞) (α : ℝ) (D : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ T : Finset (Space n),
    (∀ z ∈ T, ∀ w ∈ T, z ≠ w → R ^ D * (T.card : ℝ) ^ D ≤ dist z w) →
    ∀ f : Space n → ℂ, Measurable f → Integrable f →
      (∀ x, (∀ z ∈ T, x ∉ ball z R) → f x = 0) →
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal (R ^ α) * eLpNorm f p volume

/-- Sparse estimates and the quantitative geometric cover give an explicit
norm bound on every finite union of unit balls. -/
theorem sparseFourierBound_unit_ball_cover {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 ≤ α) {D : ℕ} (hD : 0 < D) {C : ℝ≥0∞}
    (hSparse : SparseFourierBound n p α D C)
    (E : Finset (Space n)) (M N : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M) (hN : 0 < N)
    {f : Space n → ℂ} (hf : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (C * ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N)) ^ α)) *
          eLpNorm f p volume := by
  classical
  obtain ⟨K, T, c, hcount, hTE, hsep, hcover, hR⟩ :=
    unit_ball_sparse_cover E M N D hM hcard hN hD
  let S (i : Fin N × Fin (K + 1)) := (T i.1).filter (fun z ↦ c i.1 z = i.2)
  let R (j : Fin N) := 5 * sparseScale M D j
  let Rmax : ℝ := 5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N)
  let U (i : Fin N × Fin (K + 1)) := ⋃ z ∈ S i, ball z (R i.1)
  have hUm : ∀ i, MeasurableSet (U i) := by
    intro i
    exact (isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ isOpen_ball).measurableSet
  have hRi (j : Fin N) : 1 ≤ R j := by
    have H := sparseScale_ge_four M D j
    dsimp [R]
    linarith
  have hSi (i : Fin N × Fin (K + 1)) : (S i).card ≤ M :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card (hTE i.1)).trans hcard)
  have hSsep (i : Fin N × Fin (K + 1)) : ∀ z ∈ S i, ∀ w ∈ S i,
      z ≠ w → (R i.1) ^ D * ((S i).card : ℝ) ^ D ≤ dist z w := by
    intro z hz w hw hzw
    have hz' := Finset.mem_filter.mp hz
    have hw' := Finset.mem_filter.mp hw
    have H := hsep i.1 z hz'.1 w hw'.1 hzw (hz'.2.trans hw'.2.symm)
    apply le_trans _ H
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_trans zero_le_one (hRi i.1)) D)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSi i) D
  have H := fourier_bound_of_finite_cover Finset.univ U hUm
    (fun i ↦ C * ENNReal.ofReal ((R i.1) ^ α)) hp (fun i _ g hgm hgi hgs ↦ by
      apply hSparse (R i.1) (hRi i.1) (S i) (hSsep i) g hgm hgi
      intro x hx
      apply hgs x
      simp only [U, mem_iUnion, not_exists]
      exact hx) hf hfi (fun x hx ↦ by
        apply hfs x
        intro e he hxe
        obtain ⟨j, y, hy, hxy⟩ := hcover x ⟨e, he, hxe⟩
        apply hx (j, c j y) (Finset.mem_univ _)
        change x ∈ ⋃ z ∈ S (j, c j y), ball z (R j)
        exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hy, rfl⟩, hxy⟩⟩)
  have hsum : (∑ i : Fin N × Fin (K + 1), C * ENNReal.ofReal ((R i.1) ^ α)) ≤
      ((N * (K + 1) : ℕ) : ℝ≥0∞) * (C * ENNReal.ofReal (Rmax ^ α)) := by
    calc
      _ ≤ ∑ _i : Fin N × Fin (K + 1), C * ENNReal.ofReal (Rmax ^ α) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul le_rfl _ zero_le zero_le
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow (le_trans zero_le_one (hRi i.1)) (hR i.1) hα
      _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul]
  have hcountE : ((N * (K + 1) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcount
  exact H.trans (mul_le_mul (hsum.trans (mul_le_mul hcountE le_rfl zero_le zero_le)) le_rfl zero_le zero_le)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The explicit sparse covering constant has only a small power dependence
on the number of occupied unit balls. -/
theorem sparse_cover_growth_bound {M α : ℝ} (hM : 1 ≤ M) (hα : 0 ≤ α)
    (N k : ℕ) :
    (3 * N * M ^ (1 / (N : ℝ))) * (5 * (4 * (M + 1)) ^ k) ^ α ≤
      (3 * N * (5 * (8 : ℝ) ^ k) ^ α) * M ^ (1 / (N : ℝ) + k * α) := by
  have hM0 : 0 < M := by linarith
  have hbase : 4 * (M + 1) ≤ 8 * M := by linarith
  calc
    _ ≤ (3 * N * M ^ (1 / (N : ℝ))) * (5 * (8 * M) ^ k) ^ α := by
      gcongr
    _ = (3 * N * M ^ (1 / (N : ℝ))) *
        ((5 * (8 : ℝ) ^ k) ^ α * M ^ ((k : ℝ) * α)) := by
      rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (pow_nonneg hM0.le k),
        ← Real.rpow_natCast_mul hM0.le]
    _ = _ := by
      rw [Real.rpow_add hM0]
      ring

/-- One first chooses the number of covering layers, then a sufficiently
small local loss. This is the quantitative exponent selection in epsilon removal. -/
theorem exists_sparse_cover_loss {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧
      1 / (N : ℝ) + (((3 * D + 1) ^ N : ℕ) : ℝ) * α < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : 0 < (N : ℝ) := (div_pos (by norm_num) hε).trans hN
  have hNnat : 0 < N := by exact_mod_cast hN0
  have hhalf : 1 / (N : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hN0).mpr
    have H := (div_lt_iff₀ hε).mp hN
    nlinarith
  let k : ℝ := (((3 * D + 1) ^ N : ℕ) : ℝ)
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast pow_pos (by omega : 0 < 3 * D + 1) N
  refine ⟨N, hNnat, ε / (4 * k), div_pos hε (by positivity), ?_⟩
  change 1 / (N : ℝ) + k * (ε / (4 * k)) < ε
  have he : k * (ε / (4 * k)) = ε / 4 := by field_simp
  rw [he]
  linarith

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Arbitrarily small sparse-radius losses imply an arbitrarily small loss
in the number of occupied unit balls, with one uniform constant. -/
theorem unit_ball_small_loss_of_sparse {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ SparseFourierBound n p α D C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ E : Finset (Space n), ∀ M : ℕ, 1 ≤ M → E.card ≤ M →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
        (∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) →
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
            A * ENNReal.ofReal ((M : ℝ) ^ ε) * eLpNorm f p volume := by
  obtain ⟨N, hN, α, hα, hgap⟩ := exists_sparse_cover_loss hε D
  obtain ⟨C, hCt, hC⟩ := hSparse α hα
  let k : ℕ := (3 * D + 1) ^ N
  let A : ℝ := 3 * N * (5 * (8 : ℝ) ^ k) ^ α
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  refine ⟨C * ENNReal.ofReal A, ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top, ?_⟩
  intro E M hM hcard f hf hfi hfs
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : 0 < (M : ℝ) := by linarith
  have HG := sparse_cover_growth_bound hMR hα.le N k
  have HP : (M : ℝ) ^ (1 / (N : ℝ) + (k : ℝ) * α) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hMR hgap.le
  calc
    _ ≤ ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (C * ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α)) * eLpNorm f p volume :=
      sparseFourierBound_unit_ball_cover hp hα.le hD hC E M N hM hcard hN hf hfi hfs
    _ = (C * ENNReal.ofReal ((3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α)) * eLpNorm f p volume := by
      have he : ENNReal.ofReal ((3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
          (5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α) =
          ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
            ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α) :=
        ENNReal.ofReal_mul (by positivity)
      rw [he]
      ring
    _ ≤ (C * ENNReal.ofReal (A * (M : ℝ) ^ (1 / (N : ℝ) + (k : ℝ) * α))) *
        eLpNorm f p volume := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply mul_le_mul le_rfl _ zero_le zero_le
      exact ENNReal.ofReal_le_ofReal HG
    _ ≤ (C * ENNReal.ofReal (A * (M : ℝ) ^ ε)) * eLpNorm f p volume := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply mul_le_mul le_rfl _ zero_le zero_le
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left HP hA)
    _ = _ := by
      rw [ENNReal.ofReal_mul hA]
      ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The small-loss physical-space estimate controls finite exponential
sums on every unit-separated set, with no dependence on its cardinality
other than the displayed strict power. -/
theorem bounded_phases_of_unit_ball_loss {n : ℕ} {p ε : ℝ} (hp : 0 < p)
    (_ : 0 < ε) {A : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hbound : ∀ E : Finset (Space n), ∀ M : ℕ, 1 ≤ M → E.card ≤ M →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
        (∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) →
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
            A * ENNReal.ofReal ((M : ℝ) ^ ε) * eLpNorm f (ENNReal.ofReal p) volume) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ E : Finset (Space n),
      (∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w) →
      ∀ a : Space n → ℂ, (∀ z ∈ E, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          B * ENNReal.ofReal ((E.card : ℝ) ^ (ε + 1 / p)) := by
  let V := volume (ball (0 : Space n) (1 / 4))
  let c := ENNReal.ofReal (V.toReal / 2)
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hVp : 0 < V := measure_ball_pos volume _ (by norm_num)
  have hcp : 0 < c := ENNReal.ofReal_pos.mpr (by
    exact div_pos (ENNReal.toReal_pos hVp.ne' hVt) (by norm_num))
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨c⁻¹ * A * V ^ (1 / p), ?_, ?_⟩
  · apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcp.ne') hAt)
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  intro E hsep a ha
  by_cases he : E.Nonempty
  · have hM : 1 ≤ E.card := he.card_pos
    have HM : 0 < (E.card : ℝ) := by exact_mod_cast he.card_pos
    have H := hbound E E.card hM le_rfl (separatedBumpSum E a)
      (measurable_separatedBumpSum E a) (integrable_separatedBumpSum E a) (by
        intro x hx
        apply separatedBumpSum_eq_zero
        intro z hz hxz
        exact hx z hz (ball_subset_ball (by norm_num) hxz))
    have HL := eLpNorm_finitePhaseSum_le_bumps E a (ENNReal.ofReal p)
    have HN := eLpNorm_separatedBumpSum_le hp E a hsep ha
    have HP : ENNReal.ofReal ((E.card : ℝ) ^ ε) *
        ((E.card : ℝ≥0∞) * V) ^ (1 / p) =
        V ^ (1 / p) * ENNReal.ofReal ((E.card : ℝ) ^ (ε + 1 / p)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have hcN : (E.card : ℝ≥0∞) = ENNReal.ofReal (E.card : ℝ) := by simp
      rw [hcN, ENNReal.ofReal_rpow_of_pos HM,
        Real.rpow_add HM, ENNReal.ofReal_mul (by positivity)]
      ring
    calc
      _ = c⁻¹ * (c * eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcp.ne' hct, one_mul]
      _ ≤ c⁻¹ * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
        gcongr
        exact HL
      _ ≤ c⁻¹ * (A * ENNReal.ofReal ((E.card : ℝ) ^ ε) *
          eLpNorm (separatedBumpSum E a) (ENNReal.ofReal p) volume) := by gcongr
      _ ≤ c⁻¹ * (A * ENNReal.ofReal ((E.card : ℝ) ^ ε) *
          ((E.card : ℝ≥0∞) * V) ^ (1 / p)) := by gcongr
      _ = _ := by rw [mul_assoc A, HP]; ring
  · have he0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    subst E
    have hP : finitePhaseSum (∅ : Finset (Space n)) a = 0 := by
      funext x
      simp [finitePhaseSum]
    rw [hP, eLpNorm_zero]
    exact zero_le

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The finite counting-measure form of the distribution estimate. -/
theorem finite_card_norm_gt_le {X : Type*} (E : Finset X) (a : X → ℂ)
    {q l : ℝ} (hq : 0 < q) (hl : 0 < l)
    (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1) :
    ((E.filter (fun z ↦ l < ‖a z‖)).card : ℝ) ≤ l ^ (-q) := by
  classical
  let S := E.filter (fun z ↦ l < ‖a z‖)
  have H : (S.card : ℝ) * l ^ q ≤ 1 := by
    calc
      _ = ∑ z ∈ S, l ^ q := by simp
      _ ≤ ∑ z ∈ S, ‖a z‖ ^ q := by
        apply Finset.sum_le_sum
        intro z hz
        exact Real.rpow_le_rpow hl.le (Finset.mem_filter.mp hz).2.le hq.le
      _ ≤ ∑ z ∈ E, ‖a z‖ ^ q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro z hz hzs
        positivity
      _ ≤ 1 := hsum
  have HH := (le_div_iff₀ (Real.rpow_pos_of_pos hl q)).mpr H
  simpa only [one_div, Real.rpow_neg hl.le] using HH

theorem finite_norm_le_one_of_sum_rpow_le_one {X : Type*} (E : Finset X) (a : X → ℂ)
    {q : ℝ} (hq : 0 < q) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1)
    {z : X} (hz : z ∈ E) : ‖a z‖ ≤ 1 := by
  have H : ‖a z‖ ^ q ≤ 1 :=
    (Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hz).trans hsum
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hq).mp
    (by simpa only [Real.one_rpow] using H)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem finitePhaseSum_const_mul {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (c : ℂ) :
    finitePhaseSum E (fun z ↦ c * a z) = c • finitePhaseSum E a := by
  funext ξ
  simp only [finitePhaseSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem finitePhaseSum_band_filter {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (l u : ℝ) :
    finitePhaseSum E (amplitudeBand a l u) =
      finitePhaseSum (E.filter (fun z ↦ l < ‖a z‖)) (amplitudeBand a l u) := by
  classical
  funext ξ
  unfold finitePhaseSum
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hzs
  have hz' : ‖a z‖ ≤ l := by
    exact le_of_not_gt (fun h ↦ hzs (Finset.mem_filter.mpr ⟨hz, h⟩))
  rw [amplitudeBand_eq_zero_of_le a l u hz', zero_mul]

theorem finitePhaseSum_band_bound {n : ℕ} (E : Finset (Space n))
    {p : ℝ≥0∞} {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) → eLpNorm (finitePhaseSum S a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((S.card : ℝ) ^ s))
    (a : Space n → ℂ) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1)
    {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    eLpNorm (finitePhaseSum E (amplitudeBand a l u)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal (u * l ^ (-q * s)) := by
  classical
  let S := E.filter (fun z ↦ l < ‖a z‖)
  let b : Space n → ℂ := fun z ↦ (u : ℂ)⁻¹ * amplitudeBand a l u z
  have hb : ∀ z ∈ S, ‖b z‖ ≤ 1 := by
    intro z hz
    change ‖(u : ℂ)⁻¹ * amplitudeBand a l u z‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    calc
      _ ≤ u⁻¹ * u := mul_le_mul_of_nonneg_left (norm_amplitudeBand_le_upper a l hu.le z) (by positivity)
      _ = 1 := inv_mul_cancel₀ hu.ne'
  have H := hres S (Finset.filter_subset _ _) b hb
  have hc := finite_card_norm_gt_le E a hq hl hsum
  have hpow : (S.card : ℝ) ^ s ≤ l ^ (-q * s) := by
    calc
      _ ≤ (l ^ (-q)) ^ s := Real.rpow_le_rpow (by positivity) hc hs
      _ = _ := (Real.rpow_mul hl.le _ _).symm
  have he : amplitudeBand a l u = (fun z ↦ (u : ℂ) * b z) := by
    funext z
    dsimp [b]
    rw [← mul_assoc, mul_inv_cancel₀ (show (u : ℂ) ≠ 0 by exact_mod_cast hu.ne'), one_mul]
  rw [finitePhaseSum_band_filter, he, finitePhaseSum_const_mul, eLpNorm_const_smul]
  have hnorm : ‖(u : ℂ)‖ₑ = ENNReal.ofReal u := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  rw [hnorm]
  calc
    _ ≤ ENNReal.ofReal u * (C * ENNReal.ofReal ((S.card : ℝ) ^ s)) := by gcongr
    _ ≤ ENNReal.ofReal u * (C * ENNReal.ofReal (l ^ (-q * s))) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hu.le]; ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem dyadic_high_monotone : Monotone (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num) hij

theorem dyadic_low_antitone : Antitone (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

theorem amplitudeBand_dyadic_decomposition {X : Type*} (f : X → ℂ) (N : ℕ) (x : X) :
    amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x =
      (∑ k ∈ Finset.range N, amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) x) +
      ∑ k ∈ Finset.range N, amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) x := by
  rw [sum_amplitudeBand_high f _ dyadic_high_monotone,
    sum_amplitudeBand_low f _ dyadic_low_antitone,
    amplitudeBand_eq_high_sub_high f (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 2) N)]
  simp only [pow_zero]
  ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem pow_mul_rpow_band {b : ℝ} (hb : 0 < b) (k : ℕ) (t : ℝ) :
    b ^ k * (b ^ k) ^ t = (b ^ (1 + t)) ^ k := by
  calc
    _ = (b ^ k) ^ (1 + t) := by rw [Real.rpow_add (pow_pos hb k), Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_natCast_mul hb.le,
        show (k : ℝ) * (1 + t) = (1 + t) * k by ring,
        Real.rpow_mul_natCast hb.le]

theorem sum_mul_ofReal_geometric_le (A : ℝ≥0∞) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, A * ENNReal.ofReal (r ^ k)) ≤
      A * ENNReal.ofReal ((1 - r)⁻¹) := by
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ pow_nonneg hr0 k)]
  apply mul_le_mul le_rfl _ zero_le zero_le
  apply ENNReal.ofReal_le_ofReal
  simpa only [zero_add] using OAI.Analysis.Fourier.BochnerRiesz.sum_geometric_shift_le hr0 hr1 0 N

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem finitePhaseSum_congr_on {n : ℕ} (E : Finset (Space n))
    {a b : Space n → ℂ} (hab : ∀ z ∈ E, a z = b z) :
    finitePhaseSum E a = finitePhaseSum E b := by
  funext ξ
  exact Finset.sum_congr rfl (fun z hz ↦ by rw [hab z hz])

theorem finitePhaseSum_sum {n : ℕ} {ι : Type*} (E : Finset (Space n))
    (I : Finset ι) (a : ι → Space n → ℂ) :
    finitePhaseSum E (fun z ↦ ∑ i ∈ I, a i z) =
      fun ξ ↦ ∑ i ∈ I, finitePhaseSum E (a i) ξ := by
  funext ξ
  simp only [finitePhaseSum, Finset.sum_mul]
  exact Finset.sum_comm

theorem finitePhaseSum_low_decomposition {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) (N : ℕ) :
    finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) =
      fun ξ ↦ ∑ k ∈ Finset.range N,
        finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ := by
  rw [← finitePhaseSum_sum]
  apply finitePhaseSum_congr_on
  intro z hz
  rw [amplitudeBand_dyadic_decomposition]
  have H : (∑ k ∈ Finset.range N, amplitudeBand a ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) z) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact amplitudeBand_eq_zero_of_le a _ _ ((ha z hz).trans (one_le_pow₀ (by norm_num)))
  rw [H, zero_add]

/-- Restricted finite exponential-sum bounds improve to strong bounds at
every smaller input exponent, uniformly in the finite set. -/
theorem finitePhaseSum_normalized_bound {n : ℕ} (E : Finset (Space n))
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 ≤ s) (hqs : q * s < 1)
    {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum S a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((S.card : ℝ) ^ s))
    (a : Space n → ℂ) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1) :
    eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) *
        ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (1 + -q * s))⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have ha : ∀ z ∈ E, ‖a z‖ ≤ 1 :=
    fun z hz ↦ finite_norm_le_one_of_sum_rpow_le_one E a hq hsum hz
  let ρ : ℝ := (1 / 2 : ℝ) ^ (1 + -q * s)
  have hρ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have Hk (k : ℕ) :
      eLpNorm (finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)))
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) * ENNReal.ofReal (ρ ^ k) := by
    have H := finitePhaseSum_band_bound E hq hs hres a hsum
      (l := (1 / 2 : ℝ) ^ (k + 1)) (u := (1 / 2 : ℝ) ^ k) (by positivity) (by positivity)
    have he : (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1)) ^ (-q * s) =
        (1 / 2 : ℝ) ^ (-q * s) * ρ ^ k := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
      rw [show (1 / 2 : ℝ) ^ k * (((1 / 2 : ℝ) ^ k) ^ (-q * s) *
          (1 / 2 : ℝ) ^ (-q * s)) =
        (1 / 2 : ℝ) ^ (-q * s) * ((1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ (-q * s)) by ring]
      rw [pow_mul_rpow_band (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [he, ENNReal.ofReal_mul (by positivity)] at H
    simpa only [mul_assoc] using H
  have hlim : ∀ ξ, Tendsto (fun N : ℕ ↦
      finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) ξ)
      atTop (𝓝 (finitePhaseSum E a ξ)) := by
    intro ξ
    exact tendsto_finsetSum E (fun z hz ↦ (tendsto_amplitudeBand a z).mul tendsto_const_nhds)
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (fun N ↦ (continuous_finitePhaseSum E _).aestronglyMeasurable)
    (continuous_finitePhaseSum E a).aestronglyMeasurable hlim hp0
  intro N
  rw [finitePhaseSum_low_decomposition E a ha N]
  have hsumNorm : eLpNorm (fun ξ ↦ ∑ k ∈ Finset.range N,
      finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ)
      (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ∑ k ∈ Finset.range N, eLpNorm
        (finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)))
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    have he : (fun ξ ↦ ∑ k ∈ Finset.range N,
        finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ) =
        ∑ k ∈ Finset.range N,
          finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) := by
      funext ξ
      simp only [Finset.sum_apply]
    rw [he]
    exact eLpNorm_sum_le (hfs := fun _ _ => (continuous_finitePhaseSum E _).aestronglyMeasurable) hpE
  exact hsumNorm.trans ((Finset.sum_le_sum (fun k _ ↦ Hk k)).trans
    (sum_mul_ofReal_geometric_le _ (by dsimp [ρ] <;> positivity) hρ N))

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def phaseInterpolationConstant (q s : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) *
    ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (1 + -q * s))⁻¹)

theorem phaseInterpolationConstant_ne_top {q s : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    phaseInterpolationConstant q s C ≠ ⊤ := by
  unfold phaseInterpolationConstant
  finiteness

theorem finitePhaseSum_strong_bound {n : ℕ} (E : Finset (Space n))
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 ≤ s) (hqs : q * s < 1)
    {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum S a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((S.card : ℝ) ^ s)) (a : Space n → ℂ) :
    eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      phaseInterpolationConstant q s C * ENNReal.ofReal ((∑ z ∈ E, ‖a z‖ ^ q) ^ (1 / q)) := by
  let S : ℝ := ∑ z ∈ E, ‖a z‖ ^ q
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hS : S = 0
  · have ha : ∀ z ∈ E, a z = 0 := by
      intro z hz
      have H : ‖a z‖ ^ q ≤ 0 := by
        calc
          _ ≤ S := Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hz
          _ = 0 := hS
      have Hzero : ‖a z‖ ^ q = 0 := le_antisymm H (Real.rpow_nonneg (norm_nonneg _) _)
      have hn : ‖a z‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hq.ne').mp Hzero
      exact norm_eq_zero.mp hn
    have hP : finitePhaseSum E a = 0 := by
      funext ξ
      apply Finset.sum_eq_zero
      intro z hz
      rw [ha z hz, zero_mul]
    rw [hP, eLpNorm_zero]
    exact zero_le
  have hSp : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
  let N := S ^ (1 / q)
  have hNp : 0 < N := Real.rpow_pos_of_pos hSp _
  have hNq : N ^ q = S := by
    dsimp [N]
    rw [← Real.rpow_mul hSp.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  let b : Space n → ℂ := fun z ↦ ((N⁻¹ : ℝ) : ℂ) * a z
  have hsum : (∑ z ∈ E, ‖b z‖ ^ q) ≤ 1 := by
    have he (z : Space n) : ‖b z‖ ^ q = (N ^ q)⁻¹ * ‖a z‖ ^ q := by
      dsimp [b]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp),
        Real.mul_rpow (inv_nonneg.mpr hNp.le) (norm_nonneg _), Real.inv_rpow hNp.le]
    simp_rw [he]
    rw [← Finset.mul_sum, hNq]
    change S⁻¹ * S ≤ 1
    rw [inv_mul_cancel₀ hS]
  have H := finitePhaseSum_normalized_bound E hp hq hs hqs hres b hsum
  have he : a = (fun z ↦ (N : ℂ) * b z) := by
    funext z
    dsimp [b]
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hNp.ne'), one_mul]
  have hPeq : finitePhaseSum E a = (N : ℂ) • finitePhaseSum E b := by
    conv_lhs => rw [he]
    exact finitePhaseSum_const_mul E b (N : ℂ)
  rw [hPeq, eLpNorm_const_smul]
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp]
  rw [hn]
  calc
    _ ≤ ENNReal.ofReal N * phaseInterpolationConstant q s C := by
      gcongr
      exact H
    _ = _ := mul_comm _ _

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem integerVector_dist_ge_one {n : ℕ} {k l : Fin n → ℤ} (hkl : k ≠ l) :
    1 ≤ dist (OAI.Analysis.Fourier.WavePackets.integerVector k) (OAI.Analysis.Fourier.WavePackets.integerVector l) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra h
    push Not at h
    exact hkl (funext h)
  have hdiff : (1 : ℝ) ≤ |(k i : ℝ) - (l i : ℝ)| := by
    rcases lt_or_gt_of_ne hi with h | h
    · have H : (k i : ℝ) + 1 ≤ l i := by exact_mod_cast (show k i + 1 ≤ l i by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have H : (l i : ℝ) + 1 ≤ k i := by exact_mod_cast (show l i + 1 ≤ k i by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have H := PiLp.norm_apply_le (OAI.Analysis.Fourier.WavePackets.integerVector k - OAI.Analysis.Fourier.WavePackets.integerVector l) i
  change |(k i : ℝ) - (l i : ℝ)| ≤ ‖OAI.Analysis.Fourier.WavePackets.integerVector k - OAI.Analysis.Fourier.WavePackets.integerVector l‖ at H
  exact hdiff.trans (by simpa only [dist_eq_norm] using H)

theorem integerVector_image_separated {n : ℕ} (E : Finset (Fin n → ℤ)) :
    ∀ z ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector, ∀ w ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector,
      z ≠ w → 1 ≤ dist z w := by
  classical
  intro z hz w hw hzw
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw
  exact integerVector_dist_ge_one (fun h ↦ hzw (congrArg OAI.Analysis.Fourier.WavePackets.integerVector h))

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def latticePhaseSum {n : ℕ} (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) : Space n → ℂ :=
  fun ξ ↦ ∑ k ∈ E, a k * Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k) ξ : ℝ) : ℂ))

theorem finitePhaseSum_integerVector {n : ℕ} (E : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    finitePhaseSum (E.image OAI.Analysis.Fourier.WavePackets.integerVector)
      (Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0)) = latticePhaseSum E a := by
  classical
  funext ξ
  unfold finitePhaseSum latticePhaseSum
  rw [Finset.sum_image]
  · simp only [OAI.Analysis.Fourier.WavePackets.integerVector_injective.extend_apply]
  · intro i hi j hj hij
    exact OAI.Analysis.Fourier.WavePackets.integerVector_injective hij

theorem latticePhaseSum_bound_of_separated {n : ℕ} {p : ℝ≥0∞} {q : ℝ} {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Space n),
      (∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w) → ∀ a : Space n → ℂ,
        eLpNorm (finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((∑ z ∈ E, ‖a z‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    eLpNorm (latticePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  classical
  have H := hbound (E.image OAI.Analysis.Fourier.WavePackets.integerVector) (integerVector_image_separated E)
    (Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0))
  rw [finitePhaseSum_integerVector] at H
  have he : (∑ z ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector,
      ‖Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0) z‖ ^ q) =
      ∑ k ∈ E, ‖a k‖ ^ q := by
    rw [Finset.sum_image]
    · simp only [OAI.Analysis.Fourier.WavePackets.integerVector_injective.extend_apply]
    · intro i hi j hj hij
      exact OAI.Analysis.Fourier.WavePackets.integerVector_injective hij
  rwa [he] at H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Quantitative epsilon removal on the integer lattice. This conclusion
has no support-size loss and one constant for all finite coefficient sets. -/
theorem sparse_bound_implies_lattice_bound {n : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q < p) {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal p) α D C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hp : 1 ≤ p := hq.trans hqp.le
  have hp0 : 0 < p := hq0.trans hqp
  have hgap : 0 < 1 / q - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 hqp)
  let ε : ℝ := (1 / q - 1 / p) / 2
  have hε : 0 < ε := by dsimp [ε] <;> positivity
  have hs : 0 ≤ ε + 1 / p := by positivity
  have hqs : q * (ε + 1 / p) < 1 := by
    have H : ε + 1 / p < 1 / q := by dsimp [ε] <;> linarith
    have H' := mul_lt_mul_of_pos_left H hq0
    simpa only [mul_one_div_cancel hq0.ne'] using H'
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨A, hAt, hA⟩ := unit_ball_small_loss_of_sparse hpE hD hSparse hε
  obtain ⟨B, hBt, hB⟩ := bounded_phases_of_unit_ball_loss hp0 hε hAt hA
  refine ⟨phaseInterpolationConstant q (ε + 1 / p) B,
    phaseInterpolationConstant_ne_top hBt, ?_⟩
  apply latticePhaseSum_bound_of_separated
  intro E hsep a
  apply finitePhaseSum_strong_bound E hp hq0 hs hqs _ a
  intro S hSE b hb
  exact hB S (fun z hz w hw hzw ↦ hsep z (hSE hz) w (hSE hw) hzw) b hb

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem lattice_bound_lower_output {n : ℕ} {p q : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p)) *
        ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  have hp : 0 < p := hq.trans_le hqp
  have hm : AEStronglyMeasurable (latticePhaseSum E a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    rw [← finitePhaseSum_integerVector]
    exact (continuous_finitePhaseSum _ _).aestronglyMeasurable
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqp) hm
  have H' : eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p) := by
    simpa only [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le] using H
  calc
    _ ≤ _ := H'
    _ ≤ (C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q))) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p) := by gcongr; exact hbound E a
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

noncomputable local instance periodicKernelCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicKernelCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicKernelCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem lintegral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∫⁻ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.lintegral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (Fin n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : Fin n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  all_goals try with_reducible_and_instances rfl
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem volume_unitCell (n : ℕ) : volume (OAI.Analysis.Fourier.WavePackets.unitCell n) = 1 := by
  have H := OAI.Analysis.Fourier.WavePackets.lintegral_torus_eq_unitCell (n := n) (fun _ ↦ (1 : ℝ≥0∞))
  simpa only [lintegral_one, Measure.restrict_apply_univ, measure_univ] using H.symm

instance unitCell_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Space n)).restrict (OAI.Analysis.Fourier.WavePackets.unitCell n)) := by
  constructor
  rw [Measure.restrict_apply_univ, volume_unitCell]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Averaging against a probability measure contracts every finite
Lp norm. This form allows infinite norms and imposes no prior membership
assumption on the averaged function. -/
theorem eLpNorm_average_rpow_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℂ} (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, F (x, y) ∂ν) (ENNReal.ofReal p) μ ^ p ≤
      ∫⁻ y, eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p) μ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have hm : AEStronglyMeasurable (fun x ↦ ∫ y, F (x, y) ∂ν) μ :=
    hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp0 hm]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ^ p ∂ν ∂μ := by
      apply lintegral_mono
      intro x
      have hx : Measurable (fun y ↦ F (x, y)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      have H := OAI.Analysis.Fourier.WavePackets.lintegral_rpow_le_mass_mul
        (ν := ν) hx.enorm hp
      have HH := ENNReal.rpow_le_rpow
        (enorm_integral_le_lintegral_enorm (μ := ν) (fun y ↦ F (x, y))) hp0.le
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using HH.trans H
    _ = ∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ ^ p ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const p).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      exact (OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp0
        (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def latticeAverage {n : ℕ} (E : Finset (Fin n → ℤ)) (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n, Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) *
    latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) ξ

theorem measurable_latticeAverage_integrand {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Measurable f) :
    Measurable (fun z : Space n × Space n ↦
      Complex.exp (-Complex.I * ((inner ℝ z.2 z.1 : ℝ) : ℂ)) *
        latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + z.2)) z.1) := by
  unfold latticePhaseSum
  fun_prop

theorem measurable_latticeAverage {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Measurable f) : Measurable (latticeAverage E f) :=
  (measurable_latticeAverage_integrand E hf).stronglyMeasurable.integral_prod_right'.measurable

theorem eLpNorm_latticeAverage_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) {f : Space n → ℂ} (hf : Measurable f) :
    eLpNorm (latticeAverage E f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  let F : Space n × Space n → ℂ := fun z ↦
    Complex.exp (-Complex.I * ((inner ℝ z.2 z.1 : ℝ) : ℂ)) *
      latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + z.2)) z.1
  have hFm : Measurable F := measurable_latticeAverage_integrand E hf
  have Havg := eLpNorm_average_rpow_le (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (volume.restrict (OAI.Analysis.Fourier.WavePackets.unitCell n)) hFm hq
  have Hslice (y : Space n) :
      eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q ≤
      C ^ q * ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := by
    have he : eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
        eLpNorm (latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)))
          (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
      apply eLpNorm_congr_norm_ae
      filter_upwards [] with ξ
      simp [F, Complex.norm_exp]
    rw [he]
    have H := ENNReal.rpow_le_rpow (hbound E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y))) hq0.le
    have hs0 : 0 ≤ ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ ^ q := by positivity
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ← Real.rpow_mul hs0, one_div_mul_cancel hq0.ne', Real.rpow_one] at H
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at H
    have heq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ q) = ‖z‖ₑ ^ q := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hq0.le, ofReal_norm]
    simpa only [heq] using H
  have Hmass : (∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q) ≤ ∫⁻ x, ‖f x‖ₑ ^ q := by
    rw [MeasureTheory.lintegral_finsetSum _ (fun k _ ↦ by fun_prop)]
    rw [OAI.Analysis.Fourier.WavePackets.lintegral_eq_tsum_unitCell (fun x ↦ ‖f x‖ₑ ^ q)]
    exact ENNReal.sum_le_tsum E
  have Hpow : eLpNorm (latticeAverage E f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q ≤
      C ^ q * eLpNorm f (ENNReal.ofReal q) volume ^ q := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq0 hf.aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q := Havg
      _ ≤ ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n, C ^ q *
          ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := lintegral_mono Hslice
      _ = C ^ q * ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := by
        apply lintegral_const_mul''
        fun_prop
      _ ≤ _ := mul_le_mul le_rfl Hmass zero_le zero_le
  have H := ENNReal.rpow_le_rpow Hpow (one_div_nonneg.mpr hq0.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] using H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem summable_unitCell_integrals {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Summable (fun k : Fin n → ℤ ↦ ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) := by
  have H : (∑' k : Fin n → ℤ, ‖∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ) ≤ ∫⁻ x, ‖f x‖ₑ := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ := by
        exact ENNReal.tsum_le_tsum (fun k ↦ enorm_integral_le_lintegral_enorm _)
      _ = _ := (OAI.Analysis.Fourier.WavePackets.lintegral_eq_tsum_unitCell (fun x ↦ ‖f x‖ₑ)).symm
  exact (tsum_enorm_ne_top_iff_summable_norm.mp
    (ne_of_lt (H.trans_lt hf.hasFiniteIntegral))).of_norm

theorem hasSum_unitCell_integrals {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    HasSum (fun k : Fin n → ℤ ↦ ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) (∫ x, f x) := by
  rw [OAI.Analysis.Fourier.WavePackets.integral_eq_tsum_unitCell hf]
  exact (summable_unitCell_integrals hf).hasSum

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open Filter
open scoped BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def latticeBox (n N : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ ↦ -(N : ℤ)) (fun _ ↦ (N : ℤ))

theorem latticeBox_monotone (n : ℕ) : Monotone (latticeBox n) := by
  intro M N hMN k hk
  have hMN' : (M : ℤ) ≤ N := by exact_mod_cast hMN
  simp only [latticeBox, Finset.mem_Icc] at hk ⊢
  exact ⟨fun i ↦ (neg_le_neg hMN').trans (hk.1 i), fun i ↦ (hk.2 i).trans hMN'⟩

theorem exists_mem_latticeBox {n : ℕ} (k : Fin n → ℤ) : ∃ N, k ∈ latticeBox n N := by
  classical
  let N := Finset.univ.sup (fun i : Fin n ↦ (k i).natAbs)
  have hi (i : Fin n) : |k i| ≤ (N : ℤ) := by
    have H : (k i).natAbs ≤ N := Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast H
  refine ⟨N, ?_⟩
  simp only [latticeBox, Finset.mem_Icc]
  exact ⟨fun i ↦ (abs_le.mp (hi i)).1, fun i ↦ (abs_le.mp (hi i)).2⟩

theorem tendsto_latticeBox (n : ℕ) : Tendsto (latticeBox n) atTop atTop :=
  (latticeBox_monotone n).tendsto_atTop_finset exists_mem_latticeBox

theorem tendsto_unitCell_integral_boxes {n : ℕ} {f : Space n → ℂ} (hf : MeasureTheory.Integrable f) :
    Tendsto (fun N ↦ ∑ k ∈ latticeBox n N,
      ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n, f (OAI.Analysis.Fourier.WavePackets.integerVector k + y))
      atTop (𝓝 (∫ x, f x)) :=
  (hasSum_unitCell_integrals hf).comp (tendsto_latticeBox n)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem latticeAverage_eq_sum_cell_integrals {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Integrable f) (ξ : Space n) :
    latticeAverage E f ξ = ∑ k ∈ E, ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k + y) ξ : ℝ) : ℂ)) *
        f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) := by
  unfold latticeAverage latticePhaseSum
  simp_rw [Finset.mul_sum]
  have he (k : Fin n → ℤ) (y : Space n) :
      Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) *
        (f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) *
          Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k) ξ : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k + y) ξ : ℝ) : ℂ)) *
        f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) := by
    simp only [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp_rw [he]
  apply integral_finsetSum
  intro k hk
  exact ((measurePreserving_add_left volume (OAI.Analysis.Fourier.WavePackets.integerVector k)).integrable_comp_of_integrable
    (angularFourier_integrand_integrable hf ξ)).integrableOn

theorem tendsto_latticeAverage {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (ξ : Space n) :
    Tendsto (fun N ↦ latticeAverage (latticeBox n N) f ξ)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)) := by
  have H := tendsto_unitCell_integral_boxes (angularFourier_integrand_integrable hf ξ)
  simpa only [← latticeAverage_eq_sum_cell_integrals _ hf ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier] using H

/-- A uniform lattice restriction bound gives the genuine Euclidean
restriction bound, by probability-cell averaging and an absolutely
convergent tiling limit. -/
theorem restriction_of_lattice_bound_measurable {n : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (fun N ↦ (measurable_latticeAverage (latticeBox n N) hfm).aestronglyMeasurable)
    (continuous_angularFourier hfi).aestronglyMeasurable
    (tendsto_latticeAverage hfi) (by linarith)
  intro N
  exact eLpNorm_latticeAverage_le hq hbound _ hfm

theorem restriction_of_lattice_bound {n : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    {f : Space n → ℂ} (hfi : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  let g := hfi.aestronglyMeasurable.mk f
  have heq : f =ᵐ[volume] g := hfi.aestronglyMeasurable.ae_eq_mk
  have H := restriction_of_lattice_bound_measurable hq hbound
    hfi.aestronglyMeasurable.measurable_mk (hfi.congr heq)
  have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f = OAI.Analysis.Fourier.LocalSmoothing.angularFourier g := funext (angularFourier_congr_ae heq)
  rwa [← hF, ← eLpNorm_congr_ae heq] at H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- Full Euclidean epsilon removal from the sparse-ball estimate.
The conclusion is an actual Fourier restriction estimate for every
integrable input, without support restrictions or residual losses. -/
theorem sparse_bound_implies_restriction {n : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q < p) {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal p) α D C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space n → ℂ, Integrable f →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hCt, hC⟩ := sparse_bound_implies_lattice_bound hq hqp hD hSparse
  have hexp : 0 ≤ 1 / q - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqp.le)
  refine ⟨C * (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p), ?_, ?_⟩
  · exact ENNReal.mul_ne_top hCt
      (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _))
  · intro f hf
    exact restriction_of_lattice_bound hq
      (lattice_bound_lower_output hq0 hqp.le hC) hf

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem localSmoothing_sparseFourierBound (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal (restrictionInputExponent n)) ε (16 * n) C := by
  classical
  obtain ⟨C, hC, HC⟩ := localSmoothing_sparse_restriction_indexed hls hn hε
  refine ⟨C, hC, ?_⟩
  intro R hR T hsep f hfm hfi hfs
  let e : Fin T.card ≃ ↥T := T.equivFin.symm
  let z : Fin T.card → Space n := fun i ↦ (e i).val
  refine HC T.card R hR z ?_ f hfm hfi ?_
  · intro i j hij
    apply hsep (z i) (e i).property (z j) (e j).property
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · intro x hx
    apply hfs x
    intro y hy
    have H := hx (T.equivFin ⟨y, hy⟩)
    simpa only [z, e, Equiv.symm_apply_apply] using H

/-- Euclidean local smoothing gives global diagonal restriction below the
critical input exponent, with no spatial support assumption and no loss. -/
theorem localSmoothing_global_restriction (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 ≤ q) (hqc : q < restrictionInputExponent n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space n → ℂ, Integrable f →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  exact sparse_bound_implies_restriction hq hqc (by omega : 0 < 16 * n)
    (fun ε hε ↦ localSmoothing_sparseFourierBound hls hn hε)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- A bounded measurable function is in `Lp` if its pairings against
`L1 ∩ Lp'` obey the dual norm estimate. No a priori global `Lp` hypothesis
is imposed on the function being estimated. -/
theorem eLpNorm_le_of_integrable_pairing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {A : ℝ≥0∞}
    (hbound : ∀ g : Space n → ℂ, Integrable g →
      MemLp g (ENNReal.ofReal (p / (p - 1))) volume →
      ‖∫ x, g x * f x‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ A := by
  classical
  let u (j : ℕ) : Space n → ℂ := (Metric.ball 0 (j : ℝ)).indicator f
  have hu (j : ℕ) : AEStronglyMeasurable (u j) volume :=
    hf.indicator measurableSet_ball
  have hum (j : ℕ) : MemLp (u j) (ENNReal.ofReal p) volume := by
    have htop := memLp_top_of_bound (hu j) M (Eventually.of_forall (fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ)
      · simpa [u, hx] using hM x
      · have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
        simpa [u, hx] using hM0))
    exact htop.mono_exponent_of_measure_support_ne_top
      (s := Metric.ball 0 (j : ℝ)) (fun x hx ↦ by simp [u, hx])
      (measure_ball_lt_top.ne) le_top
  have hub (j : ℕ) : eLpNorm (u j) (ENNReal.ofReal p) volume ≤ A := by
    apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_integral_mul_bound volume hp (hum j)
    intro g hg
    let v : Space n → ℂ := (Metric.ball 0 (j : ℝ)).indicator g
    have hv : MemLp v (ENNReal.ofReal (p / (p - 1))) volume :=
      hg.indicator measurableSet_ball
    have hv1 : Integrable v := by
      apply memLp_one_iff_integrable.mp
      apply hv.mono_exponent_of_measure_support_ne_top
        (s := Metric.ball 0 (j : ℝ)) (fun x hx ↦ by simp [v, hx])
        (measure_ball_lt_top.ne)
      have hq : 1 ≤ p / (p - 1) := by
        apply (le_div_iff₀ (by linarith : 0 < p - 1)).mpr
        linarith
      exact_mod_cast ENNReal.ofReal_le_ofReal hq
    have he : (fun x ↦ g x * u j x) = fun x ↦ v x * f x := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) <;> simp [u, v, hx]
    rw [he]
    exact (hbound v hv1 hv).trans
      (mul_le_mul le_rfl (eLpNorm_indicator_le g) zero_le zero_le)
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise volume hu hf ?_ (by linarith) hub
  intro x
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop J] with j hj
  have hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hJ.trans_le (Nat.cast_le.mpr hj)
  simp [u, hx]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- A global diagonal restriction estimate yields the dual diagonal
extension estimate for every sphere-`Lp` input, not only smooth inputs. -/
theorem sphericalExtension_bound_of_restriction {n : ℕ} {p : ℝ} (hp : 1 < p)
    {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hrestriction : ∀ f : Space n → ℂ, Integrable f →
      MemLp f (ENNReal.ofReal (p / (p - 1))) volume →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume)
    {g : Space n → ℂ} (hg : MemLp g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    MemLp (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hgp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    memLp_one_iff_integrable.mp (hg.mono_exponent hgp)
  have hEg : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension g) volume :=
    (continuous_sphericalExtension hgi).aestronglyMeasurable
  have H : eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ≤
      C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_le_of_integrable_pairing hp hEg (norm_sphericalExtension_le g)
    intro f hfi hfp
    have hfs : Integrable (fun x ↦ star (f x)) := by
      exact memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr hfi).star
    have hfsp : MemLp (fun x ↦ star (f x)) (ENNReal.ofReal (p / (p - 1))) volume := hfp.star
    have hr := hrestriction (fun x ↦ star (f x)) hfs hfsp
    have hrm : MemLp (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)))
        (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
      ⟨(continuous_angularFourier hfs).aestronglyMeasurable,
        hr.trans_lt (ENNReal.mul_lt_top hCt.lt_top hfsp.eLpNorm_lt_top)⟩
    rw [integral_sphericalExtension_pairing hfi hgi]
    have hpq : p.HolderConjugate (p / (p - 1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    calc
      _ ≤ eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          eLpNorm (fun ω ↦ star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω))
            (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
        OAI.Analysis.Fourier.BochnerRiesz.enorm_integral_mul_le_eLpNorm (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg.aestronglyMeasurable
          hrm.star.aestronglyMeasurable hpq
      _ = eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)))
            (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
        rw [show (fun ω ↦ star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω)) =
          star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x))) from rfl, eLpNorm_star]
      _ ≤ eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          (C * eLpNorm (fun x ↦ star (f x)) (ENNReal.ofReal (p / (p - 1))) volume) := by
        exact mul_le_mul le_rfl hr zero_le zero_le
      _ = (C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) *
          eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume := by
        rw [show (fun x ↦ star (f x)) = star f from rfl, eLpNorm_star]
        simp only [mul_left_comm, mul_assoc]
  exact ⟨⟨hEg, H.trans_lt (ENNReal.mul_lt_top hCt.lt_top hg.eLpNorm_lt_top)⟩, H⟩

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem norm_le_threshold_mul_rpow {x t a : ℝ}
    (ht : 0 < t) (htx : t ≤ x) (ha : 1 ≤ a) :
    x ≤ t ^ (1 - a) * x ^ a := by
  have hx : 0 < x := ht.trans_le htx
  have hm := Real.rpow_le_rpow_of_nonpos ht htx (by linarith : 1 - a ≤ 0)
  calc
    x = x ^ (1 - a) * x ^ a := by
      rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx.le _)

theorem rpow_le_threshold_mul_rpow {x t a s : ℝ}
    (hx : 0 ≤ x) (hxt : x ≤ t) (ha : 0 < a) (has : a ≤ s) :
    x ^ s ≤ t ^ (s - a) * x ^ a := by
  by_cases hx0 : x = 0
  · subst x
    rw [Real.zero_rpow (by linarith : s ≠ 0), Real.zero_rpow ha.ne', mul_zero]
  · have hx : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    calc
      x ^ s = x ^ (s - a) * x ^ a := by
        rw [← Real.rpow_add hx, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx.le hxt (sub_nonneg.mpr has)) (Real.rpow_nonneg hx.le _)

theorem lintegral_amplitudeHigh_le_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {t a : ℝ} (ht : 0 < t) (ha : 1 ≤ a) :
    (∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) ≤
      ENNReal.ofReal (t ^ (1 - a)) * ∫⁻ x, ‖f x‖ₑ ^ a ∂μ := by
  rw [← lintegral_const_mul _ (hf.enorm.pow_const a)]
  apply lintegral_mono
  intro x
  by_cases hx : t < ‖f x‖
  · have H := ENNReal.ofReal_le_ofReal (norm_le_threshold_mul_rpow ht hx.le ha)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ a), ofReal_norm] at H
    simpa [amplitudeHigh, hx] using H
  · simp [amplitudeHigh, hx]

theorem lintegral_amplitudeLow_le_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {t a s : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (has : a ≤ s) :
    (∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ s ∂μ) ≤
      ENNReal.ofReal (t ^ (s - a)) * ∫⁻ x, ‖f x‖ₑ ^ a ∂μ := by
  rw [← lintegral_const_mul _ (hf.enorm.pow_const a)]
  apply lintegral_mono
  intro x
  by_cases hx : ‖f x‖ ≤ t
  · have H := ENNReal.ofReal_le_ofReal (rpow_le_threshold_mul_rpow (norm_nonneg (f x)) hx ha has)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ s),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le, ofReal_norm] at H
    simpa [amplitudeLow, hx] using H
  · simp [amplitudeLow, hx, show 0 < s by linarith]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sphericalExtension_add {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ f ω + g ω) x = OAI.Analysis.Fourier.Restriction.sphericalExtension f x + OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, mul_add]
  exact integral_add (spherical_integrand_integrable hf x) (spherical_integrand_integrable hg x)

/-- Normalized weak mixed-range estimate from a single diagonal
extension estimate. Its proof uses a genuine high/low amplitude split,
not an assumed interpolation theorem. -/
theorem sphericalExtension_weak_mixed_parameter {n : ℕ} {a s : ℝ}
    (ha : 1 < a) (has : a ≤ s) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    volume {x | 2 * τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} ≤
      (C ^ s * ENNReal.ofReal (τ ^ (s - a))) / ENNReal.ofReal (τ ^ (1 - a)) ^ s := by
  have hs : 0 < s := by linarith
  have hL : 0 < τ ^ (1 - a) := Real.rpow_pos_of_pos hτ _
  have hhi := integrable_amplitudeHigh hgm hgi τ
  have hlo := integrable_amplitudeLow hgm hgi τ
  have hlowMeas : AEStronglyMeasurable (amplitudeLow g τ) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := hlo.aestronglyMeasurable
  have hlowLp : MemLp (amplitudeLow g τ) (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    MemLp.of_enorm_bound hlowMeas ENNReal.ofReal_ne_top
      (Filter.Eventually.of_forall (enorm_amplitudeLow_le g hτ.le))
  have hhighBound (x : Space n) : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ ≤ τ ^ (1 - a) := by
    have H : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ₑ ≤ ENNReal.ofReal (τ ^ (1 - a)) := by
      calc
        _ ≤ ∫⁻ ω, ‖amplitudeHigh g τ ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := enorm_sphericalExtension_le _ _
        _ ≤ ENNReal.ofReal (τ ^ (1 - a)) * ∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
          lintegral_amplitudeHigh_le_moment (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hgm hτ ha.le
        _ ≤ ENNReal.ofReal (τ ^ (1 - a)) * 1 := by gcongr
        _ = _ := mul_one _
    exact (ENNReal.ofReal_le_ofReal_iff hL.le).mp (by simpa only [ofReal_norm] using H)
  have hlowMoment : (∫⁻ ω, ‖amplitudeLow g τ ω‖ₑ ^ s ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (τ ^ (s - a)) := by
    calc
      _ ≤ ENNReal.ofReal (τ ^ (s - a)) * ∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        lintegral_amplitudeLow_le_moment (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hgm hτ.le (by linarith) has
      _ ≤ ENNReal.ofReal (τ ^ (s - a)) * 1 := by gcongr
      _ = _ := mul_one _
  have hELow : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ)) volume :=
    (continuous_sphericalExtension hlo).aestronglyMeasurable
  have hELowMoment : (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ₑ ^ s) ≤
      C ^ s * ENNReal.ofReal (τ ^ (s - a)) := by
    rw [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hs hELow]
    calc
      _ ≤ (C * eLpNorm (amplitudeLow g τ) (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) ^ s :=
        ENNReal.rpow_le_rpow (hdiag _ hlowLp) hs.le
      _ = C ^ s * ∫⁻ ω, ‖amplitudeLow g τ ω‖ₑ ^ s ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hs hlowMeas]
      _ ≤ _ := mul_le_mul le_rfl hlowMoment zero_le zero_le
  calc
    _ ≤ volume {x | τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖} := by
      apply measure_mono
      intro x hx
      have he := sphericalExtension_add hhi hlo x
      rw [amplitudeHigh_add_low] at he
      have hn : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤
          ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ + ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ := by
        rw [he]
        exact norm_add_le _ _
      have hh := hhighBound x
      change τ ^ (1 - a) < _
      change 2 * τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ at hx
      linarith
    _ ≤ (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ₑ ^ s) /
        ENNReal.ofReal (τ ^ (1 - a)) ^ s :=
      measure_norm_gt_le_moment volume (continuous_sphericalExtension hlo).measurable hs hL
    _ ≤ _ := by gcongr

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

def mixedThreshold (a t : ℝ) : ℝ := t ^ (-1 / (a - 1))

theorem mixedThreshold_pos {a t : ℝ} (ht : 0 < t) : 0 < mixedThreshold a t :=
  Real.rpow_pos_of_pos ht _

theorem mixedThreshold_power {a t : ℝ} (ha : 1 < a) (ht : 0 < t) :
    mixedThreshold a t ^ (1 - a) = t := by
  rw [mixedThreshold, ← Real.rpow_mul ht.le]
  have hne : a - 1 ≠ 0 := by linarith
  have he : (-1 / (a - 1)) * (1 - a) = 1 := by
    field_simp
    ring
  rw [he, Real.rpow_one]

theorem mixedThreshold_ratio {a s t : ℝ} (ha : 1 < a) (hs : 0 ≤ s) (ht : 0 < t) :
    ENNReal.ofReal (mixedThreshold a t ^ (s - a)) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s =
      ENNReal.ofReal (t ^ (-(a * (s - 1) / (a - 1)))) := by
  rw [mixedThreshold_power ha ht, ENNReal.ofReal_rpow_of_nonneg ht.le hs,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht s),
    mixedThreshold, ← Real.rpow_mul ht.le, ← Real.rpow_sub ht]
  congr 2
  have hne : a - 1 ≠ 0 := by linarith
  field_simp
  ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- The power-form weak mixed extension estimate obtained from a diagonal
estimate, with the exact exponent dictated by the spherical restriction range. -/
theorem sphericalExtension_weak_mixed {n : ℕ} {a s : ℝ}
    (ha : 1 < a) (has : a ≤ s) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    volume {x | 2 * t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} ≤
      C ^ s * ENNReal.ofReal (t ^ (-(a * (s - 1) / (a - 1)))) := by
  calc
    _ = volume {x | 2 * mixedThreshold a t ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} := by
      rw [mixedThreshold_power ha ht]
    _ ≤ (C ^ s * ENNReal.ofReal (mixedThreshold a t ^ (s - a))) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s :=
      sphericalExtension_weak_mixed_parameter ha has hdiag hgm hgi hgn
        (mixedThreshold_pos ht)
    _ = C ^ s * (ENNReal.ofReal (mixedThreshold a t ^ (s - a)) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s) := by
      simp only [div_eq_mul_inv, mul_assoc]
    _ = _ := by rw [mixedThreshold_ratio ha (by linarith : 0 ≤ s) ht]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- A weak power bound plus a uniform bound gives every strictly higher
strong moment, on an arbitrary measure space. -/
theorem lintegral_power_le_of_weak_and_bounded
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℝ} (hu : Measurable u) (hun : ∀ x, 0 ≤ u x)
    {L b q : ℝ} (hL : 0 ≤ L) (hub : ∀ x, u x ≤ L)
    (hb : 0 < b) (hqb : q < b) {A : ℝ≥0∞}
    (hweak : ∀ t > 0, μ {x | t < u x} ≤ A * ENNReal.ofReal (t ^ (-q))) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ b ∂μ) ≤
      A * ENNReal.ofReal (b * (L ^ (b - q) / (b - q))) := by
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < u x} *
        ENNReal.ofReal b * ENNReal.ofReal t ^ (b - 1) :=
      OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake μ hu hun hb
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Iio L).indicator
        (fun t ↦ (A * ENNReal.ofReal b) * ENNReal.ofReal t ^ (b - q - 1)) t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases htL : t < L
      · rw [Set.indicator_of_mem (show t ∈ Iio L from htL)]
        calc
          _ ≤ (A * ENNReal.ofReal (t ^ (-q))) * ENNReal.ofReal b * ENNReal.ofReal t ^ (b - 1) := by
            gcongr
            exact hweak t ht
          _ = _ := by
            rw [← ENNReal.ofReal_rpow_of_pos ht]
            have he : ENNReal.ofReal t ^ (-q) * ENNReal.ofReal t ^ (b - 1) =
                ENNReal.ofReal t ^ (b - q - 1) := by
              rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top]
              congr 1
              ring
            calc
              _ = (A * ENNReal.ofReal b) *
                  (ENNReal.ofReal t ^ (-q) * ENNReal.ofReal t ^ (b - 1)) := by ring
              _ = _ := by rw [he]
      · have hempty : {x | t < u x} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hx ↦ htL (hx.trans_le (hub x))
        rw [Set.indicator_of_notMem (show t ∉ Iio L from htL), hempty,
          measure_empty, zero_mul, zero_mul]
    _ = (A * ENNReal.ofReal b) *
        ENNReal.ofReal (L ^ (b - q) / (b - q)) := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have he : Iio L ∩ Ioi (0 : ℝ) = Ioo 0 L := by
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
        tauto
      have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal t ^ (b - q - 1)) := by fun_prop
      rw [he, lintegral_const_mul _ hm,
        OAI.Analysis.Fourier.SquareFunction.lintegral_power_Ioo hL (by linarith : -1 < b - q - 1)]
      simp only [sub_add_cancel]
    _ = _ := by
      rw [mul_assoc, ← ENNReal.ofReal_mul hb.le]

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

/-- A normalized higher moment controls the first moment on a finite measure
space. The elementary threshold-one split avoids any endpoint convention. -/
theorem lintegral_enorm_le_measure_add_one
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {a : ℝ} (ha : 1 ≤ a)
    (hfn : (∫⁻ x, ‖f x‖ₑ ^ a ∂μ) ≤ 1) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ μ univ + 1 := by
  have hhigh : (∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ ∂μ) ≤ 1 := by
    have H := lintegral_amplitudeHigh_le_moment μ hf (by norm_num : (0 : ℝ) < 1) ha
    simpa only [Real.one_rpow, ENNReal.ofReal_one, one_mul] using H.trans (by
      simpa only [Real.one_rpow, ENNReal.ofReal_one, one_mul] using hfn)
  have hlow : (∫⁻ x, ‖amplitudeLow f 1 x‖ₑ ∂μ) ≤ μ univ := by
    calc
      _ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x ↦ by
        simpa only [ENNReal.ofReal_one] using enorm_amplitudeLow_le f (by norm_num : (0 : ℝ) ≤ 1) x
      _ = _ := by simp
  calc
    _ ≤ ∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ + ‖amplitudeLow f 1 x‖ₑ ∂μ :=
      lintegral_mono fun x ↦ by
        conv_lhs => rw [← amplitudeHigh_add_low f 1]
        exact enorm_add_le _ _
    _ = (∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ ∂μ) +
        ∫⁻ x, ‖amplitudeLow f 1 x‖ₑ ∂μ :=
      lintegral_add_left (hf.indicator (measurableSet_lt measurable_const hf.norm)).enorm _
    _ ≤ 1 + μ univ := add_le_add hhigh hlow
    _ = _ := add_comm _ _

theorem norm_sphericalExtension_le_of_normalized_moment
    {n : ℕ} {g : Space n → ℂ} (hg : Measurable g) {a : ℝ} (ha : 1 ≤ a)
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1 := by
  have H := (enorm_sphericalExtension_le g x).trans
    (lintegral_enorm_le_measure_add_one (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg ha hgn)
  have ht : OAI.Analysis.Fourier.Restriction.sphereMeasure n univ + 1 ≠ (⊤ : ℝ≥0∞) := by finiteness
  have Hr := ENNReal.toReal_mono ht H
  simpa [ENNReal.toReal_add (measure_ne_top _ _) (by simp : (1 : ℝ≥0∞) ≠ ⊤)] using Hr

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem eLpNorm_le_of_half_moment_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℂ} (hu : Measurable u) {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (h : (∫⁻ x, ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ) ≤ C) :
    eLpNorm u (ENNReal.ofReal p) μ ≤ 2 * C ^ (1 / p) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (‖u x‖ / 2) ^ p) :=
    (hu.norm.div_const 2).ennreal_ofReal.pow_const p
  have H : eLpNorm u (ENNReal.ofReal p) μ ^ p ≤ (2 : ℝ≥0∞) ^ p * C := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable]
    calc
      _ = ∫⁻ x, (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ := by
        apply lintegral_congr
        intro x
        have hx : ENNReal.ofReal ‖u x‖ = ENNReal.ofReal (2 : ℝ) *
            ENNReal.ofReal (‖u x‖ / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        rw [ofReal_norm, ENNReal.ofReal_ofNat] at hx
        rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ x, ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ :=
        lintegral_const_mul _ hm
      _ ≤ _ := by gcongr
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'

def mixedExtensionConstant (n : ℕ) (a s b : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  2 * (C ^ s * ENNReal.ofReal
    (b * (((OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1) ^ (b - a * (s - 1) / (a - 1)) /
      (b - a * (s - 1) / (a - 1))))) ^ (1 / b)

theorem mixedExtensionConstant_ne_top {n : ℕ} {a s b : ℝ} {C : ℝ≥0∞}
    (hs : 0 ≤ s) (hb : 0 < b) (hC : C ≠ ⊤) :
    mixedExtensionConstant n a s b C ≠ ⊤ := by
  unfold mixedExtensionConstant
  apply ENNReal.mul_ne_top (by norm_num)
  apply ne_of_lt
  apply ENNReal.rpow_lt_top_of_nonneg (le_of_lt (one_div_pos.mpr hb))
  exact ENNReal.mul_ne_top (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hs hC))
    ENNReal.ofReal_ne_top

/-- Every diagonal extension bound gives the strict mixed bounds above its
interpolation line, initially for normalized measurable inputs. -/
theorem sphericalExtension_mixed_normalized {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C := by
  have hEm := (continuous_sphericalExtension hgi).measurable
  have H := lintegral_power_le_of_weak_and_bounded volume
    (hEm.norm.div_const 2) (fun x ↦ div_nonneg (norm_nonneg _) (by norm_num))
    (show 0 ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1 by positivity)
    (fun x ↦ by
      have hx := norm_sphericalExtension_le_of_normalized_moment hgm ha.le hgn x
      have hn := norm_nonneg (OAI.Analysis.Fourier.Restriction.sphericalExtension g x)
      linarith) hb hab (A := C ^ s) (fun t ht ↦ by
      have he : {x | t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ / 2} =
          {x | 2 * t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor <;> intro hx <;> linarith
      rw [he]
      exact sphericalExtension_weak_mixed ha has hdiag hgm hgi hgn ht)
  exact eLpNorm_le_of_half_moment_bound volume hEm hb H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem sphericalExtension_congr_ae {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] g) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension f x = OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  simp only [hω]

theorem sphericalExtension_mixed_of_measurable {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g)
    (hga : MemLp g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C * eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hap : 0 < a := by linarith
  have hpa : (1 : ℝ≥0∞) ≤ ENNReal.ofReal a := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.le
  by_cases hzero : eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
  · have hz := (eLpNorm_eq_zero_iff hgm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hap).ne').mp hzero
    have he : OAI.Analysis.Fourier.Restriction.sphericalExtension g = (fun _ ↦ 0) := by
      funext x
      rw [sphericalExtension_congr_ae hz x]
      simp [OAI.Analysis.Fourier.Restriction.sphericalExtension]
    simp [he, hzero]
  let N := eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
  have hNt : N ≠ ⊤ := hga.eLpNorm_ne_top
  have hNz : N ≠ 0 := hzero
  have hNp : 0 < N.toReal := ENNReal.toReal_pos hNz hNt
  let c : ℂ := (N.toReal : ℂ)⁻¹
  have hNnorm : ‖(N.toReal : ℂ)‖ₑ = N := by
    rw [← ofReal_norm]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp] using
      ENNReal.ofReal_toReal hNt
  have hcnorm : ‖c‖ₑ = N⁻¹ := by
    change ‖(N.toReal : ℂ)⁻¹‖ₑ = N⁻¹
    rw [enorm_inv, hNnorm]
    exact_mod_cast hNp.ne'
  let g' : Space n → ℂ := c • g
  have hgm' : Measurable g' := hgm.const_smul c
  have hgi' : Integrable g' (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := (MemLp.integrable hpa hga).const_mul c
  have hgnorm : eLpNorm g' (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 1 := by
    rw [show g' = c • g from rfl, eLpNorm_const_smul, hcnorm]
    exact ENNReal.inv_mul_cancel hNz hNt
  have hgmoment : (∫⁻ ω, ‖g' ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1 := by
    rw [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hap hgm'.aestronglyMeasurable, hgnorm,
      ENNReal.one_rpow]
  have H := sphericalExtension_mixed_normalized ha has hb hab hdiag hgm' hgi' hgmoment
  have hrestore : g = (N.toReal : ℂ) • g' := by
    funext ω
    change g ω = (N.toReal : ℂ) * ((N.toReal : ℂ)⁻¹ * g ω)
    rw [← mul_assoc, mul_inv_cancel₀ (show (N.toReal : ℂ) ≠ 0 by exact_mod_cast hNp.ne'), one_mul]
  have hErestore : OAI.Analysis.Fourier.Restriction.sphericalExtension g = (N.toReal : ℂ) • OAI.Analysis.Fourier.Restriction.sphericalExtension g' := by
    funext x
    calc
      _ = OAI.Analysis.Fourier.Restriction.sphericalExtension ((N.toReal : ℂ) • g') x := congrArg (fun f ↦ OAI.Analysis.Fourier.Restriction.sphericalExtension f x) hrestore
      _ = _ := sphericalExtension_const_mul (N.toReal : ℂ) g' x
  rw [hErestore, eLpNorm_const_smul, hNnorm]
  calc
    _ ≤ N * mixedExtensionConstant n a s b C := by gcongr
    _ = _ := mul_comm _ _

/-- A diagonal spherical extension estimate implies the strict mixed estimate
above its interpolation line, for every input in the actual `Lᵃ` space. -/
theorem sphericalExtension_mixed {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hga : MemLp g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C * eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  let g' := hga.aestronglyMeasurable.mk g
  have heq : g =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] g' := hga.aestronglyMeasurable.ae_eq_mk
  have hgm' : Measurable g' := hga.aestronglyMeasurable.measurable_mk
  have hga' : MemLp g' (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    exact hga.ae_eq heq
  have H := sphericalExtension_mixed_of_measurable ha has hb hab hdiag hgm' hga'
  have hE : OAI.Analysis.Fourier.Restriction.sphericalExtension g = OAI.Analysis.Fourier.Restriction.sphericalExtension g' := funext (sphericalExtension_congr_ae heq)
  rwa [← hE, ← eLpNorm_congr_ae heq] at H

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem one_lt_toReal_of_one_lt {a : ℝ≥0∞} (ha : 1 < a) (hat : a ≠ ⊤) :
    1 < a.toReal := by
  have H := (ENNReal.toReal_lt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤) hat).mpr ha
  simpa only [ENNReal.toReal_one] using H

theorem conjugateExponent_pos {a : ℝ≥0∞} (ha : 1 < a) :
    0 < OAI.Analysis.Fourier.Restriction.conjugateExponent a := by
  by_cases hat : a = ⊤
  · simp [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat]
  · have har := one_lt_toReal_of_one_lt ha hat
    simp only [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat, ↓reduceIte]
    exact div_pos (by linarith) (by linarith)

theorem finiteMeasure_embedding_power_nonneg {a : ℝ≥0∞} {s : ℝ}
    (hs : 0 < s) (hsa : ENNReal.ofReal s ≤ a) :
    0 ≤ 1 / s - 1 / a.toReal := by
  by_cases hat : a = ⊤
  · simp only [hat, ENNReal.toReal_top, div_zero, sub_zero]
    positivity
  · have H := ENNReal.toReal_mono hat hsa
    rw [ENNReal.toReal_ofReal hs.le] at H
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hs H)

/-- An actual diagonal estimate yields every strict mixed estimate above its
line, including the `L∞` input endpoint through finite sphere measure. -/
theorem sphericalExtension_mixed_diagonal {n : ℕ} {a : ℝ≥0∞} {s b : ℝ}
    (ha : 1 < a) (hs : 1 < s) (hsb : s < b)
    (hab : OAI.Analysis.Fourier.Restriction.conjugateExponent a * (s - 1) < b) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Space n → ℂ, MemLp g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
        B * eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hsp : 0 < s := by linarith
  have hbp : 0 < b := by linarith
  by_cases has : a ≤ ENNReal.ofReal s
  · have hat : a ≠ ⊤ := ne_of_lt (has.trans_lt ENNReal.ofReal_lt_top)
    have har := one_lt_toReal_of_one_lt ha hat
    have hars : a.toReal ≤ s := by
      simpa only [ENNReal.toReal_ofReal hsp.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top has
    have hrange : a.toReal * (s - 1) / (a.toReal - 1) < b := by
      simpa only [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat, ↓reduceIte, div_mul_eq_mul_div] using hab
    refine ⟨mixedExtensionConstant n a.toReal s b C,
      mixedExtensionConstant_ne_top hsp.le hbp hC, ?_⟩
    intro g hg
    have H := sphericalExtension_mixed har hars hbp hrange hdiag
      (g := g) (by simpa only [ENNReal.ofReal_toReal hat] using hg)
    simpa only [ENNReal.ofReal_toReal hat] using H
  · have hsa : ENNReal.ofReal s ≤ a := le_of_lt (lt_of_not_ge has)
    let M := (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ) ^ (1 / s - 1 / a.toReal)
    have hMt : M ≠ ⊤ := ne_of_lt (ENNReal.rpow_lt_top_of_nonneg
      (finiteMeasure_embedding_power_nonneg hsp hsa) (measure_ne_top _ _))
    refine ⟨mixedExtensionConstant n s s b C * M,
      ENNReal.mul_ne_top (mixedExtensionConstant_ne_top hsp.le hbp hC) hMt, ?_⟩
    intro g hg
    have hrange : s * (s - 1) / (s - 1) < b := by
      rwa [mul_div_cancel_right₀ _ (by linarith : s - 1 ≠ 0)]
    have H := sphericalExtension_mixed hs le_rfl hbp hrange hdiag (hg.mono_exponent hsa)
    have Hembed : eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * M := by
      simpa only [ENNReal.toReal_ofReal hsp.le] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsa hg.aestronglyMeasurable
    calc
      _ ≤ mixedExtensionConstant n s s b C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := H
      _ ≤ mixedExtensionConstant n s s b C * (eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * M) := by gcongr
      _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem exists_strict_diagonal_exponent {c q b : ℝ}
    (hq : 0 < q) (hcb : c < b) (hline : (c - 1) * q < b) :
    ∃ s : ℝ, c < s ∧ s < b ∧ q * (s - 1) < b := by
  have hc : c < min b (1 + b / q) := by
    apply lt_min hcb
    have H := (lt_div_iff₀ hq).mpr hline
    linarith
  obtain ⟨s, hcs, hs⟩ := exists_between hc
  refine ⟨s, hcs, hs.trans_le (min_le_left _ _), ?_⟩
  have H : s - 1 < b / q := by
    have H' := hs.trans_le (min_le_right _ _)
    linarith
  simpa only [mul_comm] using (lt_div_iff₀ hq).mp H

theorem criticalExponent_sub_one {n : ℕ} (hn : 2 ≤ n) :
    OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n - 1 = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  field_simp
  ring

/-- Diagonal extension estimates arbitrarily close to the critical exponent
give every conjectured strict mixed spherical restriction estimate. -/
theorem sphericalRestriction_of_diagonal
    (hdiag : ∀ n : ℕ, 2 ≤ n → ∀ s : ℝ, OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < s →
      ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ,
        MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
        eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture := by
  intro n hn a ha b hb hab
  obtain ⟨s, hs, hsb, has⟩ := exists_strict_diagonal_exponent
    (conjugateExponent_pos ha) hb (by rwa [criticalExponent_sub_one hn])
  have hs1 : 1 < s := by
    have H := (OAI.MeasureTheory.Kakeya.criticalExponent_gt_two hn).trans hs
    linarith
  obtain ⟨C, hC, hCs⟩ := hdiag n hn s hs
  obtain ⟨B, hBt, hB⟩ := sphericalExtension_mixed_diagonal ha hs1 hsb has
    ENNReal.ofReal_ne_top hCs
  refine ⟨B.toReal + 1, by positivity, ?_⟩
  intro g hg
  have H := hB g hg
  have hbound : B ≤ ENNReal.ofReal (B.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hBt]
    exact ENNReal.ofReal_le_ofReal (by simp)
  constructor
  · exact ⟨(continuous_sphericalExtension (hg.integrable ha.le)).aestronglyMeasurable,
      H.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hBt) hg.eLpNorm_lt_top)⟩
  · exact H.trans (by gcongr)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem restriction_dual_exponent {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < s) :
    1 < s ∧ 1 ≤ s / (s - 1) ∧ s / (s - 1) < restrictionInputExponent n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 < s := by have := (OAI.MeasureTheory.Kakeya.criticalExponent_gt_two hn).trans hs; linarith
  refine ⟨hs1, ?_, ?_⟩
  · apply (le_div_iff₀ (by linarith : 0 < s - 1)).mpr
    linarith
  · unfold restrictionInputExponent
    apply (div_lt_div_iff₀ (by linarith : 0 < s - 1) (by linarith : 0 < (n : ℝ) + 1)).mpr
    have H : 2 * (n : ℝ) < s * ((n : ℝ) - 1) := by
      apply (div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mp
      exact hs
    nlinarith

/-- The Euclidean wave local-smoothing conjecture implies all conjectured
strict spherical restriction estimates, including mixed input/output
exponents and essentially bounded sphere data. -/
theorem localSmoothing_sphericalRestrictionConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture := by
  apply sphericalRestriction_of_diagonal
  intro n hn s hs
  obtain ⟨hs1, hq1, hqc⟩ := restriction_dual_exponent hn hs
  obtain ⟨C, hC, HC⟩ := localSmoothing_global_restriction hls hn hq1 hqc
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  intro g hg
  have H := (sphericalExtension_bound_of_restriction hs1 hC (fun f hf _ ↦ HC f hf) hg).2
  apply H.trans
  apply mul_le_mul' _ le_rfl
  calc
    C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
    _ ≤ ENNReal.ofReal (C.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace OAI.Analysis.Fourier.LocalSmoothing.Comparator

open OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications

theorem spherical_restriction_oai :
    ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ,
      2 * (n : ℝ) / (n - 1) < b →
      ((n : ℝ) + 1) / ((n : ℝ) - 1) * conjugateExponent a < b →
      ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ, MemLp g a (sphereMeasure n) →
        MemLp (sphericalExtension g) (ENNReal.ofReal b) ∧
        eLpNorm (sphericalExtension g) (ENNReal.ofReal b) volume ≤
          ENNReal.ofReal C * eLpNorm g a (sphereMeasure n) := by
  have hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing :=
    fun n hn p ε hp h =>
      OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing n hn p ε hp h
  intro n hn a ha b hb hab
  exact OAI.Analysis.Fourier.Restriction.localSmoothing_sphericalRestrictionConjecture hls n hn a ha b hb hab

end OAI.Analysis.Fourier.LocalSmoothing.Comparator
end
end

theorem solution : type_of% @OAI.Analysis.Fourier.LocalSmoothing.Comparator.spherical_restriction_oai := @OAI.Analysis.Fourier.LocalSmoothing.Comparator.spherical_restriction_oai
