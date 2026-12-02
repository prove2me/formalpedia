-- Prove2me | solution 1 for OAI.Analysis.Fourier.LocalSmoothing.Comparator.stein_square
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:18:15.906905+00:00
-- url     : https://prove2.me/submissions/b57ce88b-b1a4-4d4a-8602-a3d6924d8351

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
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
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Theorems.hex_45.hex_3c.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_euclidean_local_smoothing

open scoped ContDiff in
/-- Backport (Mathlib d13f23b), with Mathlib's own proof: the iterated derivatives up to order `m` of a
smooth compactly supported function are uniformly bounded (Falconer all dimensions, oaiq-088: 3 modules;
OAIHecke carried its own copy). -/
theorem _root_.HasCompactSupport.exists_bound_iteratedFDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  grw [hA i y, ← le_max_right]
  exact Finset.le_sup' A (by grind)

namespace OAI
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
end OAI

universe u v

section
section
/-!
Scalar identities underlying Section `stein_square.tex`.
The integral below is the exact constant occurring after spatial Plancherel
and the change of variables `u = |ξ|²/r²` in the `p = 2` argument.
-/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory intervalIntegral

/-- The beta integral needed for Stein's square function. -/
theorem beta_integral {a : ℝ} (ha : -1 < a) :
    (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ a) =
      1 / ((a + 1) * (a + 2)) := by
  have hs : (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ a) =
      ∫ u : ℝ in (0 : ℝ)..1, (1 - u) * u ^ a := by
    simpa only [sub_zero, sub_self, sub_sub_cancel] using
      (integral_comp_sub_left (fun u : ℝ => u * (1 - u) ^ a) 1
        (a := (0 : ℝ)) (b := 1)).symm
  rw [hs]
  have he : (∫ u : ℝ in (0 : ℝ)..1, (1 - u) * u ^ a) =
      ∫ u : ℝ in (0 : ℝ)..1, (u ^ a - u ^ (a + 1)) := by
    apply integral_congr_Ioo_of_le zero_le_one
    intro u hu
    dsimp
    rw [Real.rpow_add_one (ne_of_gt hu.1)]
    ring
  rw [he, integral_sub (intervalIntegrable_rpow' ha)
    (intervalIntegrable_rpow' (by linarith : -1 < a + 1)),
    integral_rpow (Or.inl ha),
    integral_rpow (Or.inl (by linarith : -1 < a + 1))]
  have h1 : a + 1 ≠ 0 := by linarith
  have h2 : a + 1 + 1 ≠ 0 := by linarith
  simp only [Real.one_rpow, Real.zero_rpow h1, Real.zero_rpow h2, sub_zero]
  have h3 : a + 2 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ; ring

/-- Exact square of the `L²` operator constant in the source. -/
theorem square_function_constant {α : ℝ} (hα : 1 / 2 < α) :
    2 * α ^ 2 * (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ (2 * α - 2)) =
      α / (2 * α - 1) := by
  rw [beta_integral (by linarith : -1 < 2 * α - 2)]
  have h1 : 2 * α - 1 ≠ 0 := by linarith
  have h2 : 2 * α - 2 + 1 ≠ 0 := by linarith
  have h3 : 2 * α - 2 + 2 ≠ 0 := by linarith
  rw [mul_one_div]
  apply (div_eq_div_iff (mul_ne_zero h2 h3) h1).2
  ring

/-- Exponential shell decay absorbs any real power of the dyadic index. -/
theorem summable_shell_weights {d : ℝ} (hd : 0 < d) (A : ℝ) :
    Summable (fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ) * d) * (1 + (j : ℝ)) ^ A) := by
  obtain ⟨k, hk⟩ := exists_nat_gt A
  let r : ℝ := 2 ^ (-d)
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hrpos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbase : Summable (fun j : ℕ => (j : ℝ) ^ k * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one k (r := r) hr
  have hsum : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ k * r ^ (j + 1)) :=
    (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ k * r ^ j) 1).2 hbase
  have hmajor : Summable (fun j : ℕ => (1 + (j : ℝ)) ^ k * r ^ j) := by
    convert hsum.mul_right r⁻¹ using 1
    all_goals try with_reducible_and_instances rfl
    ext j
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ; ring
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ hmajor
  intro j
  have he : (2 : ℝ) ^ (-(j : ℝ) * d) = r ^ j := by
    rw [show -(j : ℝ) * d = (-d) * (j : ℝ) by ring]
    exact Real.rpow_mul_natCast (by norm_num) (-d) j
  rw [he, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt hrpos) j)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le
    (by have := Nat.cast_nonneg (α := ℝ) j; linarith) hk.le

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

lemma radius_substitution_image {ρ : ℝ} (hρ : 0 < ρ) :
    (fun r : ℝ => ρ ^ 2 / r ^ 2) '' Ioi ρ = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    change ρ < r at hr
    have hrpos : 0 < r := hρ.trans hr
    refine ⟨div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hrpos), ?_⟩
    apply (div_lt_one (sq_pos_of_pos hrpos)).2
    nlinarith
  · intro hu
    have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu.1
    have hs1 : Real.sqrt u < 1 := by
      nlinarith [Real.sq_sqrt hu.1.le, hu.2]
    refine ⟨ρ / Real.sqrt u, ?_, ?_⟩
    · apply (lt_div_iff₀ hs).2
      nlinarith
    · dsimp
      rw [div_pow]
      field_simp
      nlinarith [Real.sq_sqrt hu.1.le]

lemma radius_substitution_injective {ρ : ℝ} (hρ : 0 < ρ) :
    InjOn (fun r : ℝ => ρ ^ 2 / r ^ 2) (Ioi ρ) := by
  intro r hr s hs heq
  have hrpos : 0 < r := hρ.trans hr
  have hspos : 0 < s := hρ.trans hs
  have hsq : r ^ 2 = s ^ 2 := by
    have hcross := (div_eq_div_iff (ne_of_gt (sq_pos_of_pos hrpos))
      (ne_of_gt (sq_pos_of_pos hspos))).1 heq
    nlinarith [sq_pos_of_pos hρ]
  nlinarith

lemma hasDerivAt_radius_substitution {ρ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => ρ ^ 2 / s ^ 2) (-2 * ρ ^ 2 / r ^ 3) r := by
  convert (hasDerivAt_const r (ρ ^ 2)).div (hasDerivAt_pow 2 r)
    (pow_ne_zero 2 hr) using 1
  all_goals try with_reducible_and_instances rfl
  field_simp
  ; ring

/-- The radial Plancherel integral is independent of the nonzero frequency. -/
theorem radius_integral {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 / 2 < α) :
    (∫ r in Ioi ρ,
      (2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ 2 / r) =
      α / (2 * α - 1) := by
  let g : ℝ → ℝ := fun u => 2 * α ^ 2 * (u * (1 - u) ^ (2 * α - 2))
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r (hr : r ∈ Ioi ρ) =>
      (hasDerivAt_radius_substitution (ne_of_gt (hρ.trans hr))).hasDerivWithinAt)
    (radius_substitution_injective hρ) g
  rw [radius_substitution_image hρ] at hchange
  have hscalar : (∫ u in Ioo 0 1, g u) = α / (2 * α - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [g]
    rw [intervalIntegral.integral_const_mul]
    exact square_function_constant hα
  rw [← hscalar, hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change ρ < r at hr
  have hrpos : 0 < r := hρ.trans hr
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hb : 0 < 1 - ρ ^ 2 / r ^ 2 := by
    have : ρ ^ 2 / r ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hrpos)).2 (by nlinarith)
    linarith
  have hp : ((1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ (2 : ℕ) =
      (1 - ρ ^ 2 / r ^ 2) ^ (2 * α - 2) := by
    rw [← Real.rpow_mul_natCast hb.le]
    congr 1
    ring
  have hneg : -2 * ρ ^ 2 / r ^ 3 < 0 := div_neg_of_neg_of_pos
    (by nlinarith [sq_pos_of_pos hρ]) (pow_pos hrpos 3)
  simp only [g, smul_eq_mul, abs_of_neg hneg]
  rw [mul_pow, hp]
  field_simp


/- The value on and outside the sphere is set to zero, as in the source's
   differentiated multiplier. The boundary value is irrelevant to integration. -/
noncomputable def radiusMultiplier (α ρ r : ℝ) : ℝ :=
  if ρ < r then 2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)
  else 0

theorem measurable_radiusMultiplier (α : ℝ) :
    Measurable (fun x : ℝ × ℝ => radiusMultiplier α x.1 x.2) := by
  unfold radiusMultiplier
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
  · fun_prop
  · exact measurable_const

theorem radius_lintegral {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 / 2 < α) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal ((radiusMultiplier α ρ r) ^ 2 / r)) =
      ENNReal.ofReal (α / (2 * α - 1)) := by
  let f : ℝ → ℝ := fun r =>
    (2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ 2 / r
  have hi : IntegrableOn f (Ioi ρ) := by
    apply Integrable.of_integral_ne_zero
    rw [show (∫ r in Ioi ρ, f r) = α / (2 * α - 1) from radius_integral hρ hα]
    exact ne_of_gt (div_pos (by linarith) (by linarith))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi ρ)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sq_nonneg _) (le_of_lt (hρ.trans hr))
  have he : (fun r => ENNReal.ofReal ((radiusMultiplier α ρ r) ^ 2 / r)) =
      (Ioi ρ).indicator (fun r => ENNReal.ofReal (f r)) := by
    ext r
    by_cases hr : ρ < r
    · simp [radiusMultiplier, hr, f]
    · simp [radiusMultiplier, hr]
  rw [he, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hρ.le)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, radius_integral hρ hα]

/-- Tonelli's theorem integrates the scalar identity against any spectral energy density. -/
theorem spectral_energy_identity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {α : ℝ} (hα : 1 / 2 < α)
    (R : X → ℝ) (hR : Measurable R) (hpos : ∀ᵐ x ∂μ, 0 < R x)
    (F : X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Ioi 0, ∫⁻ x,
      ENNReal.ofReal ((radiusMultiplier α (R x) r) ^ 2 / r) * F x ∂μ) =
      ENNReal.ofReal (α / (2 * α - 1)) * ∫⁻ x, F x ∂μ := by
  have hm : Measurable (fun z : ℝ × X => radiusMultiplier α (R z.2) z.1) :=
    (measurable_radiusMultiplier α).comp ((hR.comp measurable_snd).prodMk measurable_fst)
  have he : Measurable (fun z : ℝ × X =>
      ENNReal.ofReal ((radiusMultiplier α (R z.2) z.1) ^ 2 / z.1)) := by
    fun_prop
  have hmeas : Measurable (fun z : ℝ × X =>
      ENNReal.ofReal ((radiusMultiplier α (R z.2) z.1) ^ 2 / z.1) * F z.2) :=
    he.mul (hF.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (α / (2 * α - 1)) * F x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with x hx
      have hmx : Measurable (fun r : ℝ => radiusMultiplier α (R x) r) :=
        (measurable_radiusMultiplier α).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const (F x) (by fun_prop), radius_lintegral hx hα]
    _ = _ := lintegral_const_mul _ hF

end OAI.Analysis.Fourier.SquareFunction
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

theorem map_spacetime_dilate {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : Space n × ℝ ↦ (r • z.1, r * z.2)) (volume.prod volume) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) • (volume : Measure (Space n)).prod (volume : Measure ℝ) := by
  change Measure.map (Prod.map (fun x : Space n ↦ r • x) (fun t : ℝ ↦ r • t))
    (volume.prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne',
    Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne']
  simp only [Space, finrank_euclideanSpace_fin, Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr (pow_pos hr n)), abs_of_pos (inv_pos.mpr hr)]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le n))]
  congr 1
  rw [pow_succ, mul_inv_rev]
  ring_nf

theorem eLpNorm_spacetime_dilate_univ {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F)
    (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun z : Space n × ℝ ↦ F (r • z.1, r * z.2)) p (volume.prod volume) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p.toReal) *
        eLpNorm F p (volume.prod volume) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))
      (volume.prod volume) := (by fun_prop : Measurable
        (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))).aemeasurable
  have H := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_spacetime_dilate hr, eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at H
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using H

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

private theorem weighted_symbol_energy (m r : ℝ) (z : ℂ) (hr : 0 < r) :
    ENNReal.ofReal (m ^ 2 / r) * ENNReal.ofReal (‖z‖ ^ 2) =
      ENNReal.ofReal (‖(m : ℂ) * z‖ ^ 2 / r) := by
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg m) hr.le)]
  congr 1
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem measurable_fourier_energy {n : ℕ} (α : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    Measurable (fun z : ℝ × Space n =>
      ENNReal.ofReal ((radiusMultiplier α ‖z.2‖ z.1) ^ 2 / z.1) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) z.2‖ ^ 2)) := by
  have hm : Measurable (fun z : ℝ × Space n => radiusMultiplier α ‖z.2‖ z.1) :=
    (measurable_radiusMultiplier α).comp ((continuous_norm.measurable.comp measurable_snd).prodMk
      measurable_fst)
  have hg := (Lp.stronglyMeasurable ((Lp.fourierTransformₗᵢ (Space n) ℂ) f)).measurable
  fun_prop

theorem measurable_radius_symbol {n : ℕ} (α r : ℝ) :
    Measurable (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ)) := by
  have hm : Measurable (fun ξ : Space n => radiusMultiplier α ‖ξ‖ r) :=
    (measurable_radiusMultiplier α).comp
    (continuous_norm.measurable.prodMk (measurable_const (a := r)))
  exact Complex.measurable_ofReal.comp hm

/-- Plancherel and Tonelli compute the entire radius-frequency energy. -/
theorem fourier_spectral_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    (∫⁻ r in Ioi 0, ∫⁻ ξ : Space n,
      ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2)) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f‖ ^ 2) := by
  let g := (Lp.fourierTransformₗᵢ (Space n) ℂ) f
  have hpos : ∀ᵐ ξ : Space n ∂volume, 0 < ‖ξ‖ := by
    simp only [norm_pos_iff, ae_iff, not_not]
    exact measure_singleton (0 : Space n)
  have hF : Measurable (fun ξ : Space n => ENNReal.ofReal (‖g ξ‖ ^ 2)) := by
    have hg := (Lp.stronglyMeasurable g).measurable
    fun_prop
  rw [spectral_energy_identity volume hα (fun ξ : Space n => ‖ξ‖)
    continuous_norm.measurable hpos (fun ξ => ENNReal.ofReal (‖g ξ‖ ^ 2)) hF]
  have hi : Integrable (fun ξ => ‖g ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun ξ => sq_nonneg ‖g ξ‖)), ← OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral]
  dsimp [g]
  rw [LinearIsometryEquiv.norm_map,
    ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]

/-- The differentiated multiplier lies in its natural `L²` domain for almost every radius. -/
theorem ae_memLp_radius_symbol {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2 := by
  have hfinite := ae_lt_top (measurable_fourier_energy α f).lintegral_prod_right'
    (μ := volume.restrict (Ioi 0))
    (show (∫⁻ r in Ioi 0, ∫⁻ ξ : Space n,
      ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2)) ≠ ∞ by
      rw [fourier_spectral_energy hα f]
      exact ENNReal.ofReal_ne_top)
  filter_upwards [hfinite, ae_restrict_mem measurableSet_Ioi] with r hfin hr
  change 0 < r at hr
  let g := (Lp.fourierTransformₗᵢ (Space n) ℂ) f
  have hm : AEStronglyMeasurable (fun ξ : Space n =>
      (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) volume :=
    (measurable_radius_symbol α r).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hi : Integrable (fun ξ : Space n =>
      ‖(radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ‖ ^ 2 / r) := by
    refine ⟨by simpa only [pow_two, div_eq_mul_inv, Pi.mul_apply] using
      (hm.norm.mul hm.norm).mul_const (r⁻¹),
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
        (fun ξ => div_nonneg (sq_nonneg _) hr.le))).2 ?_⟩
    simpa only [weighted_symbol_energy _ _ _ hr] using hfin
  apply (memLp_two_iff_integrable_sq_norm hm).2
  convert hi.mul_const r using 1
  all_goals try with_reducible_and_instances rfl
  ext ξ
  exact (div_mul_cancel₀ _ (ne_of_gt hr)).symm

/-- The differentiated Bochner--Riesz operator on its `L²` domain.
For arbitrary `L²` data, the exceptional radii outside this domain form a null set.
The value there is chosen to be zero. -/
noncomputable def differentiatedBochnerRieszL2 {n : ℕ} (α r : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    OAI.Analysis.Fourier.Wave.WaveL2 n := by
  classical
  exact if h : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2 then
    OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ)) f h else 0

theorem differentiatedBochnerRieszL2_energy {n : ℕ} (α r : ℝ)
    (hr : 0 < r) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) =
      ∫⁻ ξ : Space n, ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2) := by
  have hi : Integrable (fun ξ : Space n =>
      ‖(radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hdom.aestronglyMeasurable).1 hdom
  have he : ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 =
      ∫ ξ : Space n, ‖(radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
    rw [differentiatedBochnerRieszL2, dite_eq_left hdom,
      OAI.Analysis.Fourier.Wave.norm_sq_fourierMultiplierL2]
    simp only [norm_mul, mul_pow]
  rw [he, ← integral_div]
  rw [ofReal_integral_eq_lintegral_ofReal (hi.div_const r)
    (Filter.Eventually.of_forall (fun ξ => div_nonneg (sq_nonneg _) hr.le))]
  apply lintegral_congr
  intro ξ
  exact (weighted_symbol_energy _ _ _ hr).symm

/-- The exact `L²` Stein square-function identity, in integrated slice-norm form. -/
theorem stein_square_function_L2 {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r)) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f‖ ^ 2) := by
  rw [← fourier_spectral_energy hα f]
  apply lintegral_congr_ae
  filter_upwards [ae_memLp_radius_symbol hα f, ae_restrict_mem measurableSet_Ioi]
    with r hr hpos
  exact differentiatedBochnerRieszL2_energy α r hpos f hr

end OAI.Analysis.Fourier.SquareFunction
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

def radiusDerivativeSymbol {n : ℕ} (α r : ℝ) (ξ : Space n) : ℝ :=
  if ‖ξ‖ < r then
    2 * α * (‖ξ‖ ^ 2 / r ^ 2) * (1 - ‖ξ‖ ^ 2 / r ^ 2) ^ (α - 1)
  else 0

def radiusDerivative {n : ℕ} (α r : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ radiusDerivativeSymbol α r ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)

/-- Squared-radius integral, kept in the extended nonnegative reals. -/
def steinSquareFunction {n : ℕ} (α : ℝ) (f : Space n → ℂ) (x : Space n) : ℝ≥0∞ :=
  (∫⁻ r in Set.Ioi (0 : ℝ), ‖radiusDerivative α r f x‖ₑ ^ 2 /
    ENNReal.ofReal r) ^ (1 / 2 : ℝ)

def SteinSquareConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 ≤ p →
    max (1 / 2) ((n : ℝ) * (1 / 2 - 1 / p)) < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (steinSquareFunction α f) (ENNReal.ofReal p) ∧
      eLpNorm (steinSquareFunction α f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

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

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

/-- The classical differentiated multiplier, using cycles per unit frequency. -/
def radiusDerivativeCycles {n : ℕ} (α r : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Space n → ℂ :=
  𝓕⁻ (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ)

theorem integrable_radius_symbol {n : ℕ} (α r : ℝ) (g : Space n → ℂ)
    (hg : MemLp (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) 2) :
    Integrable (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) := by
  have hs : Function.support (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) ⊆
      Metric.closedBall (0 : Space n) r := by
    intro ξ hξ
    by_contra hn
    have hgt : r < ‖ξ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    have hnr : ¬ ‖ξ‖ < r := by
      exact not_lt_of_ge hgt.le
    exact hξ (by simp [radiusMultiplier, hnr])
  exact (integrableOn_iff_integrable_of_support_subset hs).1
    ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall 0 r))

private theorem classical_multiplier_coe {n : ℕ} (m : Space n → ℂ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2)
    (hi : Integrable (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ)) :
    (fun x => OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m f hdom x) =ᵐ[volume]
      𝓕⁻ (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) := by
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hdom.toLp _
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) :=
    hdom.coeFn_toLp
  have hg : Integrable (g : Space n → ℂ) := hi.congr hcoe.symm
  have hInv := OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg
  filter_upwards [hInv] with x hx
  change ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x = _
  rw [hx, Real.fourierInv_congr_ae hcoe x]

theorem differentiatedBochnerRieszL2_classical_coe {n : ℕ} (α r : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    (fun x => differentiatedBochnerRieszL2 α r f x) =ᵐ[volume]
      𝓕⁻ (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) := by
  simp only [differentiatedBochnerRieszL2, dite_eq_left hdom]
  exact classical_multiplier_coe (n := n) (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ))
    f hdom (integrable_radius_symbol (n := n) α r
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) hdom)

theorem differentiatedBochnerRieszL2_schwartz_coe {n : ℕ} (α r : ℝ)
    (f : SchwartzMap (Space n) ℂ)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2)) ξ) 2) :
    (fun x => differentiatedBochnerRieszL2 α r (f.toLp 2) x) =ᵐ[volume]
      radiusDerivativeCycles α r f := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  change MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
    ((Lp.fourierTransformₗᵢ (Space n) ℂ) f₂) ξ) 2 at hdom
  change (fun x => differentiatedBochnerRieszL2 α r f₂ x) =ᵐ[volume] _
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) f₂ = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  have hbase := differentiatedBochnerRieszL2_classical_coe (n := n) α r f₂ hdom
  have hcoe : (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f₂) ξ) =ᵐ[volume]
      (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ) := by
    rw [hF]
    filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ]
  filter_upwards [hbase] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  rfl

theorem measurable_radiusDerivativeCycles {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Measurable (fun z : ℝ × Space n => radiusDerivativeCycles α z.1 f z.2) := by
  have hm : Measurable (fun z : (ℝ × Space n) × Space n =>
      radiusMultiplier α ‖z.2‖ z.1.1) :=
    (measurable_radiusMultiplier α).comp
      ((continuous_norm.measurable.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))
  have hi : StronglyMeasurable (fun z : (ℝ × Space n) × Space n =>
      Complex.exp ((2 * Real.pi * (inner ℝ z.1.2 z.2) : ℝ) * Complex.I) *
        ((radiusMultiplier α ‖z.2‖ z.1.1 : ℂ) * (𝓕 f) z.2)) := by
    apply Measurable.stronglyMeasurable
    have hf := (𝓕 f).continuous.measurable
    fun_prop
  have h := (hi.integral_prod_right' (ν := (volume : Measure (Space n)))).measurable
  simpa only [radiusDerivativeCycles, Real.fourierInv_eq', smul_eq_mul,
    real_inner_comm] using h

theorem radiusDerivativeCycles_energy {n : ℕ} (α r : ℝ) (hr : 0 < r)
    (f : SchwartzMap (Space n) ℂ)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2)) ξ) 2) :
    (∫⁻ x : Space n, ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
      ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r (f.toLp 2)‖ ^ 2 / r) := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := differentiatedBochnerRieszL2 α r f₂
  have hcoe : (fun x => g x) =ᵐ[volume] radiusDerivativeCycles α r f :=
    differentiatedBochnerRieszL2_schwartz_coe α r f hdom
  have hi : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  change _ = ENNReal.ofReal (‖g‖ ^ 2 / r)
  rw [OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (hi.div_const r)
      (Filter.Eventually.of_forall (fun x => div_nonneg (sq_nonneg _) hr.le))]
  apply lintegral_congr_ae
  filter_upwards [hcoe] with x hx
  rw [← hx, ENNReal.ofReal_div_of_pos hr,
    ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

theorem radiusDerivativeCycles_ae_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      (∫⁻ x : Space n, ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
        ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r (f.toLp 2)‖ ^ 2 / r) := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  have hdom := ae_memLp_radius_symbol hα f₂
  filter_upwards [hdom, ae_restrict_mem measurableSet_Ioi] with r hr hpos
  exact radiusDerivativeCycles_energy α r hpos f hr

private theorem complex_energy_comm {n : ℕ}
    (G : ℝ × Space n → ℂ) (hG : Measurable G) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) =
    (∫⁻ r in Ioi 0, ∫⁻ x : Space n,
      ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) := by
  have hm : Measurable (fun z : ℝ × Space n =>
      ‖G z‖ₑ ^ 2 / ENNReal.ofReal z.1) := by
    exact (hG.enorm.pow_const (2 : ℕ)).div
      (ENNReal.measurable_ofReal.comp measurable_fst)
  have hm' : Measurable (fun z : Space n × ℝ =>
      ‖G (z.2, z.1)‖ₑ ^ 2 / ENNReal.ofReal z.2) :=
    hm.comp measurable_swap
  exact lintegral_lintegral_swap (μ := (volume : Measure (Space n)))
    (ν := volume.restrict (Ioi 0))
    (f := fun x r => ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) hm'.aemeasurable

theorem radiusDerivativeCycles_energy_comm {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
    (∫⁻ r in Ioi 0, ∫⁻ x : Space n,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) :=
  complex_energy_comm (fun z => radiusDerivativeCycles α z.1 f z.2)
    (measurable_radiusDerivativeCycles α f)

/-- Tonelli and Plancherel compute the classical, pointwise square-function energy. -/
theorem radiusDerivativeCycles_total_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f.toLp 2 volume‖ ^ 2) := by
  rw [radiusDerivativeCycles_energy_comm]
  have h := radiusDerivativeCycles_ae_energy hα f
  generalize hf₂ : f.toLp 2 volume = f₂ at h ⊢
  exact (lintegral_congr_ae h).trans (stein_square_function_L2 hα f₂)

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

omit [SFinite μ] in
theorem norm_radiusSuperposition_le (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (R : X → ℝ)
    {a : X → ℂ} (ha : Integrable a μ) (s : ℝ) :
    ‖radiusSuperposition μ φ δ R a s‖ ≤
      SchwartzMap.seminorm ℝ 0 0 φ * ∫ ξ, ‖a ξ‖ ∂μ := by
  unfold radiusSuperposition
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (ha.norm.const_mul _)
  exact Filter.Eventually.of_forall fun ξ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)

theorem memLp_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    MemLp (radiusSuperposition μ φ δ R a) 2 := by
  have hi := integrable_radiusSuperposition μ φ hδ hR ham ha
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).2
  have hm : AEStronglyMeasurable (fun s => ‖radiusSuperposition μ φ δ R a s‖ ^ 2) volume := by
    simp_rw [pow_two]
    exact hi.aestronglyMeasurable.norm.mul hi.aestronglyMeasurable.norm
  apply (hi.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ * ∫ ξ, ‖a ξ‖ ∂μ)).mono'
    hm
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (norm_radiusSuperposition_le μ φ δ R ha s) (norm_nonneg _)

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

abbrev LineL2 := Lp (α := ℝ) ℂ 2

private theorem fourier_line_pairing (g : ℝ → ℂ) (hg : Integrable g)
    (φ : SchwartzMap ℝ ℂ) :
    (∫ ξ, (𝓕 φ) ξ * g ξ) = ∫ x, φ x * (𝓕 g) x := by
  have hL : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    simp []
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner φ.integrable hg
  rw [hL] at h
  have hφ (ξ : ℝ) : (𝓕 φ) ξ = (𝓕 (φ : ℝ → ℂ)) ξ :=
    congrFun (SchwartzMap.fourier_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ ℝ) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) g x
  simpa only [smul_eq_mul] using h

private theorem fourier_lineL2_pairing (g : LineL2) (φ : SchwartzMap ℝ ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ ℝ ℂ) g) x) = ∫ ξ, (𝓕 φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution ℝ ℂ => T φ)
    (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at h
  exact h.symm

/-- On the radius line the ordinary Fourier integral agrees with the unitary
`L²` transform on their common domain. -/
theorem fourier_lineL2_coe (g : LineL2) (hg : Integrable (g : ℝ → ℂ)) :
    (fun x => ((Lp.fourierTransformₗᵢ ℝ ℂ) g) x) =ᵐ[volume] 𝓕 (g : ℝ → ℂ) := by
  have hc : Continuous (𝓕 (g : ℝ → ℂ)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ) g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (fourier_lineL2_pairing g φ).trans (fourier_line_pairing g hg φ)
  simpa [φ, Complex.real_smul] using h

/-- Classical one-dimensional Plancherel in extended-norm form. -/
theorem eLpNorm_fourier_line {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
  let g₂ : LineL2 := hg₂.toLp g
  have hcoe : (g₂ : ℝ → ℂ) =ᵐ[volume] g := hg₂.coeFn_toLp
  have hfg : (fun x => ((Lp.fourierTransformₗᵢ ℝ ℂ) g₂) x) =ᵐ[volume] 𝓕 g := by
    filter_upwards [fourier_lineL2_coe g₂ (hg.congr hcoe.symm)] with x hx
    exact hx.trans (Real.fourier_congr_ae hcoe x)
  rw [← eLpNorm_congr_ae hfg, ← Lp.enorm_def, ← ofReal_norm,
    LinearIsometryEquiv.norm_map, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae hcoe]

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

theorem memLp_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    MemLp (thinShellCycles φ δ f x) 2 := by
  rw [thinShellCycles_eq_radiusSuperposition]
  exact memLp_radiusSuperposition volume φ hδ continuous_norm.measurable
    ((continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable)
    (integrable_spatialPhase_mul x (𝓕 f).integrable)

/-- The exact radius Plancherel step in the thin-shell transfer. -/
theorem thinShellCycles_radius_L2_identity {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    eLpNorm (thinShellCycles φ δ f x) 2 volume =
      ENNReal.ofReal δ *
        eLpNorm (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) 2 volume := by
  rw [← eLpNorm_fourier_line (integrable_thinShellCycles φ hδ f x)
    (memLp_thinShellCycles φ hδ f x)]
  have he : 𝓕 (thinShellCycles φ δ f x) = (δ : ℂ) •
      (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
    funext t
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      fourier_thinShellCycles φ hδ f x t
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ]

end OAI.Analysis.Fourier.SquareFunction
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

theorem continuous_time_halfWave {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Continuous (fun t : ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hc : Continuous (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral (n := n) f
  have hg : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
  have H := hc.comp hg
  simpa only [Function.comp_def] using H

theorem continuous_fourierInv_of_integrable {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have he : 𝓕⁻ g = (fun x : Space n ↦ 𝓕 g (-x)) :=
    funext (Real.fourierInv_eq_fourier_neg g)
  rw [he]
  have H := hc.comp (continuous_neg : Continuous (fun x : Space n ↦ -x))
  simpa only [Function.comp_def] using H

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

/-- Any Schwartz cutoff has enough temporal decay to leave a fixed
integrable density after extracting the local-smoothing time weight. -/
theorem schwartz_time_decay (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ‖φ t‖ ≤ A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 2)
  let B : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hB : 0 ≤ B := by positivity
  refine ⟨B + 1, by positivity, ?_⟩
  intro t
  have hb : (1 + |t|) ^ N * ‖φ t‖ ≤ B := by
    simpa [B] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl φ t
  have ht : 0 < 1 + |t| := by positivity
  have hb' : ‖φ t‖ ≤ (B + 1) * (1 + |t|) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos ht N)).mpr
    nlinarith
  calc
    _ ≤ (B + 1) * (1 + |t|) ^ (-(N : ℝ)) := hb'
    _ ≤ (B + 1) * (1 + |t|) ^ ((-2 : ℝ) + (-M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
    _ = _ := by rw [Real.rpow_add ht]; ring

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

open _root_.MeasureTheory FourierTransform Set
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

open _root_.MeasureTheory FourierTransform Set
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

end OAI.Analysis.Fourier.BochnerRiesz
end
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

/-- Sequence Hölder at precisely the logarithmic-loss exponent of the source. -/
theorem finite_middle_holder {I : Type*} (s : Finset I) (a : I → ℝ≥0∞)
    {p : ℝ} (hp : 2 ≤ p) :
    (∑ i ∈ s, a i) ^ (1 / 2 : ℝ) ≤
      (s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) * (∑ i ∈ s, a i ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have h := ENNReal.rpow_le_rpow
    (ENNReal.rpow_sum_le_const_mul_sum_rpow (s := s) (f := a) (by linarith : 1 ≤ p / 2)) hq
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul] at h
  have h1 : p / 2 * (1 / p) = (1 / 2 : ℝ) := by field_simp
  have h2 : (p / 2 - 1) * (1 / p) = 1 / 2 - 1 / p := by field_simp
  simpa only [h1, h2] using h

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

/-- The middle-frequency maximal estimate before applying the scalar
operator bound to each component. This form avoids any circular use of the
unknown output square-function norm. -/
theorem maximal_squares_sum_moment_raw {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (b i x) ^ p := by
  rw [lintegral_finsetSum s (fun i hi => (measurable_ballMaximal volume _).pow_const _),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := ballMaximal_strong_moment volume ((hb i hi).pow_const 2)
    (fun x => sq_nonneg (b i x)) (by linarith : 1 < p / 2)
    (D := (5 : ℝ) ^ n) (by positivity)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r hr => (euclidean_ball_five x r).le)
  have he (x : Space n) : ENNReal.ofReal ((b i x) ^ 2) ^ (p / 2) =
      ENNReal.ofReal (b i x) ^ p := by
    rw [ENNReal.ofReal_pow (hbn i hi x), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 1
    ring
  simpa only [he] using h

/-- Scalar `p`-moment bounds for the individual operators control the
middle-frequency maximal envelope by the input square envelope. -/
theorem maximal_squares_sum_moment_of_scalar_bounds {n : ℕ} {I : Type*} (s : Finset I)
    (b f : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) (hf : ∀ i ∈ s, Measurable (f i))
    {p : ℝ} (hp : 2 < p) {B : ℝ≥0∞}
    (hbp : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (b i x) ^ p) ≤
      B * ∫⁻ x, ENNReal.ofReal (f i x) ^ p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) * B) *
        ∫⁻ x, (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (p / 2) := by
  have h := maximal_squares_sum_moment_raw s b hb hbn hp
  refine h.trans ?_
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_right
  calc
    _ ≤ ∑ i ∈ s, B * ∫⁻ x, ENNReal.ofReal (f i x) ^ p := Finset.sum_le_sum hbp
    _ = B * ∫⁻ x, ∑ i ∈ s, ENNReal.ofReal (f i x) ^ p := by
      rw [lintegral_finsetSum s (fun i hi => (hf i hi).ennreal_ofReal.pow_const p), Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro x
      have h := sum_rpow_le_rpow_sum s (fun i => ENNReal.ofReal (f i x) ^ (2 : ℝ))
        (by linarith : 1 ≤ p / 2)
      simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h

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

/-- The full middle-envelope `Lᵖ` bound from scalar operator norm estimates,
before the finite-window Holder factor is inserted. -/
theorem eLpNorm_middle_envelope_le {n : ℕ} {I : Type*} (s : Finset I)
    (b f : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) (hf : ∀ i ∈ s, Measurable (f i))
    (hfn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) {p : ℝ} (hp : 2 < p) {B : ℝ≥0∞}
    (hbp : ∀ i ∈ s, eLpNorm (b i) (ENNReal.ofReal p) volume ≤
      B * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p))
      (ENNReal.ofReal p) volume ≤
      ((((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) * B) *
        eLpNorm (fun x => (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hm : Measurable (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hw : Measurable (fun x => (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
    (Finset.measurable_sum s (fun i hi => (hf i hi).ennreal_ofReal.pow_const _)).pow_const _
  have hbound : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (b i x) ^ p) ≤
      B ^ p * ∫⁻ x, ENNReal.ofReal (f i x) ^ p := by
    intro i hi
    simpa only [Real.enorm_eq_ofReal (hbn i hi _), Real.enorm_eq_ofReal (hfn i hi _)] using
      moment_le_of_eLpNorm_le volume (hb i hi).aestronglyMeasurable
        (hf i hi).aestronglyMeasurable hp0 (hbp i hi)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    show (1 / 2 : ℝ) * p = p / 2 by ring]
  have h := ENNReal.rpow_le_rpow
    (maximal_squares_sum_moment_of_scalar_bounds s b f hb hbn hf hp hbound) hp1
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ENNReal.mul_rpow_of_nonneg _ _ hp1,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h
  exact h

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

theorem component_norm_le_vectorNorm {I H : Type*} [Fintype I]
    [SeminormedAddCommGroup H] (v : I → H) (i : I) : ‖v i‖ ≤ vectorNorm v :=
  PiLp.norm_apply_le (WithLp.toLp 2 v) i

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

/-- A middle window has at most `2L` scales, independently of the finite
sequence of frequencies in which it is embedded. -/
theorem middle_window_card {s : Finset ℤ} {j L : ℤ} :
    (s.filter (fun k => j - L < k ∧ k < j + L)).card ≤ (2 * L).toNat := by
  classical
  have hsub : s.filter (fun k => j - L < k ∧ k < j + L) ⊆ Finset.Ioo (j - L) (j + L) := by
    intro k hk
    exact Finset.mem_Ioo.mpr (Finset.mem_filter.mp hk).2
  have h := Finset.card_le_card hsub
  rw [Int.card_Ioo] at h
  exact h.trans (Int.toNat_le_toNat (by omega))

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

noncomputable def middleScaleTerm {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if j - L < k i ∧ k i < j + L then u i else 0

noncomputable def highScaleTerm {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if j + L ≤ k i then u i else 0

theorem scale_decomposition {I H : Type*} [AddCommGroup H]
    (k : I → ℤ) {j L : ℤ} (hL : 0 < L) (u v a b : I → H)
    (he : ∀ i, j + L ≤ k i → u i = a i + b i) (i : I) :
    u i - lowScaleCenter k j L v i =
      lowScaleDifference k j L u v i + middleScaleTerm k j L u i +
      highScaleTerm k j L a i + highScaleTerm k j L b i := by
  dsimp only [lowScaleCenter, lowScaleDifference, middleScaleTerm, highScaleTerm]
  by_cases hlo : k i ≤ j - L
  · have hmid : ¬ (j - L < k i ∧ k i < j + L) := by omega
    have hhi : ¬ j + L ≤ k i := by omega
    simp [hlo, hmid, hhi]
  · by_cases hhi : j + L ≤ k i
    · have hmid : ¬ (j - L < k i ∧ k i < j + L) := by omega
      simp [hlo, hmid, hhi, he i hhi]
    · have hmid : j - L < k i ∧ k i < j + L := by omega
      simp [hlo, hmid, hhi]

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

theorem average_le_ballMaximal_of_volume_ratio {n : ℕ}
    (f : Space n → ℝ≥0∞) {Q : Set (Space n)}
    (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    {c z : Space n} {R : ℝ} (hQball : Q ⊆ ball c R) (hz : z ∈ ball c R)
    {D : ℝ≥0∞} (hvol : volume (ball c R) ≤ D * volume Q) :
    (∫⁻ x in Q, f x) / volume Q ≤ D * ballMaximal volume f z := by
  have hb := euclidean_ball_finite_pos c (nonempty_ball.mp ⟨z, hz⟩)
  have havg : (∫⁻ x in ball c R, f x) ≤ ballMaximal volume f z * volume (ball c R) := by
    apply (ENNReal.div_le_iff_le_mul (.inl hb.1) (.inl hb.2)).mp
    exact le_iSup_of_le (c, R) (le_iSup_of_le hz le_rfl)
  apply (ENNReal.div_le_iff_le_mul (.inl hQ0) (.inl hQtop)).mpr
  calc
    _ ≤ ∫⁻ x in ball c R, f x := lintegral_mono' (Measure.restrict_mono_set _ hQball) le_rfl
    _ ≤ ballMaximal volume f z * volume (ball c R) := havg
    _ ≤ ballMaximal volume f z * (D * volume Q) := mul_le_mul_right hvol _
    _ = _ := by ac_rfl

theorem enorm_vectorNorm_mask_sq {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] (v : I → H) (P : I → Prop) [DecidablePred P] :
    ENNReal.ofReal (vectorNorm (fun i => if P i then v i else 0)) ^ (2 : ℝ) =
      ∑ i ∈ Finset.univ.filter P, ‖v i‖ₑ ^ (2 : ℝ) := by
  rw [enorm_vectorNorm_sq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : P i <;> simp [h]

/-- The middle-window estimate as a mask inside the original vector. Its
maximal envelope uses the full vector, whereas the cardinality factor uses
only the selected window. -/
theorem masked_middle_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (u : I → Space n → H) (hu : ∀ i, Measurable (u i))
    (P : I → Prop) [DecidablePred P]
    {Q : Set (Space n)} (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    {c z : Space n} {R : ℝ} (hQball : Q ⊆ ball c R) (hz : z ∈ ball c R)
    {D : ℝ≥0∞} (hvol : volume (ball c R) ≤ D * volume Q)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0))) / volume Q ≤
      (D ^ (1 / 2 : ℝ) * ((Finset.univ.filter P).card : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p) := by
  let s := Finset.univ.filter P
  have hum (i : I) : Measurable (fun x => if P i then u i x else 0) := by
    by_cases h : P i <;> simp only [h, ite_true, if_true, ite_false, if_false]
    · exact hu i
    · exact measurable_const
  have hm : (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0)) ^ (2 : ℝ)) /
      volume Q ≤ D * ∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z := by
    simp_rw [enorm_vectorNorm_mask_sq]
    rw [lintegral_finsetSum s (fun i _ => (hu i).enorm.pow_const 2),
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [div_eq_mul_inv] using average_le_ballMaximal_of_volume_ratio
      (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) hQ0 hQtop hQball hz hvol
  have hsum : (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ≤
      ∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => bot_le)
  calc
    _ ≤ ((∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0)) ^ (2 : ℝ)) /
        volume Q) ^ (1 / 2 : ℝ) :=
      set_average_le_square_root volume _ (measurable_vectorNorm _ hum).ennreal_ofReal Q hQ0 hQtop
    _ ≤ (D * ∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hm (by positivity)
    _ = D ^ (1 / 2 : ℝ) * (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^
        (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ D ^ (1 / 2 : ℝ) * ((s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) *
        (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
      mul_le_mul_right (finite_middle_holder s _ hp) _
    _ ≤ D ^ (1 / 2 : ℝ) * ((s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
      mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow hsum (by positivity)) _) _
    _ = _ := (mul_assoc _ _ _).symm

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

theorem component_maximal_le_vector_maximal {n : ℕ} {I : Type*} [Fintype I]
    (f : I → Space n → ℂ) (i : I) (z : Space n) :
    ballMaximal volume (fun y => ‖f i y‖ₑ) z ≤
      ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z := by
  apply ballMaximal_mono
  intro y
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (component_norm_le_vectorNorm (fun i => f i y) i)

/-- The entire low vector enjoys a geometric gain, independent of the
number of scales. The derivative estimate is the one in the source lemma. -/
theorem low_cube_vector {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (hq : (n : ℝ) < q) (hC : 0 ≤ C)
    (K : s → Space n → H) (f : s → Space n → ℂ)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hB : ∀ i, BddAbove (range fun x => ‖K i x‖))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    {j L : ℤ} (hL : 0 ≤ L) (hj : (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)) ≤ 1)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q)
    (hM : ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞) :
    vectorNorm (lowScaleDifference Subtype.val j L
      (fun i => convolveKernel (K i) (f i) x)
      (fun i => convolveKernel (K i) (f i) (cubeCorner Q))) ≤
      Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) *
        (C * 2 ^ q * (polynomialKernelMass n q).toReal *
          (ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z).toReal) := by
  classical
  let M := ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z
  let m := (polynomialKernelMass n q).toReal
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
      hC has (hKd i) (hK i) (hB i) (hfm i) (hfi i) hx hz
    have hh' : ‖convolveKernel (K i) (f i) x - convolveKernel (K i) (f i) (cubeCorner Q)‖ₑ ≤
        ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (i.val - j)) * (polynomialKernelMass n q * M) := by
      apply hh.trans
      apply mul_le_mul
      · apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_left hfactor (show 0 ≤ C * 2 ^ q by positivity)]
      · exact mul_le_mul_right (component_maximal_le_vector_maximal f i z) _
      · exact bot_le
      · exact bot_le
    have hn := norm_le_of_enorm_product (by positivity : 0 ≤ C * 2 ^ q * (2 : ℝ) ^ (i.val - j))
      (polynomialKernelMass_lt_top hq).ne hM hh'
    simp only [lowScaleDifference, hi, ite_true, if_true]
    convert hn using 1 <;> first | rfl | ring
  · simp only [lowScaleDifference, hi, ite_false, if_false, norm_zero, zero_mul, le_refl]

/-- The off-diagonal high vector has the same summable scale gain. Here the
one spare decay power is used; the remaining kernel still has exponent `>n`. -/
theorem high_cube_vector {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (K : s → Space n → H) (f : s → Space n → ℂ)
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i))
    {j L : ℤ} (hj : 1 / 2 < (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)))
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q)
    (hM : ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞) :
    vectorNorm (highScaleTerm Subtype.val j L (fun i => convolveKernel (K i)
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator (f i)) x)) ≤
      Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) *
        (C * 2 ^ q * (polynomialKernelMass n (q - 1)).toReal *
          (ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z).toReal) := by
  classical
  let M := ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z
  apply high_scale_vector_le s (j := j) (L := L) _ (by positivity)
  intro i
  by_cases hi : j + L ≤ i.val
  · have ha : 0 < (2 : ℝ) ^ i.val := zpow_pos (by norm_num) _
    have hr : 0 < q - 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hfactor : ((2 : ℝ) ^ i.val * (4 * (((n : ℝ) + 1) * d)))⁻¹ ≤
        (2 : ℝ) ^ (-(i.val - j)) := by
      convert reference_tail_inverse hj i.val using 1 <;> first | (with_reducible_and_instances rfl) | (congr 2 ; ring)
    have hh := tail_convolution_on_cube Q hd hside ha hr (by linarith : q - 1 ≤ q)
      hC (hK i) (hfm i) hx hz
    rw [show q - 1 - q = (-1 : ℝ) by ring, Real.rpow_neg_one] at hh
    have hh' : ‖convolveKernel (K i)
        ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator (f i)) x‖ₑ ≤
        ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (-(i.val - j))) *
          (polynomialKernelMass n (q - 1) * M) := by
      apply hh.trans
      apply mul_le_mul
      · apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left hfactor (by positivity)
      · exact mul_le_mul_right (component_maximal_le_vector_maximal f i z) _
      · exact bot_le
      · exact bot_le
    have hn := norm_le_of_enorm_product (by positivity : 0 ≤ C * 2 ^ q * (2 : ℝ) ^ (-(i.val - j)))
      (polynomialKernelMass_lt_top (show (n : ℝ) < q - 1 by linarith)).ne hM hh'
    simp only [highScaleTerm, hi, ite_true, if_true]
    convert hn using 1 <;> first | rfl | ring
  · simp only [highScaleTerm, hi, ite_false, if_false, norm_zero, zero_mul, le_refl]

theorem middle_subtype_card (s : Finset ℤ) (j L : ℤ) :
    ((Finset.univ : Finset s).filter (fun i => j - L < i.val ∧ i.val < j + L)).card ≤
      (2 * L).toNat := by
  classical
  have he : ((Finset.univ : Finset s).filter (fun i => j - L < i.val ∧ i.val < j + L)).card =
      (s.filter (fun k => j - L < k ∧ k < j + L)).card := by
    have hh := sum_mask_over_subtype (s := s) (fun k => j - L < k ∧ k < j + L) (fun _ => (1 : ℝ))
    rw [← Finset.sum_filter] at hh
    simpa using hh
  rw [he]
  exact middle_window_card

/-- The middle window on an arbitrary genuine cube has the desired
`(2L)^(1/2-1/p)` loss, irrespective of the total number of scales. -/
theorem middle_cube_vector_average {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (u : s → Space n → H) (hu : ∀ i, Measurable (u i))
    (j L : ℤ) {p : ℝ} (hp : 2 ≤ p)
    {z : Space n} (hz : z ∈ euclideanBox Q) :
    (∫⁻ x in euclideanBox Q, ENNReal.ofReal (vectorNorm
      (middleScaleTerm Subtype.val j L (fun i => u i x)))) / volume (euclideanBox Q) ≤
      (cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p) := by
  classical
  have hQball : euclideanBox Q ⊆ ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)) := by
    intro y hy
    have hy0 := euclideanBox_subset_ball Q hd hside hy
    have hr : 0 < ((n : ℝ) + 1) * d := by positivity
    exact mem_ball.mpr ((mem_ball.mp hy0).trans_le (by linarith))
  have h := masked_middle_vector_average u hu (D := cubeBallRatio n)
    (fun i => j - L < i.val ∧ i.val < j + L)
    (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
    (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    hQball (hQball hz)
    (by simpa only [cubeBallRatio, mul_assoc] using
      (volume_enlarged_cube_ball Q hd (show 0 < 8 * ((n : ℝ) + 1) by positivity) hside).le) hp
  apply h.trans
  apply mul_le_mul_left
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow
  · exact_mod_cast middle_subtype_card s j L
  · have hpp : 0 < p := by linarith
    have hdiv : 1 / p ≤ (1 : ℝ) / 2 := one_div_le_one_div_of_le (by norm_num) hp
    linarith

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

noncomputable def convolutionEnvelope {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (p q C : ℝ) (B : ℝ≥0∞) (L : ℤ) (z : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C L) *
      ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z +
    (cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
      (∑ i, ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) z ^
        (p / 2)) ^ (1 / p) +
    B * (cubeBallRatio n * ballMaximal volume (fun y => ∑ i, ‖f i y‖ₑ ^ (2 : ℝ)) z) ^
      (1 / 2 : ℝ) +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C L) *
      ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z

theorem convolution_cube_oscillation {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    {p q C : ℝ} (hp : 2 ≤ p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hf2 : ∀ i, MemLp (f i) 2 volume) {B : ℝ≥0∞}
    (h2 : ∀ i (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel (K i) g) 2 volume ≤ B * eLpNorm g 2 volume)
    {L : ℤ} (hL : 0 < L)
    (hM : ∀ z, ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞)
    (Q : BoxIntegral.Box (Fin n)) (hQ : IsCubeBox Q) :
    ∃ c : ℝ, ∀ z ∈ euclideanBox Q,
      (∫⁻ x in euclideanBox Q, ‖vectorNorm (fun i => convolveKernel (K i) (f i) x) - c‖ₑ) /
        volume (euclideanBox Q) ≤ convolutionEnvelope s K f p q C B L z := by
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
  let u := fun i x => convolveKernel (K i) (f i) x
  let a := fun i x => lowScaleDifference Subtype.val j L (fun i => u i x)
    (fun i => u i (cubeCorner Q)) i
  let b := fun i x => middleScaleTerm Subtype.val j L (fun i => u i x) i
  let c := fun i x => highScaleTerm Subtype.val j L
    (fun i => convolveKernel (K i) (P.indicator (f i)) x) i
  let t := fun i x => highScaleTerm Subtype.val j L
    (fun i => convolveKernel (K i) (Pᶜ.indicator (f i)) x) i
  let w := lowScaleCenter Subtype.val j L (fun i => u i (cubeCorner Q))
  have hu (i : s) : Measurable (u i) :=
    (continuous_convolveKernel (hfi i) (hKd i).continuous (hB i)).measurable
  have ha (i : s) : Measurable (a i) := by
    dsimp only [a, lowScaleDifference]
    split_ifs
    · exact (hu i).sub measurable_const
    · exact measurable_const
  have hb (i : s) : Measurable (b i) := by
    dsimp only [b, middleScaleTerm]
    split_ifs
    · exact hu i
    · exact measurable_const
  have hc (i : s) : Measurable (c i) := by
    dsimp only [c, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel ((hfi i).indicator hP) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have ht (i : s) : Measurable (t i) := by
    dsimp only [t, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel ((hfi i).indicator hP.compl) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have hdecomp (x : Space n) (i : s) : u i x - w i = a i x + b i x + c i x + t i x := by
    exact scale_decomposition Subtype.val (j := j) hL (fun i => u i x)
      (fun i => u i (cubeCorner Q))
      (fun i => convolveKernel (K i) (P.indicator (f i)) x)
      (fun i => convolveKernel (K i) (Pᶜ.indicator (f i)) x)
      (fun i _ => convolveKernel_indicator_add_compl (hfi i) (hKd i).continuous (hB i) hP x) i
  refine ⟨vectorNorm w, ?_⟩
  intro z hz
  have havg := centered_vector_average_le_four volume (measurable_euclideanBox Q)
    u a b c t w ha hb hc ht (fun x hx => hdecomp x)
  apply havg.trans
  unfold convolutionEnvelope
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · apply set_average_le_const volume (measurable_euclideanBox Q)
          (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
          (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
        intro x hx
        have hh := ENNReal.ofReal_le_ofReal (low_cube_vector s Q hd hside
          (by linarith : (n : ℝ) < q) hC K f hKd hK' hB hfm hfi hL.le hjhi hx hz (hM z))
        convert hh using 1
        all_goals try with_reducible_and_instances rfl
        rw [← ENNReal.ofReal_toReal (hM z), ← ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC)]
        congr 1
        unfold scaleKernelConstant
        simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring
      · exact middle_cube_vector_average s Q hd hside u hu j L hp hz
    · apply localized_cube_vector_average Q hd hside c f hc hfm (z := z) (hz := hz)
      intro i
      dsimp only [c, highScaleTerm]
      split_ifs
      · exact h2 i _ ((hfi i).indicator hP) ((hf2 i).indicator hP)
      · change eLpNorm (0 : Space n → H) 2 volume ≤ _
        rw [eLpNorm_zero]
        exact bot_le
  · apply set_average_le_const volume (measurable_euclideanBox Q)
      (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
      (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    intro x hx
    have hh := ENNReal.ofReal_le_ofReal (high_cube_vector s Q hd hside hq hC K f hK hfm
      hjlo (L := L) hx hz (hM z))
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    rw [← ENNReal.ofReal_toReal (hM z), ← ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC)]
    congr 1
    unfold scaleKernelConstant
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring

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

theorem ofReal_vectorNorm {I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (v : I → H) : ENNReal.ofReal (vectorNorm v) =
      (∑ i, ‖v i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [← enorm_vectorNorm_sq, ← ENNReal.rpow_mul]
  norm_num

theorem bounded_vectorNorm {X I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (f : I → X → H) (hf : ∀ i, BddAbove (Set.range fun x => ‖f i x‖)) :
    BddAbove (Set.range fun x => vectorNorm (fun i => f i x)) := by
  choose b hb using hf
  refine ⟨∑ i, b i, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply (vectorNorm_le_sum_norm (fun i => f i x)).trans
  exact Finset.sum_le_sum (fun i _ => hb i ⟨x, rfl⟩)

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

noncomputable def convolutionEnvelopeConstant (n : ℕ) (p q C : ℝ)
    (B₂ Bₚ : ℝ≥0∞) (L : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C L) * maximalLpConstant n p +
    (cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
      (squareMaximalLpConstant n p * Bₚ) +
    (B₂ * cubeBallRatio n ^ (1 / 2 : ℝ)) * squareMaximalLpConstant n p +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C L) * maximalLpConstant n p

theorem ofReal_norm_sq {H : Type*} [NormedAddCommGroup H] (v : H) :
    ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

theorem eLpNorm_vector_middle_envelope {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i)) {p : ℝ} (hp : 2 < p)
    {B : ℝ≥0∞} (hB : ∀ i, eLpNorm (u i) (ENNReal.ofReal p) volume ≤
      B * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => (∑ i, ballMaximal volume (fun y => ‖u i y‖ₑ ^ (2 : ℝ)) x ^
      (p / 2)) ^ (1 / p)) (ENNReal.ofReal p) volume ≤
      (squareMaximalLpConstant n p * B) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have h := eLpNorm_middle_envelope_le Finset.univ (fun i x => ‖u i x‖) (fun i x => ‖f i x‖)
    (fun i _ => (hu i).norm) (fun i _ x => norm_nonneg _) (fun i _ => (hf i).norm)
    (fun i _ x => norm_nonneg _) hp (B := B) (fun i _ => ?_)
  · simp only [ofReal_norm_sq, ofReal_norm, ← ofReal_vectorNorm] at h
    rwa [eLpNorm_ofReal_eq volume (measurable_vectorNorm f hf) (fun x => vectorNorm_nonneg _)] at h
  · rw [eLpNorm_norm _, eLpNorm_norm _]
    exact hB i

theorem measurable_convolutionEnvelope {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (p q C : ℝ) (B : ℝ≥0∞) (L : ℤ) :
    Measurable (convolutionEnvelope s K f p q C B L) := by
  have hm := measurable_ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y)))
  have hmid : Measurable (fun z => (∑ i,
      ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum _ (fun i _ => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hhi : Measurable (fun z => B * (cubeBallRatio n *
      ballMaximal volume (fun y => ∑ i, ‖f i y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ)) :=
    (((measurable_ballMaximal volume _).const_mul _).pow_const _).const_mul _
  exact (((hm.const_mul _).add (hmid.const_mul _)).add hhi).add (hm.const_mul _)

theorem eLpNorm_convolutionEnvelope_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (hu : ∀ i, Measurable (convolveKernel (K i) (f i))) (hf : ∀ i, Measurable (f i))
    {p : ℝ} (hp : 2 < p) (q C : ℝ) (B₂ Bₚ : ℝ≥0∞) (L : ℤ)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (convolutionEnvelope s K f p q C B₂ L) (ENNReal.ofReal p) volume ≤
      convolutionEnvelopeConstant n p q C B₂ Bₚ L *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  let W := fun x => vectorNorm (fun i => f i x)
  let M := ballMaximal volume (fun y => ENNReal.ofReal (W y))
  let F := fun x => (∑ i, ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) x ^
    (p / 2)) ^ (1 / p)
  let V := fun x => ballMaximal volume (fun y => ENNReal.ofReal ((W y) ^ 2)) x ^ (1 / 2 : ℝ)
  let A := ENNReal.ofReal (scaleKernelConstant n q q C L)
  let D := cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)
  let E := B₂ * cubeBallRatio n ^ (1 / 2 : ℝ)
  let T := ENNReal.ofReal (scaleKernelConstant n q (q - 1) C L)
  have hW : Measurable W := measurable_vectorNorm f hf
  have hM : Measurable M := measurable_ballMaximal volume _
  have hF : Measurable F :=
    (Finset.measurable_sum _ (fun i _ => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hV : Measurable V := (measurable_ballMaximal volume _).pow_const _
  have hMl := eLpNorm_euclidean_ballMaximal_le hW (fun x => vectorNorm_nonneg _) (by linarith : 1 < p)
  have hFl := eLpNorm_vector_middle_envelope (fun i => convolveKernel (K i) (f i)) f hu hf hp hBₚ
  have hVl := eLpNorm_square_maximal_le hW (fun x => vectorNorm_nonneg _) hp
  have hw₂ (y : Space n) : ENNReal.ofReal ((vectorNorm (fun i => f i y)) ^ 2) =
      ∑ i, ‖f i y‖ₑ ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_pow (vectorNorm_nonneg _), ← ENNReal.rpow_two, enorm_vectorNorm_sq]
  have he : convolutionEnvelope s K f p q C B₂ L = fun x => A * M x + D * F x + E * V x + T * M x := by
    funext x
    dsimp only [convolutionEnvelope, A, M, D, F, E, V, T, W]
    simp_rw [hw₂]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    ac_rfl
  rw [he]
  apply (eLpNorm_ennreal_four_add_le volume _ _ _ _ (hM.const_mul A) (hF.const_mul D)
    (hV.const_mul E) (hM.const_mul T) hp1).trans
  rw [eLpNorm_ennreal_const_mul volume hM A hp0, eLpNorm_ennreal_const_mul volume hF D hp0,
    eLpNorm_ennreal_const_mul volume hV E hp0, eLpNorm_ennreal_const_mul volume hM T hp0]
  calc
    _ ≤ A * (maximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) +
        D * ((squareMaximalLpConstant n p * Bₚ) * eLpNorm W (ENNReal.ofReal p) volume) +
        E * (squareMaximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) +
        T * (maximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_right hMl _) (mul_le_mul_right hFl _))
        (mul_le_mul_right hVl _)) (mul_le_mul_right hMl _)
    _ = _ := by dsimp only [convolutionEnvelopeConstant, A, D, E, T, W] <;> ring

theorem convolutionEnvelope_ne_top {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hub : ∀ i, BddAbove (range fun x => ‖convolveKernel (K i) (f i) x‖))
    {p : ℝ} (hp : 2 < p) (q C : ℝ) {B : ℝ≥0∞} (hB : B ≠ ∞) (L : ℤ) (z : Space n) :
    convolutionEnvelope s K f p q C B L z ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hm : ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞ :=
    ballMaximal_ofReal_ne_top_of_bounded (bounded_vectorNorm f hfb) z
  have hmid : (∑ i, ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) z ^
      (p / 2)) ^ (1 / p) ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    apply ENNReal.sum_ne_top.mpr
    intro i hi
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ballMaximal_enorm_sq_ne_top (hub i) z)
  have hWb : BddAbove (range fun y => ‖vectorNorm (fun i => f i y)‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)] using bounded_vectorNorm f hfb
  have hm₂ : ballMaximal volume (fun y => ∑ i, ‖f i y‖ₑ ^ (2 : ℝ)) z ≠ ∞ := by
    have h := ballMaximal_enorm_sq_ne_top hWb z
    simpa only [Real.enorm_eq_ofReal (vectorNorm_nonneg _), enorm_vectorNorm_sq] using h
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  unfold convolutionEnvelope
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.add_ne_top.mpr
      constructor
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne)
          (ENNReal.rpow_ne_top_of_nonneg hθ (by simp))) hmid
    · exact ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (cubeBallRatio_lt_top n).ne hm₂))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm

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

/-- A family of kernels at dyadic scales obeys the finite vector estimate.
Only the scalar `L²` and `Lᵖ` bounds and the stated first-derivative decay are
assumed. The constant is independent of the finite set of scales. -/
theorem combining_scale_family {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    {p q C : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hf2 : ∀ i, MemLp (f i) 2 volume) {B₂ Bₚ : ℝ≥0∞} (hB₂ : B₂ ≠ ∞)
    (h2 : ∀ i (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel (K i) g) 2 volume ≤ B₂ * eLpNorm g 2 volume)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume)
    {L : ℤ} (hL : 0 < L) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
      (ENNReal.ofReal p) volume ≤
      (sharpLpConstant n p * convolutionEnvelopeConstant n p q C B₂ Bₚ L) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKb (i : s) : ∀ x, ‖K i x‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n :=
    bounded_of_polynomial_decay (by positivity) hq0 hC (hK i)
  have hKB (i : s) : BddAbove (range fun x => ‖K i x‖) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hKb i x⟩
  have hKi (i : s) : Integrable (K i) := integrable_of_polynomial_decay
    (by positivity) (by linarith : (n : ℝ) < q) (hKd i).continuous.aestronglyMeasurable (hK i)
  have huc (i : s) : Continuous (convolveKernel (K i) (f i)) :=
    continuous_convolveKernel (hfi i) (hKd i).continuous (hKB i)
  have hui (i : s) : Integrable (convolveKernel (K i) (f i)) := integrable_convolveKernel (hfi i) (hKi i)
  have hub (i : s) : BddAbove (range fun x => ‖convolveKernel (K i) (f i) x‖) := by
    refine ⟨(∫ y, ‖f i y‖) * (C * ((2 : ℝ) ^ i.val) ^ n), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact norm_convolveKernel_le (hfi i) (hKd i).continuous (hKb i) x
  have hM (z : Space n) : ballMaximal volume
      (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞ :=
    ballMaximal_ofReal_ne_top_of_bounded (bounded_vectorNorm f hfb) z
  have hos := convolution_cube_oscillation s K f hp.le hq hC hKd hK hK' hfm hfi hf2 h2 hL hM
  have hsharp := eLpNorm_le_of_centered_envelope
    (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
    (convolutionEnvelope s K f p q C B₂ L) (fun x => vectorNorm_nonneg _)
    (continuous_vectorNorm _ huc) (integrable_vectorNorm volume _ huc hui)
    (measurable_convolutionEnvelope s K f p q C B₂ L)
    (convolutionEnvelope_ne_top s K f hfb hub hp q C hB₂ L)
    (by linarith : 1 < p) (sharpParameter_pos n p) (sharpParameter_small n p) hos
  have hnorm := eLpNorm_convolutionEnvelope_le s K f (fun i => (huc i).measurable) hfm
    hp q C B₂ Bₚ L hBₚ
  exact hsharp.trans (by
    change sharpLpConstant n p * _ ≤ _
    simpa only [mul_assoc] using mul_le_mul_right hnorm (sharpLpConstant n p))

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Choosing the logarithmic width in the combining-dilates argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

/-- A positive integer window whose geometric error absorbs the polynomial
kernel loss, while its number of middle scales is logarithmic in `1/δ`. -/
theorem exists_logarithmic_window {N δ : ℝ} (hN : 0 ≤ N)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℤ, 0 < L ∧ (2 : ℝ) ^ (-L) ≤ δ ^ (N + 1) ∧
      ((2 * L).toNat : ℝ) ≤
        (2 * (N + 1) / Real.log 2 + 4) * (1 + Real.log (1 / δ)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ1))
  let x := (N + 1) * Real.log (1 / δ) / Real.log 2
  have hx : 0 ≤ x := by dsimp only [x] <;> positivity
  let L : ℤ := ⌈x⌉ + 1
  have hL : 0 < L := by
    have hc : (0 : ℤ) ≤ ⌈x⌉ := Int.ceil_nonneg hx
    dsimp only [L]
    omega
  have hxL : x ≤ (L : ℝ) := by
    have hc := Int.le_ceil x
    dsimp only [L]
    push_cast
    linarith
  have hLx : (L : ℝ) ≤ x + 2 := by
    have hc := Int.ceil_lt_add_one x
    dsimp only [L]
    push_cast
    linarith
  refine ⟨L, hL, ?_, ?_⟩
  · have hmul := (div_le_iff₀ hlog).mp hxL
    change (N + 1) * Real.log (1 / δ) ≤ (L : ℝ) * Real.log 2 at hmul
    rw [one_div, Real.log_inv] at hmul
    have he : Real.log 2 * (-(L : ℝ)) ≤ Real.log δ * (N + 1) := by nlinarith
    calc
      (2 : ℝ) ^ (-L) = Real.exp (Real.log 2 * (-(L : ℝ))) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast
        rfl
      _ ≤ Real.exp (Real.log δ * (N + 1)) := Real.exp_le_exp.mpr he
      _ = δ ^ (N + 1) := (Real.rpow_def_of_pos hδ (N + 1)).symm
  · have hcast : ((2 * L).toNat : ℝ) = 2 * (L : ℝ) := by
      have he : ((2 * L).toNat : ℤ) = 2 * L := Int.toNat_of_nonneg (by omega)
      exact_mod_cast he
    rw [hcast]
    have hc : 0 ≤ 2 * (N + 1) / Real.log 2 := by positivity
    have hh := mul_nonneg hc hlogδ
    have h₂ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlogδ
    dsimp only [x] at hLx
    ring_nf at hLx hc hh h₂ ⊢
    nlinarith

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

theorem scaleKernelConstant_small {n : ℕ} {q r C δ : ℝ} {L : ℤ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hL : (2 : ℝ) ^ (-L) ≤ δ ^ (q + 1)) :
    scaleKernelConstant n q r (C * δ ^ (-q)) L ≤
      scaleKernelConstant n q r 1 0 * (C * δ) := by
  have hprod : δ ^ (-q) * δ ^ (q + 1) = δ := by
    rw [← Real.rpow_add hδ, show -q + (q + 1) = 1 by ring, Real.rpow_one]
  have hs : C * δ ^ (-q) * (2 : ℝ) ^ (-L) ≤ C * δ := by
    calc
      _ ≤ C * δ ^ (-q) * δ ^ (q + 1) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by rw [mul_assoc, hprod]
  calc
    _ = (Real.sqrt (4 / 3) * 2 ^ q * (polynomialKernelMass n r).toReal) *
        (C * δ ^ (-q) * (2 : ℝ) ^ (-L)) := by unfold scaleKernelConstant; ring
    _ ≤ (Real.sqrt (4 / 3) * 2 ^ q * (polynomialKernelMass n r).toReal) * (C * δ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by simp only [scaleKernelConstant, neg_zero, zpow_zero, mul_one, one_mul] <;> ring

theorem ennreal_four_linear_le (a b c d x y z : ℝ≥0∞) :
    a * x + b * y + c * z + d * x ≤ (a + b + c + d) * (x + y + z) := by
  have hx : x ≤ x + y + z := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hy : y ≤ x + y + z := (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hz : z ≤ x + y + z := le_add_left le_rfl
  calc
    _ ≤ a * (x + y + z) + b * (x + y + z) + c * (x + y + z) + d * (x + y + z) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _))
        (mul_le_mul_right hz _)) (mul_le_mul_right hx _)
    _ = _ := by ring

noncomputable def combiningLogConstant (n : ℕ) (p q : ℝ) : ℝ≥0∞ :=
  sharpLpConstant n p *
    (ENNReal.ofReal (scaleKernelConstant n q q 1 0) * maximalLpConstant n p +
      (cubeBallRatio n ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p)) * squareMaximalLpConstant n p +
      cubeBallRatio n ^ (1 / 2 : ℝ) * squareMaximalLpConstant n p +
      ENNReal.ofReal (scaleKernelConstant n q (q - 1) 1 0) * maximalLpConstant n p)

theorem convolutionEnvelopeConstant_log_bound {n : ℕ} {p q C δ : ℝ} {L : ℤ}
    (hp : 2 < p) (hq : 0 ≤ q) (hC : 0 ≤ C) (hδ : 0 < δ) (_ : δ ≤ 1)
    (hL : (2 : ℝ) ^ (-L) ≤ δ ^ (q + 1))
    (hcard : ((2 * L).toNat : ℝ) ≤
      (2 * (q + 1) / Real.log 2 + 4) * (1 + Real.log (1 / δ)))
    (B₂ Bₚ : ℝ≥0∞) :
    sharpLpConstant n p * convolutionEnvelopeConstant n p q (C * δ ^ (-q)) B₂ Bₚ L ≤
      combiningLogConstant n p q *
        (ENNReal.ofReal (C * δ) +
          ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) * Bₚ + B₂) := by
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  have hk : 0 ≤ 2 * (q + 1) / Real.log 2 + 4 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hc : ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p) ≤
      ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p) *
        ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) := by
    have hh := ENNReal.ofReal_le_ofReal hcard
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hk] at hh
    exact (ENNReal.rpow_le_rpow hh hθ).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hθ)
  have hlo := ENNReal.ofReal_le_ofReal (scaleKernelConstant_small (n := n) (r := q) hC hδ hL)
  have hhi := ENNReal.ofReal_le_ofReal (scaleKernelConstant_small (n := n) (r := q - 1) hC hδ hL)
  rw [ENNReal.ofReal_mul (scaleKernelConstant_nonneg (by norm_num))] at hlo hhi
  apply le_trans (mul_le_mul_right (show convolutionEnvelopeConstant n p q (C * δ ^ (-q)) B₂ Bₚ L ≤
    (ENNReal.ofReal (scaleKernelConstant n q q 1 0) * maximalLpConstant n p) * ENNReal.ofReal (C * δ) +
      ((cubeBallRatio n ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^
          (1 / 2 - 1 / p)) * squareMaximalLpConstant n p) *
        (ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) * Bₚ) +
      (cubeBallRatio n ^ (1 / 2 : ℝ) * squareMaximalLpConstant n p) * B₂ +
      (ENNReal.ofReal (scaleKernelConstant n q (q - 1) 1 0) * maximalLpConstant n p) * ENNReal.ofReal (C * δ) from ?_) _)
  · unfold combiningLogConstant
    conv_rhs => rw [mul_assoc]
    exact mul_le_mul_right (ennreal_four_linear_le _ _ _ _ _ _ _) _
  · unfold convolutionEnvelopeConstant
    apply add_le_add
    · apply add_le_add
      · apply add_le_add
        · exact (mul_le_mul_left hlo _).trans_eq (by ring)
        · exact (mul_le_mul_left (mul_le_mul_right hc _) _).trans_eq (by ring)
      · apply le_of_eq
        ring
    · exact (mul_le_mul_left hhi _).trans_eq (by ring)

theorem combiningLogConstant_ne_top {n : ℕ} {p q : ℝ} (hp : 2 < p) :
    combiningLogConstant n p q ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  have hm : maximalLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hs : squareMaximalLpConstant n p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) ENNReal.ofReal_ne_top)
  have hd : cubeBallRatio n ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne
  have hk : ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hθ ENNReal.ofReal_ne_top
  have ht : sharpLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ht (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hd hk) hs⟩, ENNReal.mul_ne_top hd hs⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩)

/-- The logarithmic combining-dilates estimate for a finite family of
dyadically scaled kernels. The constant depends only on dimension, the
Lebesgue exponent and the decay exponent; in particular not on `δ` or the
number of scales. -/
theorem combining_dyadic_kernels {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    {p q C δ : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ (C * δ ^ (-q)) * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ (C * δ ^ (-q)) *
      (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) * ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hf2 : ∀ i, MemLp (f i) 2 volume) {B₂ Bₚ : ℝ≥0∞} (hB₂ : B₂ ≠ ∞)
    (h2 : ∀ i (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel (K i) g) 2 volume ≤ B₂ * eLpNorm g 2 volume)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
      (ENNReal.ofReal p) volume ≤
      (combiningLogConstant n p q *
        (ENNReal.ofReal (C * δ) + ENNReal.ofReal (1 + Real.log (1 / δ)) ^
          (1 / 2 - 1 / p) * Bₚ + B₂)) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨L, hL, hpow, hcard⟩ := exists_logarithmic_window hq0 hδ hδ1
  have h := combining_scale_family s K f hp hq (by positivity : 0 ≤ C * δ ^ (-q))
    hKd hK hK' hfm hfi hfb hf2 hB₂ h2 hBₚ hL
  exact h.trans (mul_le_mul_left
    (convolutionEnvelopeConstant_log_bound hp hq0 hC hδ hδ1 hpow hcard B₂ Bₚ) _)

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

theorem convolve_dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : Space n → H) (f : Space n → ℂ) {a : ℝ} (ha : 0 < a) (x : Space n) :
    convolveKernel (dilatedKernel K a) f x =
      convolveKernel K (fun y => f (a⁻¹ • y)) (a • x) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun y => f (a⁻¹ • y) • K (a • x - y)) a (hR := ha.le)
  simp only [Space, finrank_euclideanSpace_fin, inv_smul_smul₀ ha.ne'] at hchange
  have hscale : ((a ^ n : ℝ) : ℂ) •
      (∫ y, f y • K (a • x - a • y)) =
      ∫ y, f (a⁻¹ • y) • K (a • x - y) := by
    rw [hchange]
    change (a ^ n : ℝ) • ((a ^ n)⁻¹ • (∫ y, f (a⁻¹ • y) • K (a • x - y))) = _
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n ha.ne'), one_smul]
  calc
    _ = ((a ^ n : ℝ) : ℂ) • (∫ y, f y • K (a • x - a • y)) := by
      rw [convolveKernel, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [dilatedKernel, smul_sub]
      exact smul_comm _ _ _
    _ = _ := hscale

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

theorem fourier_toLp_ae {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (fun ξ ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ) (hf2.toLp f)) ξ) =ᵐ[volume] 𝓕 f := by
  have hc := hf2.coeFn_toLp
  have hi : Integrable ((hf2.toLp f) : Space n → ℂ) := hf.congr hc.symm
  exact (fourierL2_coe _ hi).trans (Filter.Eventually.of_forall
    (fun ξ ↦ Real.fourier_congr_ae hc ξ))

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
open OAI.Analysis.Fourier.Wave

/-! Dilation preserves the actual convolution operator norm, including on
non-Schwartz L¹∩Lᵖ inputs used in the localization argument. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

theorem eLpNorm_dilate_any {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (f : Space n → H) (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x => f (a • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hm : MeasurableEmbedding (fun x : Space n => a • x) :=
    (OAI.Analysis.Fourier.BochnerRiesz.realDilationEquiv n a ha.ne').toHomeomorph.measurableEmbedding
  have hh := (hm.eLpNorm_map_measure (g := f) (p := p) (μ := volume)).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) ha.ne'] at hh
  simp only [Space, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha n))] at hh
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at hh
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using hh

theorem dilation_norm_factor_cancel {n : ℕ} (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) *
      ENNReal.ofReal (((a⁻¹) ^ n)⁻¹) ^ (1 / p.toReal) = 1 := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ha.le n)), inv_pow, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero n ha.ne'), ENNReal.ofReal_one, ENNReal.one_rpow]

theorem convolve_dilatedKernel_bound {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : Space n → H) (f : Space n → ℂ) {p B : ℝ≥0∞}
    (hfi : Integrable f) (hfp : MemLp f p volume)
    (hB : ∀ (g : Space n → ℂ), Integrable g → MemLp g p volume →
      eLpNorm (convolveKernel K g) p volume ≤ B * eLpNorm g p volume)
    {a : ℝ} (ha : 0 < a) :
    eLpNorm (convolveKernel (dilatedKernel K a) f) p volume ≤ B * eLpNorm f p volume := by
  let g := fun x => f (a⁻¹ • x)
  have hgi : Integrable g := hfi.comp_smul (inv_ne_zero ha.ne')
  have hgp : MemLp g p volume := by
    refine ⟨hgi.aestronglyMeasurable, ?_⟩
    rw [show g = fun x => f (a⁻¹ • x) from rfl, eLpNorm_dilate_any f p (inv_pos.mpr ha)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      hfp.eLpNorm_lt_top
  have he : convolveKernel (dilatedKernel K a) f = fun x => convolveKernel K g (a • x) :=
    funext (convolve_dilatedKernel K f ha)
  rw [he, eLpNorm_dilate_any _ p ha]
  calc
    _ ≤ ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * (B * eLpNorm g p volume) :=
      mul_le_mul_right (hB g hgi hgp) _
    _ = B * eLpNorm f p volume := by
      rw [show g = fun x => f (a⁻¹ • x) from rfl, eLpNorm_dilate_any f p (inv_pos.mpr ha)]
      calc
        _ = (ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) *
            ENNReal.ofReal (((a⁻¹) ^ n)⁻¹) ^ (1 / p.toReal)) * (B * eLpNorm f p volume) := by ac_rfl
        _ = _ := by rw [dilation_norm_factor_cancel p ha, one_mul]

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

open _root_.MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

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

theorem hasSum_dyadicPower_positive (δ : ℝ) {s : ℝ} (hs : 0 < s) (J : ℕ) :
    HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (J + j)) ^ (-δ) *
      positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s))
      (s ^ δ * radialPartitionCutoff ((2 : ℝ) ^ J * s)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / s) (by norm_num : (1 : ℝ) < 2)
  have hlarge (j : ℕ) (hj : N ≤ j) : 2 ≤ (2 : ℝ) ^ (J + j) * s := by
    have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (J + j) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hNs : 2 < (2 : ℝ) ^ N * s := (div_lt_iff₀ hs).mp hN
    exact le_of_lt (lt_of_lt_of_le hNs (mul_le_mul_of_nonneg_right hpow hs.le))
  have htail (j : ℕ) (hj : j ∉ Finset.range N) :
      ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) = 0 := by
    have hpos : 0 < (2 : ℝ) ^ (J + j) * s := mul_pos (by positivity) hs
    rw [positiveDyadicPower_zero_far δ (by
      rw [abs_of_pos hpos]
      exact hlarge j (by simpa only [Finset.mem_range, not_lt] using hj)), mul_zero]
  have H : HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (J + j)) ^ (-δ) *
      positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s))
      (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) *
        positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s)) :=
    hasSum_sum_of_ne_finset_zero htail
  rw [dyadicPower_partial_sum δ hs J N] at H
  have hz : radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s) = 0 :=
    radialPartitionCutoff.zero_of_le_dist (by
      simpa only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using
        (hlarge N le_rfl).trans (le_abs_self _))
  simpa only [hz, sub_zero] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
/-! Exact factorization and dyadic partition of the singular boundary factor
in the differentiated Bochner--Riesz multiplier. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

theorem radiusMultiplier_factorization {α ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hr : 0 < r) (hρr : ρ < r) :
    radiusMultiplier α ρ r =
      2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1) * (r - ρ) ^ (α - 1) := by
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hminus : 0 < r - ρ := sub_pos.mpr hρr
  have hplus : 0 < r + ρ := by linarith
  have hbase : 1 - ρ ^ 2 / r ^ 2 = ((r - ρ) * (r + ρ)) / r ^ 2 := by
    field_simp
    ; ring
  have hprod : r ^ 2 * (r ^ 2) ^ (α - 1) = r ^ (2 * α) := by
    calc
      _ = (r ^ 2) ^ (α - 1) * r ^ 2 := mul_comm _ _
      _ = (r ^ 2) ^ (α - 1 + 1) := (Real.rpow_add_one hsq.ne' (α - 1)).symm
      _ = _ := by rw [sub_add_cancel, Real.rpow_mul hr.le, Real.rpow_two]
  rw [radiusMultiplier, ite_eq_left hρr, hbase,
    Real.div_rpow (mul_nonneg hminus.le hplus.le) hsq.le,
    Real.mul_rpow hminus.le hplus.le]
  calc
    _ = (2 * α * ρ ^ 2 * (r + ρ) ^ (α - 1) * (r - ρ) ^ (α - 1)) /
        (r ^ 2 * (r ^ 2) ^ (α - 1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [hprod, div_eq_mul_inv, ← Real.rpow_neg hr.le]
      rw [show -(2 * α) = -2 * α by ring]
      ring

noncomputable def positiveRadialPower (a u : ℝ) : ℝ :=
  if 0 < u then u ^ a else 0

theorem radiusMultiplier_eq_positiveRadialPower {α ρ r : ℝ}
    (hρ : 0 ≤ ρ) (hr : 0 < r) :
    radiusMultiplier α ρ r =
      (2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1)) *
        positiveRadialPower (α - 1) (r - ρ) := by
  by_cases h : ρ < r
  · rw [positiveRadialPower, ite_eq_left (sub_pos.mpr h)]
    exact radiusMultiplier_factorization hρ hr h
  · simp only [radiusMultiplier, ite_eq_right h, positiveRadialPower,
      ite_eq_right (by linarith : ¬ 0 < r - ρ), mul_zero]

theorem hasSum_boundary_partition (a u : ℝ) (J : ℕ) :
    HasSum (fun j : ℕ => ((2 : ℝ) ^ (J + j)) ^ (-a) *
      OAI.Analysis.Fourier.BochnerRiesz.positiveDyadicPower a ((2 : ℝ) ^ (J + j) * u))
      (positiveRadialPower a u * OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ J * u)) := by
  by_cases hu : 0 < u
  · simpa only [positiveRadialPower, ite_eq_left hu] using
      OAI.Analysis.Fourier.BochnerRiesz.hasSum_dyadicPower_positive a hu J
  · have he (j : ℕ) : OAI.Analysis.Fourier.BochnerRiesz.positiveDyadicPower a ((2 : ℝ) ^ (J + j) * u) = 0 := by
      apply ite_eq_right
      exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hu))
    simp only [he, mul_zero, positiveRadialPower, ite_eq_right hu, zero_mul]
    exact hasSum_zero

theorem amplitude_times_boundary_factor {α ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (a : ℂ)
    (ha : 1 / 2 ≤ ρ → ρ ≤ 2 →
      a = (2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1) : ℝ)) :
    a * (positiveRadialPower (α - 1) (r - ρ) *
      OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ρ)) : ℝ) =
      (radiusMultiplier α ρ r : ℂ) *
        (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ρ)) : ℂ) := by
  by_cases hc : OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ρ)) = 0
  · simp only [hc, mul_zero, Complex.ofReal_zero]
  by_cases hρr : ρ < r
  · have hs : r - ρ < 1 / 2 := by
      by_contra h
      apply hc
      apply OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.zero_of_le_dist
      simp only [OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff, Real.dist_eq, sub_zero]
      exact (show 2 ≤ 4 * (r - ρ) by linarith).trans (le_abs_self _)
    rw [ha (by linarith) (by linarith), radiusMultiplier_eq_positiveRadialPower hρ (by linarith)]
    simp only [Complex.ofReal_mul]
    ring
  · simp only [radiusMultiplier, ite_eq_right hρr, positiveRadialPower,
      ite_eq_right (by linarith : ¬ 0 < r - ρ), zero_mul, Complex.ofReal_zero, mul_zero]

theorem hasSum_radiusMultiplier_boundary {α ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (a : ℂ)
    (ha : 1 / 2 ≤ ρ → ρ ≤ 2 →
      a = (2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1) : ℝ)) :
    HasSum (fun j : ℕ =>
      Complex.ofReal (((2 : ℝ) ^ (2 + j)) ^ (-(α - 1))) * a *
        OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1) ((2 : ℝ) ^ (2 + j) * (r - ρ)))
      ((radiusMultiplier α ρ r : ℂ) *
        (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ρ)) : ℂ)) := by
  have H := (Complex.hasSum_ofReal.mpr (hasSum_boundary_partition (α - 1) (r - ρ) 2)).mul_left a
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at H
  rw [amplitude_times_boundary_factor hρ hr1 hr2 a ha] at H
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  ext j
  rw [OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile_apply, Complex.ofReal_mul]
  ring

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Exact finite boundary partitions, with a uniform integrable majorant
for passage through the inverse Fourier integral. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

theorem boundary_partition_partial_sum (a u : ℝ) (J N : ℕ) :
    (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-a) *
      OAI.Analysis.Fourier.BochnerRiesz.positiveDyadicPower a ((2 : ℝ) ^ (J + j) * u)) =
      positiveRadialPower a u *
        (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ J * u) -
          OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ (J + N) * u)) := by
  by_cases hu : 0 < u
  · simpa only [positiveRadialPower, ite_eq_left hu] using
      OAI.Analysis.Fourier.BochnerRiesz.dyadicPower_partial_sum a hu J N
  · have he (j : ℕ) : OAI.Analysis.Fourier.BochnerRiesz.positiveDyadicPower a ((2 : ℝ) ^ (J + j) * u) = 0 := by
      apply ite_eq_right
      exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hu))
    simp only [he, mul_zero, Finset.sum_const_zero, positiveRadialPower, ite_eq_right hu, zero_mul]

theorem amplitude_times_boundary_factor_scaled {α ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (a : ℂ)
    (ha : 1 / 2 ≤ ρ → ρ ≤ 2 →
      a = (2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1) : ℝ))
    {J : ℕ} (hJ : 2 ≤ J) :
    a * (positiveRadialPower (α - 1) (r - ρ) *
      OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ J * (r - ρ)) : ℝ) =
      (radiusMultiplier α ρ r : ℂ) *
        (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ J * (r - ρ)) : ℂ) := by
  by_cases hc : OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ J * (r - ρ)) = 0
  · simp only [hc, mul_zero, Complex.ofReal_zero]
  by_cases hρr : ρ < r
  · have hpow : (4 : ℝ) ≤ 2 ^ J := by
      exact (by norm_num : (4 : ℝ) = 2 ^ (2 : ℕ)).le.trans
        (pow_le_pow_right₀ (by norm_num) hJ)
    have hs : r - ρ < 1 / 2 := by
      by_contra h
      apply hc
      apply OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.zero_of_le_dist
      simp only [OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff, Real.dist_eq, sub_zero]
      exact (show 2 ≤ (2 : ℝ) ^ J * (r - ρ) by nlinarith).trans (le_abs_self _)
    rw [ha (by linarith) (by linarith), radiusMultiplier_eq_positiveRadialPower hρ (by linarith)]
    simp only [Complex.ofReal_mul]
    ring
  · simp only [radiusMultiplier, ite_eq_right hρr, positiveRadialPower,
      ite_eq_right (by linarith : ¬ 0 < r - ρ), zero_mul, Complex.ofReal_zero, mul_zero]

theorem radiusMultiplier_boundary_partial_sum {α ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (a : ℂ)
    (ha : 1 / 2 ≤ ρ → ρ ≤ 2 →
      a = (2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1) : ℝ))
    {J : ℕ} (hJ : 2 ≤ J) (N : ℕ) :
    (∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-(α - 1))) * a *
      OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1) ((2 : ℝ) ^ (J + j) * (r - ρ))) =
      (radiusMultiplier α ρ r : ℂ) *
        ((OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ J * (r - ρ)) : ℂ) -
          (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ (J + N) * (r - ρ)) : ℂ)) := by
  have he : (∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-(α - 1))) * a *
      OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1) ((2 : ℝ) ^ (J + j) * (r - ρ))) =
      a * ((∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-(α - 1)) *
        OAI.Analysis.Fourier.BochnerRiesz.positiveDyadicPower (α - 1) ((2 : ℝ) ^ (J + j) * (r - ρ))) : ℝ) := by
    simp only [Complex.ofReal_sum, Finset.mul_sum, OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile_apply,
      Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he, boundary_partition_partial_sum, mul_sub, Complex.ofReal_sub, mul_sub,
    amplitude_times_boundary_factor_scaled hρ hr1 hr2 a ha hJ,
    amplitude_times_boundary_factor_scaled hρ hr1 hr2 a ha (show 2 ≤ J + N by omega)]
  ring

theorem norm_radiusMultiplier_boundary_partial_sum {α ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (a : ℂ)
    (ha : 1 / 2 ≤ ρ → ρ ≤ 2 →
      a = (2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1) : ℝ))
    {J : ℕ} (hJ : 2 ≤ J) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-(α - 1))) * a *
      OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1) ((2 : ℝ) ^ (J + j) * (r - ρ))‖ ≤
      ‖(radiusMultiplier α ρ r : ℂ)‖ := by
  rw [radiusMultiplier_boundary_partial_sum hρ hr1 hr2 a ha hJ, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ J * (r - ρ)) :=
    OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.nonneg
  have h1 : OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ J * (r - ρ)) ≤ 1 :=
    OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.le_one
  have h0' : 0 ≤ OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ (J + N) * (r - ρ)) :=
    OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.nonneg
  have h1' : OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff ((2 : ℝ) ^ (J + N) * (r - ρ)) ≤ 1 :=
    OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

private theorem ennreal_rpow_iSup {ι : Sort*} (a : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, a i) ^ p = ⨆ i, a i ^ p :=
  (ENNReal.orderIsoRpow p hp).map_iSup a

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Monotone convergence for the extended `Lᵖ` norm of nonnegative functions. -/
theorem ennreal_eLpNorm_iSup {f : ℕ → X → ℝ≥0∞} (hf : ∀ j, Measurable (f j))
    (hmono : Monotone f) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => ⨆ j, f j x) (ENNReal.ofReal p) μ =
      ⨆ j, eLpNorm (f j) (ENNReal.ofReal p) μ := by
  have hm : Measurable (fun x => ⨆ j, f j x) := Measurable.iSup hf
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity : ENNReal.ofReal p ≠ 0)
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, enorm_eq_self]
  simp_rw [ennreal_rpow_iSup _ hp]
  rw [lintegral_iSup (fun j => (hf j).pow_const p)
    (fun i j hij x => ENNReal.rpow_le_rpow (hmono hij x) hp.le),
    ennreal_rpow_iSup _ (one_div_pos.mpr hp)]

/-- Infinite triangle inequality in `Lᵖ` for the nonnegative shell envelopes
used by the square-function proof. No prior finiteness is assumed. -/
theorem ennreal_eLpNorm_tsum_le {f : ℕ → X → ℝ≥0∞} (hf : ∀ j, Measurable (f j))
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑' j, f j x) (ENNReal.ofReal p) μ ≤
      ∑' j, eLpNorm (f j) (ENNReal.ofReal p) μ := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have he : (fun x => ∑' j, f j x) =
      (fun x => ⨆ N : ℕ, ∑ j ∈ Finset.range N, f j x) := by
    funext x
    exact ENNReal.tsum_eq_iSup_nat
  rw [he, ennreal_eLpNorm_iSup]
  · apply iSup_le
    intro N
    have h := eLpNorm_sum_le (hfs := fun _ _ => by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (μ := μ) (f := f) (s := Finset.range N)
      (p := ENNReal.ofReal p) (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    have hs : (fun x => ∑ j ∈ Finset.range N, f j x) = ∑ j ∈ Finset.range N, f j := by
      funext x
      simp
    rw [hs]
    exact h.trans (ENNReal.sum_le_tsum (Finset.range N))
  · intro N
    exact Finset.measurable_sum _ (fun j hj => hf j)
  · intro i j hij x
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  · exact hp₀

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
/-! Dyadic shell widths and the summable numerical losses at the strict
Stein threshold. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

noncomputable def dyadicShellWidth (J j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((J + j : ℕ) : ℝ))

theorem dyadicShellWidth_pos (J j : ℕ) : 0 < dyadicShellWidth J j :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem dyadicShellWidth_le_one (J j : ℕ) : dyadicShellWidth J j ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))

theorem inv_dyadicShellWidth (J j : ℕ) :
    (dyadicShellWidth J j)⁻¹ = (2 : ℝ) ^ (J + j) := by
  rw [dyadicShellWidth, Real.rpow_neg (by norm_num), inv_inv, Real.rpow_natCast]

theorem rpow_dyadicShellWidth (J j : ℕ) (d : ℝ) :
    dyadicShellWidth J j ^ d = (2 : ℝ) ^ (-((J + j : ℕ) : ℝ) * d) := by
  rw [dyadicShellWidth, ← Real.rpow_mul (by norm_num)]

theorem log_one_div_dyadicShellWidth (J j : ℕ) :
    Real.log (1 / dyadicShellWidth J j) = ((J + j : ℕ) : ℝ) * Real.log 2 := by
  rw [one_div, inv_dyadicShellWidth, Real.log_pow]

theorem summable_dyadicShellWidth_log {d θ : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ) (J : ℕ) :
    Summable (fun j : ℕ => dyadicShellWidth J j ^ d *
      (1 + Real.log (1 / dyadicShellWidth J j)) ^ θ) := by
  have hs := (summable_nat_add_iff (f := fun j : ℕ =>
    (2 : ℝ) ^ (-(j : ℝ) * d) * (1 + (j : ℝ)) ^ θ) J).2 (summable_shell_weights hd θ)
  have hmajor : Summable (fun j : ℕ => (2 : ℝ) ^ (-((J + j : ℕ) : ℝ) * d) *
      (1 + ((J + j : ℕ) : ℝ)) ^ θ) := by
    simpa only [Nat.add_comm] using hs
  apply Summable.of_nonneg_of_le (fun j => by
    apply mul_nonneg (Real.rpow_nonneg (dyadicShellWidth_pos J j).le _)
    apply Real.rpow_nonneg
    have h := Real.log_nonneg ((one_le_div (dyadicShellWidth_pos J j)).mpr
      (dyadicShellWidth_le_one J j))
    linarith) _ hmajor
  intro j
  rw [rpow_dyadicShellWidth, log_one_div_dyadicShellWidth]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow _ _ hθ
  · have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  · have hlog : Real.log 2 ≤ 1 := by
      convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) (J + j)]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Weighted time integration into a spatial square norm. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

theorem eLpNorm_of_weighted_time_square_domination {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hκone : ∀ t, κ t ≤ 1)
    {F : Space n × ℝ → ℂ} (hF : Measurable F) {T : Space n → ℝ}
    (hT : AEStronglyMeasurable T volume) {A : ℝ≥0∞}
    (hdom : ∀ x, ‖T x‖ₑ ^ (2 : ℝ) ≤ A ^ (2 : ℝ) * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) :
    eLpNorm T (ENNReal.ofReal p) volume ≤
      A * (∫⁻ t : ℝ, κ t) ^ (1 / 2 - 1 / p) *
        eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := by
  have hp0 : 0 < p := by linarith
  have hhalf : 0 ≤ p / 2 := by positivity
  have hp2 : (2 : ℝ) * (p / 2) = p := by ring
  have hpoint (x : Space n) : ‖T x‖ₑ ^ p ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
    calc
      _ = (‖T x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by rw [← ENNReal.rpow_mul, hp2]
      _ ≤ (A ^ (2 : ℝ) * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
        ENNReal.rpow_le_rpow (hdom x) hhalf
      _ = A ^ p * (∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ← ENNReal.rpow_mul, hp2]
      _ ≤ A ^ p * ((∫⁻ t : ℝ, κ t) ^ (p / 2 - 1) *
          ∫⁻ t : ℝ, κ t * (‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := by
        apply mul_le_mul' le_rfl
        exact OAI.Analysis.Fourier.WavePackets.lintegral_weighted_rpow_le hκ
          ((hF.comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2) (by linarith)
      _ = _ := by simp only [← ENNReal.rpow_mul, hp2, mul_assoc]
  have hi : (∫⁻ x : Space n, ‖T x‖ₑ ^ p) ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume := by
    calc
      _ ≤ ∫⁻ x : Space n, (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := lintegral_mono hpoint
      _ = (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
        apply lintegral_const_mul''
        exact ((hκ.comp measurable_snd).mul (hF.enorm.pow_const p)).lintegral_prod_right.aemeasurable
      _ ≤ (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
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
    _ ≤ ((A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul]
      congr 2
      field_simp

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

def scaledWeightedTimeFunction {n : ℕ} (M R : ℝ) (F : Space n × ℝ → ℂ)
    (z : Space n × ℝ) : ℂ := (1 + |z.2 / R|) ^ (-M) • F z

theorem continuous_scaledWeightedTimeFunction {n : ℕ} (M R : ℝ) {F : Space n × ℝ → ℂ}
    (hF : Continuous F) : Continuous (scaledWeightedTimeFunction M R F) := by
  change Continuous ((fun z : Space n × ℝ ↦ (1 + |z.2 / R|) ^ (-M)) • F)
  apply Continuous.smul _ hF
  apply Continuous.rpow_const (by fun_prop)
  intro z
  exact Or.inl (by positivity)

/-- Arbitrary time-scale version of the all-time annular local-smoothing
bound. In shell applications `h=1` and `R=δ⁻¹`. -/
theorem localSmoothing_weighted_time_scale (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h R : ℝ, 0 < h → h ≤ R →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      MemLp (scaledWeightedTimeFunction M R (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (scaledWeightedTimeFunction M R (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * R ^ (1 / p) * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_weighted_all_time hls hn hχ hc hzero hp hε hM
  refine ⟨C, hC, ?_⟩
  intro h R hh hhr f hcut
  have hR : 0 < R := lt_of_lt_of_le hh hhr
  let g := schwartzDilate R hR.ne' f
  have hcutg : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ ≠ 0 → χ ((h / R) • ξ) = 1 := by
    intro ξ hξ
    have hnz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (R⁻¹ • ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (R • x)) ξ = 0
      rw [angularFourier_dilate f hR, hz, smul_zero]
    simpa only [smul_smul, div_eq_mul_inv] using hcut (R⁻¹ • ξ) hnz
  have hg := (hb (h / R) (div_pos hh hR) ((div_le_one hR).mpr hhr) g hcutg).2
  let F : Space n × ℝ → ℂ := scaledWeightedTimeFunction M R
    (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
  have hF : Continuous F := continuous_scaledWeightedTimeFunction M R (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)
  have heq : weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 g z.1) =
      (fun z : Space n × ℝ ↦ F (R • z.1, R * z.2)) := by
    funext z
    change (1 + |z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (fun x ↦ f (R • x)) z.1 = _
    rw [halfWaveIntegral_dilate f hR]
    simp [F, scaledWeightedTimeFunction, mul_div_cancel_left₀ _ hR.ne']
  rw [heq, eLpNorm_spacetime_dilate_univ F hF.measurable _ hR,
    eLpNorm_schwartzDilate f _ hR] at hg
  simp only [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] at hg
  let D : ℝ≥0∞ := ENNReal.ofReal ((R ^ (n + 1))⁻¹) ^ (1 / p)
  have hD : D ≠ 0 := by dsimp [D] <;> positivity
  have hDt : D ≠ ⊤ := by dsimp [D]; finiteness
  have H : eLpNorm F (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * R ^ (1 / p) * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    apply (ENNReal.mul_le_mul_iff_right hD hDt).mp
    calc
      _ ≤ ENNReal.ofReal (C * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
          (ENNReal.ofReal ((R ^ n)⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) := hg
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hR.le _)),
          ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le]
        rw [← spacetime_dilation_factor hR (1 / p)]
        dsimp [D]
        ac_rfl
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

/-- The time scale dual to a shell of thickness `δ`. The frequency support
is in a fixed annulus, so the only loss is `δ^(-σ-1/p)`. -/
theorem localSmoothing_shell_time (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ ξ = 1) →
      MemLp (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * δ ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - 1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_weighted_time_scale hls hn hχ hc hzero hp hε hM
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone f hcut
  have hR : (1 : ℝ) ≤ δ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hδ).mpr (by simpa using hδone)
  have H := hb 1 δ⁻¹ zero_lt_one hR f (by simpa only [one_smul] using hcut)
  have heq : scaledWeightedTimeFunction M δ⁻¹ (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) =
      (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) := by
    funext z
    simp [scaledWeightedTimeFunction, div_inv_eq_mul, mul_comm]
  have hpow : C * (δ⁻¹) ^ (1 / p) * (1 / δ⁻¹) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) =
      C * δ ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - 1 / p) := by
    rw [one_div (δ⁻¹), inv_inv, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
    rw [mul_assoc, ← Real.rpow_add hδ]
    congr 2
    ring
  simpa only [heq, hpow] using H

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

noncomputable def thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ :=
  (eLpNorm (thinShellCycles φ δ f x) 2 volume).toReal

theorem enorm_thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ = eLpNorm (thinShellCycles φ δ f x) 2 volume := by
  rw [thinShellSquareNorm, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (memLp_thinShellCycles φ hδ f x).eLpNorm_ne_top]

theorem eLpNorm_two_rpow {g : ℝ → ℂ} (hg : Measurable g) :
    eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  change ((∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
  rw [← ENNReal.rpow_mul]
  norm_num

theorem measurable_slice_eLpNorm_two {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Measurable F) :
    Measurable (fun x => eLpNorm (fun t => F (x, t)) 2 volume) := by
  have he : (fun x => eLpNorm (fun t => F (x, t)) 2 volume) =
      fun x => (∫⁻ t : ℝ, ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    funext x
    have hs : Measurable (fun t : ℝ => F (x, t)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  rw [he]
  exact (hF.enorm.pow_const (2 : ℝ)).lintegral_prod_right.pow_const _

theorem measurable_thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    Measurable (thinShellSquareNorm φ δ f) := by
  have hF : Measurable (fun z : Space n × ℝ =>
      (𝓕 φ : SchwartzMap ℝ ℂ) (δ * z.2) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
      (measurable_const.mul measurable_snd)).mul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  have he : thinShellSquareNorm φ δ f = fun x => (ENNReal.ofReal δ *
      eLpNorm (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) 2 volume).toReal := by
    funext x
    rw [thinShellSquareNorm, thinShellCycles_radius_L2_identity φ hδ f x]
  rw [he]
  exact ((measurable_slice_eLpNorm_two hF).const_mul _).ennreal_toReal

theorem lintegral_timeDensity_dilate {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) =
      ENNReal.ofReal δ⁻¹ * ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity t := by
  have hm : Measure.map (fun t : ℝ => δ * t) volume = ENNReal.ofReal δ⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hδ)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hδ.ne'
  have hd : Measurable (fun t : ℝ => δ * t) := measurable_const.mul measurable_id
  have hh := lintegral_map' (μ := (volume : Measure ℝ))
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.aemeasurable hd.aemeasurable
  rw [hm, lintegral_smul_measure] at hh
  exact hh.symm

theorem thinShellSquareNorm_sq {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal δ ^ (2 : ℝ) *
      ∫⁻ t : ℝ, ‖(𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
  rw [enorm_thinShellSquareNorm φ hδ f x, thinShellCycles_radius_L2_identity φ hδ f x,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), eLpNorm_two_rpow]
  exact ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
    (measurable_const.mul measurable_id)).mul (OAI.Analysis.Fourier.BochnerRiesz.continuous_time_halfWave f x).measurable

theorem thinShell_square_decay_domination {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ A M : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A)
    (hφ : ∀ t : ℝ, ‖(𝓕 φ : SchwartzMap ℝ ℂ) t‖ ≤
      A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M))
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (δ * A) ^ (2 : ℝ) * ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) *
        ‖(1 + |δ * t|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
  let F := fun t : ℝ => (1 + |δ * t|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x
  have hFm : Measurable F := by
    have hw : Continuous (fun t : ℝ => (1 + |δ * t|) ^ (-M)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro t
      left
      positivity
    exact hw.measurable.smul (OAI.Analysis.Fourier.BochnerRiesz.continuous_time_halfWave f x).measurable
  have hk : Measurable (fun t : ℝ => OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) :=
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.comp (measurable_const.mul measurable_id)
  have hpoint (t : ℝ) : ‖(𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal A ^ (2 : ℝ) * (OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ)) := by
    let κ := OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)
    let w := (1 + |δ * t|) ^ (-M)
    have hw : 0 ≤ w := Real.rpow_nonneg (by positivity) _
    have hcoeff : ‖(𝓕 φ) (δ * t)‖ₑ ≤ ENNReal.ofReal A * κ * ENNReal.ofReal w := by
      have h := ENNReal.ofReal_le_ofReal (hφ (δ * t))
      rw [ofReal_norm, ENNReal.ofReal_mul (mul_nonneg hA (by positivity)), ENNReal.ofReal_mul hA] at h
      exact h
    have hκ : κ ^ (2 : ℝ) ≤ κ := by
      rw [ENNReal.rpow_two, pow_two]
      simpa only [κ, mul_one] using mul_le_mul_right (OAI.Analysis.Fourier.BochnerRiesz.timeDensity_le_one (δ * t)) κ
    have hFsq : ‖F t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal w ^ (2 : ℝ) *
        ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
      rw [show F t = w • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x from rfl, enorm_smul,
        Real.enorm_eq_ofReal hw, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = ‖(𝓕 φ) (δ * t)‖ₑ ^ (2 : ℝ) * ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
        rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (ENNReal.ofReal A * κ * ENNReal.ofReal w) ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) :=
        mul_le_mul_left (ENNReal.rpow_le_rpow hcoeff (by norm_num)) _
      _ = ENNReal.ofReal A ^ (2 : ℝ) * (κ ^ (2 : ℝ) * (ENNReal.ofReal w ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ))) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        ac_rfl
      _ ≤ ENNReal.ofReal A ^ (2 : ℝ) * (κ * (ENNReal.ofReal w ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ))) :=
        mul_le_mul_right (mul_le_mul_left hκ _) _
      _ = _ := by rw [hFsq]
  rw [thinShellSquareNorm_sq φ hδ f x, ENNReal.ofReal_mul hδ.le,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hi := lintegral_mono (μ := (volume : Measure ℝ)) hpoint
  have hconst : (∫⁻ t : ℝ, ENNReal.ofReal A ^ (2 : ℝ) *
      (OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ))) =
      ENNReal.ofReal A ^ (2 : ℝ) * ∫⁻ t : ℝ,
        OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ) :=
    lintegral_const_mul _ (hk.mul (hFm.enorm.pow_const (2 : ℝ)))
  rw [hconst] at hi
  simpa only [F, mul_assoc] using mul_le_mul_right hi (ENNReal.ofReal δ ^ (2 : ℝ))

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

theorem shell_time_factor {δ A C p σ : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hp : 2 ≤ p) (D : ℝ≥0∞) :
    (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
        ENNReal.ofReal (C * δ ^ (-σ - 1 / p)) =
      (ENNReal.ofReal (A * C) * D ^ (1 / 2 - 1 / p)) *
        ENNReal.ofReal (δ ^ (1 / 2 - σ)) := by
  let θ : ℝ := 1 / 2 - 1 / p
  have hθ : 0 ≤ θ := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    dsimp only [θ]
    linarith
  have he : δ * A * δ ^ (-θ) * (C * δ ^ (-σ - 1 / p)) = (A * C) * δ ^ (1 / 2 - σ) := by
    calc
      _ = (A * C) * (δ ^ (1 : ℝ) * δ ^ (-θ) * δ ^ (-σ - 1 / p)) := by rw [Real.rpow_one]; ring
      _ = (A * C) * δ ^ ((1 : ℝ) + (-θ) + (-σ - 1 / p)) := by rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      _ = _ := by congr 2; dsimp only [θ] <;> ring
  change (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ θ) *
    ENNReal.ofReal (C * δ ^ (-σ - 1 / p)) = _
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ,
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hδ), Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
  calc
    _ = (ENNReal.ofReal (δ * A) * ENNReal.ofReal (δ ^ (-θ)) *
        ENNReal.ofReal (C * δ ^ (-σ - 1 / p))) * D ^ θ := by ac_rfl
    _ = ENNReal.ofReal (δ * A * δ ^ (-θ) * (C * δ ^ (-σ - 1 / p))) * D ^ θ := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hδ.le hA) (Real.rpow_nonneg hδ.le _)),
        ENNReal.ofReal_mul (mul_nonneg hδ.le hA)]
    _ = _ := by rw [he, ENNReal.ofReal_mul (mul_nonneg hA hC)]; ac_rfl

set_option maxHeartbeats 1000000 in
/-- The actual all-radius shell operator maps an annular input into
`Lᵖ_x L²_s` with the gain `δ^(1/2-σ)`, where `σ=s_+(p)+ε`.
All auxiliary time weights have been eliminated from this statement. -/
theorem localSmoothing_thinShell_mixed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ ξ = 1) →
      MemLp (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  let σ := OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε
  let M := 1 / p + σ + 1
  have hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M := by dsimp only [M, σ] <;> linarith
  obtain ⟨C₀, hC₀, htime⟩ := OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_shell_time hls hn hχ hc hzero hp hε hM
  obtain ⟨A, hA, hdec⟩ := OAI.Analysis.Fourier.BochnerRiesz.schwartz_time_decay (𝓕 φ : SchwartzMap ℝ ℂ) M
  let D := ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity t
  let C := ENNReal.ofReal (A * C₀) * D ^ (1 / 2 - 1 / p)
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    linarith
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hθ OAI.Analysis.Fourier.BochnerRiesz.lintegral_timeDensity_lt_top.ne)
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone f hcut
  let F := fun z : Space n × ℝ => (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1
  have hF : Measurable F := by
    have hw : Continuous (fun z : Space n × ℝ => (1 + |δ * z.2|) ^ (-M)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro z
      left
      positivity
    exact hw.measurable.smul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  have hk : Measurable (fun t : ℝ => OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) :=
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.comp (measurable_const.mul measurable_id)
  have hs := eLpNorm_of_weighted_time_square_domination hp hk
    (fun t => OAI.Analysis.Fourier.BochnerRiesz.timeDensity_le_one (δ * t)) hF
    (measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable
    (thinShell_square_decay_domination φ hδ hA.le hdec f)
  rw [lintegral_timeDensity_dilate hδ] at hs
  have ht := (htime δ hδ hδone f hcut).2
  have hnorm : eLpNorm (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ≤
      (C * ENNReal.ofReal (δ ^ (1 / 2 - σ))) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
          eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := hs
      _ ≤ (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
          (ENNReal.ofReal (C₀ * δ ^ (-σ - 1 / p)) * eLpNorm f (ENNReal.ofReal p) volume) :=
        mul_le_mul_right ht _
      _ = _ := by rw [← mul_assoc, shell_time_factor hδ hA.le hC₀.le hp D]
  refine ⟨⟨(measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable, ?_⟩, hnorm⟩
  exact hnorm.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top)
    (show eLpNorm f (ENNReal.ofReal p) volume < ⊤ from by
      have h := SchwartzMap.memLp f (ENNReal.ofReal p) (volume : Measure (Space n))
      exact h.2))

end OAI.Analysis.Fourier.SquareFunction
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

theorem localSmoothing_projected_thinShell_mixed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzero : (0 : Space n) ∉ tsupport ψ)
    (hcut : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (thinShellSquareNorm φ δ (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f))
        (ENNReal.ofReal p) volume ∧
      eLpNorm (thinShellSquareNorm φ δ (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f))
        (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbase⟩ := localSmoothing_thinShell_mixed hls hn hψ hcψ hzero φ hp hε
  obtain ⟨A, hA, hproj⟩ := OAI.Analysis.Fourier.BochnerRiesz.annularProject_uniform_bound hχ hcχ
  refine ⟨C * ENNReal.ofReal A, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, ?_⟩
  intro δ hδ hδone f
  have hs : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f) ξ ≠ 0 → ψ ξ = 1 := by
    simpa only [one_smul] using OAI.Analysis.Fourier.BochnerRiesz.annularProject_support_cutoff hχ hcχ
      (by norm_num : (0 : ℝ) < 1) f hcut
  have hb := hbase δ hδ hδone (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f) hs
  refine ⟨hb.1, hb.2.trans ?_⟩
  have hpone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hnorm := hproj 1 (by norm_num) f (ENNReal.ofReal p) hpone ENNReal.ofReal_ne_top
  calc
    _ ≤ (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
        (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := mul_le_mul_right hnorm _
    _ = _ := by ac_rfl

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

theorem eLpNorm_two_rpow_general {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] (μ : Measure X) {g : X → H}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  change ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
  rw [← ENNReal.rpow_mul]
  norm_num

theorem lintegral_dilate_real (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ t : ℝ, g (δ * t)) = ENNReal.ofReal δ⁻¹ * ∫⁻ t : ℝ, g t := by
  have hm : Measure.map (fun t : ℝ => δ * t) volume = ENNReal.ofReal δ⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hδ)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hδ.ne'
  have hd : Measurable (fun t : ℝ => δ * t) := measurable_const.mul measurable_id
  have hh := lintegral_map' (μ := (volume : Measure ℝ)) hg.aemeasurable hd.aemeasurable
  rw [hm, lintegral_smul_measure] at hh
  exact hh.symm

theorem lintegral_enorm_two_eq_ofReal_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] {μ : Measure X} {g : X → H} (hg : MemLp g 2 μ) :
    (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg ‖g x‖)]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

theorem halfWaveIntegral_lintegral_two {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ)) =
      eLpNorm f 2 volume ^ (2 : ℝ) := by
  rw [lintegral_enorm_two_eq_ofReal_integral (OAI.Analysis.Fourier.Wave.memLp_halfWaveIntegral_two t f),
    OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy t f, eLpNorm_two_rpow_general volume f.continuous.aestronglyMeasurable]
  exact (lintegral_enorm_two_eq_ofReal_integral (μ := volume) (f.memLp 2)).symm

theorem weighted_energy_of_slice_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (w : ℝ → ℂ) (hw : Measurable w)
    (F : X × ℝ → ℂ) (hF : Measurable F) (B : ℝ≥0∞)
    (hB : ∀ t, (∫⁻ x, ‖F (x, t)‖ₑ ^ (2 : ℝ) ∂μ) = B) :
    (∫⁻ x, (∫⁻ t : ℝ, ‖w t * F (x, t)‖ₑ ^ (2 : ℝ)) ∂μ) =
      (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) * B := by
  have hm : Measurable (fun z : X × ℝ => w z.2 * F z) :=
    (hw.comp measurable_snd).mul hF
  rw [lintegral_lintegral_swap (hm.enorm.pow_const (2 : ℝ)).aemeasurable]
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hi (t : ℝ) : (∫⁻ x, ‖w t‖ₑ ^ (2 : ℝ) * ‖F (x, t)‖ₑ ^ (2 : ℝ) ∂μ) =
      ‖w t‖ₑ ^ (2 : ℝ) * B := by
    have ht : Measurable (fun x : X => F (x, t)) := hF.comp (measurable_id.prodMk measurable_const)
    exact (lintegral_const_mul _ (ht.enorm.pow_const (2 : ℝ))).trans
      (congrArg (fun z => ‖w t‖ₑ ^ (2 : ℝ) * z) (hB t))
  simp_rw [hi]
  exact lintegral_mul_const _ (hw.enorm.pow_const (2 : ℝ))

theorem weighted_halfWave_energy {n : ℕ} (w : ℝ → ℂ) (hw : Measurable w)
    (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ t : ℝ, ‖w t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ)) =
      (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) * eLpNorm f 2 volume ^ (2 : ℝ) :=
  weighted_energy_of_slice_energy volume w hw (fun z => OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
    (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable _ (fun t => halfWaveIntegral_lintegral_two t f)

theorem thinShellSquareNorm_energy {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal δ * eLpNorm φ 2 volume ^ (2 : ℝ) * eLpNorm f 2 volume ^ (2 : ℝ) := by
  let w : ℝ → ℂ := fun t => (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)
  have hw : Measurable w := (𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
    (measurable_const.mul measurable_id)
  have hm : Measurable (fun z : Space n × ℝ => w z.2 * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    (hw.comp measurable_snd).mul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  simp_rw [thinShellSquareNorm_sq φ hδ f]
  rw [lintegral_const_mul _ (hm.enorm.pow_const (2 : ℝ)).lintegral_prod_right]
  rw [weighted_halfWave_energy w hw f]
  have hwt : (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal δ⁻¹ * eLpNorm φ 2 volume ^ (2 : ℝ) := by
    rw [show (fun t => ‖w t‖ₑ ^ (2 : ℝ)) =
      (fun t => ‖(𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)‖ₑ ^ (2 : ℝ)) from rfl]
    rw [lintegral_dilate_real _ ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.enorm.pow_const (2 : ℝ)) hδ,
      ← eLpNorm_two_rpow_general volume (𝓕 φ : SchwartzMap ℝ ℂ).continuous.aestronglyMeasurable,
      SchwartzMap.fourier_coe, eLpNorm_fourier_line φ.integrable (φ.memLp 2)]
  rw [hwt]
  have hc : ENNReal.ofReal δ ^ (2 : ℝ) * ENNReal.ofReal δ⁻¹ = ENNReal.ofReal δ := by
    rw [ENNReal.rpow_two, pow_two, ← ENNReal.ofReal_mul hδ.le,
      ← ENNReal.ofReal_mul (mul_nonneg hδ.le hδ.le), mul_inv_cancel_right₀ hδ.ne']
  calc
    _ = (ENNReal.ofReal δ ^ (2 : ℝ) * ENNReal.ofReal δ⁻¹) *
        eLpNorm φ 2 volume ^ (2 : ℝ) * eLpNorm f 2 volume ^ (2 : ℝ) := by ac_rfl
    _ = _ := by rw [hc]

theorem eLpNorm_thinShellSquareNorm_two {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (thinShellSquareNorm φ δ f) 2 volume =
      ENNReal.ofReal δ ^ (1 / 2 : ℝ) * eLpNorm φ 2 volume * eLpNorm f 2 volume := by
  have h := congrArg (fun z : ℝ≥0∞ => z ^ (1 / 2 : ℝ)) (thinShellSquareNorm_energy φ hδ f)
  rw [← eLpNorm_two_rpow_general volume (measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable,
    ← ENNReal.rpow_mul] at h
  have he : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [he, ENNReal.rpow_one] at h
  refine h.trans ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul, he, ENNReal.rpow_one]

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

noncomputable abbrev RadiusHilbert := Lp ℂ 2 radiusMeasure

noncomputable def radiusToL2 : C(RadiusInterval, ℂ) →L[ℂ] RadiusHilbert :=
  ContinuousMap.toLp 2 radiusMeasure ℂ

theorem radiusToL2_coe (f : C(RadiusInterval, ℂ)) :
    (radiusToL2 f : RadiusInterval → ℂ) =ᵐ[radiusMeasure] f :=
  ContinuousMap.coeFn_toLp radiusMeasure f

theorem enorm_radiusToL2 (f : C(RadiusInterval, ℂ)) :
    ‖radiusToL2 f‖ₑ = eLpNorm f 2 radiusMeasure := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (radiusToL2_coe f)]

theorem radiusToL2_norm_le : ‖radiusToL2‖ ≤ 1 := by
  have hm : measureUnivNNReal radiusMeasure = 1 := by
    apply ENNReal.coe_injective
    rw [coe_measureUnivNNReal, radiusMeasure_univ]
    rfl
  have h := ContinuousMap.toLp_norm_le (p := (2 : ℝ≥0∞)) (E := ℂ) radiusMeasure (𝕜 := ℂ)
  simpa only [radiusToL2, hm, NNReal.coe_one, Real.one_rpow] using h

theorem norm_radiusToL2_le (f : C(RadiusInterval, ℂ)) : ‖radiusToL2 f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖radiusToL2‖ * ‖f‖ := radiusToL2.le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right radiusToL2_norm_le (norm_nonneg _)
    _ = _ := one_mul _

theorem eLpNorm_radius_restriction (f : ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun r : RadiusInterval => f r) p radiusMeasure =
      eLpNorm f p (volume.restrict (Icc (1 : ℝ) 2)) := by
  have h := (MeasurableEmbedding.subtype_coe measurableSet_Icc).eLpNorm_map_measure
    (g := f) (p := p) (μ := radiusMeasure)
  rw [radiusMeasure, map_comap_subtype_coe measurableSet_Icc] at h
  exact h.symm

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Joint continuity in physical space and the shell radius. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform

theorem continuous_thinShellCycles_joint {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ => thinShellCycles φ δ f z.1 z.2) := by
  let B := SchwartzMap.seminorm ℝ 0 0 φ
  let G := fun (z : Space n × ℝ) (ξ : Space n) =>
    φ ((z.2 - ‖ξ‖) / δ) * (spatialPhase z.1 ξ * (𝓕 f) ξ)
  have he : (fun z : Space n × ℝ => thinShellCycles φ δ f z.1 z.2) =
      (fun z => ∫ ξ, G z ξ) := by
    funext z
    exact congrFun (thinShellCycles_eq_radiusSuperposition φ δ f z.1) z.2
  rw [he]
  have hm (z : Space n × ℝ) : AEStronglyMeasurable (G z) volume :=
    ((φ.continuous.measurable.comp
      ((measurable_const.sub continuous_norm.measurable).div_const δ)).mul
        ((continuous_spatialPhase z.1).measurable.mul (𝓕 f).continuous.measurable)).aestronglyMeasurable
  have hb (z : Space n × ℝ) (ξ : Space n) : ‖G z ξ‖ ≤ B * ‖(𝓕 f) ξ‖ := by
    simp only [G, norm_mul, norm_spatialPhase, one_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)
  have hcont (ξ : Space n) : Continuous (fun z : Space n × ℝ => G z ξ) := by
    dsimp only [G, spatialPhase]
    have hφ := φ.continuous
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => B * ‖(𝓕 f) ξ‖)
  · exact Filter.Eventually.of_forall hm
  · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall (hb z)
  · exact (𝓕 f).integrable.norm.const_mul B
  · exact Filter.Eventually.of_forall fun ξ => (hcont ξ).tendsto z

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The actual thin-shell operator with values in `L²([1,2])`. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

noncomputable def radiusCurry {X : Type*} [TopologicalSpace X]
    (F : X × ℝ → ℂ) (hF : Continuous F) (x : X) : C(RadiusInterval, ℂ) :=
  ⟨fun r => F (x, r), hF.comp (continuous_const.prodMk continuous_subtype_val)⟩

theorem continuous_radiusCurry {X : Type*} [TopologicalSpace X]
    (F : X × ℝ → ℂ) (hF : Continuous F) : Continuous (radiusCurry F hF) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : X × RadiusInterval => F (z.1, (z.2 : ℝ)))
  exact hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

noncomputable def thinShellRadiusMap {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Space n → C(RadiusInterval, ℂ) :=
  radiusCurry (fun z => thinShellCycles φ δ f z.1 z.2) (continuous_thinShellCycles_joint φ δ f)

noncomputable def thinShellHilbert {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : RadiusHilbert :=
  radiusToL2 (thinShellRadiusMap φ δ f x)

theorem enorm_thinShellHilbert {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellHilbert φ δ f x‖ₑ =
      eLpNorm (thinShellCycles φ δ f x) 2 (volume.restrict (Set.Icc (1 : ℝ) 2)) := by
  rw [thinShellHilbert, enorm_radiusToL2]
  change eLpNorm (fun r : RadiusInterval => thinShellCycles φ δ f x r) 2 radiusMeasure = _
  exact eLpNorm_radius_restriction (thinShellCycles φ δ f x) 2

theorem norm_thinShellHilbert_le_squareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellHilbert φ δ f x‖ ≤ ‖thinShellSquareNorm φ δ f x‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
  rw [ofReal_norm, ofReal_norm, enorm_thinShellSquareNorm φ hδ f x,
    enorm_thinShellHilbert]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

theorem eLpNorm_thinShellHilbert_le_squareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (thinShellHilbert φ δ f) p volume ≤
      eLpNorm (thinShellSquareNorm φ δ f) p volume := by
  apply eLpNorm_mono
  exact norm_thinShellHilbert_le_squareNorm φ hδ f

theorem thinShellHilbert_two_bound {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (thinShellHilbert φ δ f) 2 volume ≤
      ENNReal.ofReal δ ^ (1 / 2 : ℝ) * eLpNorm φ 2 volume * eLpNorm f 2 volume := by
  exact (eLpNorm_thinShellHilbert_le_squareNorm φ hδ f 2).trans_eq
    (eLpNorm_thinShellSquareNorm_two φ hδ f)

theorem localSmoothing_projected_thinShellHilbert (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzero : (0 : Space n) ∉ tsupport ψ) (hcut : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (thinShellHilbert φ δ (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f))
        (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbound⟩ := localSmoothing_projected_thinShell_mixed hls hn hχ hcχ hψ hcψ
    hzero hcut φ hp hε
  refine ⟨C, hC, fun δ hδ hδone f => ?_⟩
  exact (eLpNorm_thinShellHilbert_le_squareNorm φ hδ _ _).trans (hbound δ hδ hδone f).2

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

theorem fourierInv_continuousMap_apply {n : ℕ}
    {m : Space n → C(RadiusInterval, ℂ)} (hm : Integrable m)
    (x : Space n) (r : RadiusInterval) :
    (𝓕⁻ m x) r = 𝓕⁻ (fun ξ => m ξ r) x := by
  rw [fourierInv_eq_spatialPhase_smul, fourierInv_eq_spatialPhase_smul,
    ContinuousMap.integral_apply (integrable_spatialPhase_smul x hm)]
  rfl

noncomputable def radiusFourierKernel {n : ℕ} (m : Space n → C(RadiusInterval, ℂ))
    (x : Space n) : RadiusHilbert := radiusToL2 (𝓕⁻ m x)

theorem differentiable_fourierInv_compact {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : Space n → E} (hm : Continuous m) (hc : HasCompactSupport m) :
    Differentiable ℝ (𝓕⁻ m) := by
  have hi : Integrable m := hm.integrable_of_hasCompactSupport hc
  have hw : Integrable (fun ξ => ‖ξ‖ * ‖m ξ‖) :=
    (continuous_norm.mul hm.norm).integrable_of_hasCompactSupport hc.norm.mul_left
  have hn : Differentiable ℝ (fun x : Space n => -x) := differentiable_id.neg
  have h := (Real.differentiable_fourier hi hw).comp hn
  have he : 𝓕⁻ m = fun x => 𝓕 m (-x) := funext (Real.fourierInv_eq_fourier_neg m)
  rw [he]
  exact h

theorem differentiable_radiusFourierKernel {n : ℕ}
    {m : Space n → C(RadiusInterval, ℂ)} (hm : Continuous m) (hc : HasCompactSupport m) :
    Differentiable ℝ (radiusFourierKernel m) :=
  (radiusToL2.restrictScalars ℝ).differentiable.comp (differentiable_fourierInv_compact hm hc)

theorem norm_radiusFourierKernel_le {n : ℕ} {m : Space n → C(RadiusInterval, ℂ)}
    (hm : Integrable m) (x : Space n) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r : RadiusInterval, ‖𝓕⁻ (fun ξ => m ξ r) x‖ ≤ B) :
    ‖radiusFourierKernel m x‖ ≤ B := by
  apply (norm_radiusToL2_le _).trans
  apply (ContinuousMap.norm_le _ hB).2
  intro r
  rw [fourierInv_continuousMap_apply hm x r]
  exact hbound r

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Uniform scalar derivative estimates control the concrete radius-valued
derivative. Differentiability is established before taking these bounds. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform

theorem norm_fderiv_continuousMap_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → C(RadiusInterval, ℂ)} (hF : Differentiable ℝ F)
    (x : E) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r : RadiusInterval, ‖fderiv ℝ (fun y => F y r) x‖ ≤ B) :
    ‖fderiv ℝ F x‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hB (norm_nonneg v))).2
  intro r
  have hd : fderiv ℝ (fun y => F y r) x =
      (ContinuousMap.evalCLM ℝ r).comp (fderiv ℝ F x) :=
    (((ContinuousMap.evalCLM ℝ r : C(RadiusInterval, ℂ) →L[ℝ] ℂ)).hasFDerivAt.comp x
      (hF x).hasFDerivAt).fderiv
  have he : (fderiv ℝ (fun y => F y r) x) v = ((fderiv ℝ F x) v) r := by
    rw [hd]
    rfl
  rw [← he]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hbound r) (norm_nonneg v))

theorem norm_fderiv_radiusToL2_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → C(RadiusInterval, ℂ)} (hF : Differentiable ℝ F)
    (x : E) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r : RadiusInterval, ‖fderiv ℝ (fun y => F y r) x‖ ≤ B) :
    ‖fderiv ℝ (fun y => radiusToL2 (F y)) x‖ ≤ B := by
  have hd : fderiv ℝ (fun y => radiusToL2 (F y)) x =
      (radiusToL2.restrictScalars ℝ).comp (fderiv ℝ F x) :=
    ((radiusToL2.restrictScalars ℝ).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv
  have hn := norm_fderiv_continuousMap_le hF x hB hbound
  rw [hd]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  calc
    ‖((radiusToL2.restrictScalars ℝ).comp (fderiv ℝ F x)) v‖ ≤
        ‖(fderiv ℝ F x) v‖ := norm_radiusToL2_le _
    _ ≤ ‖fderiv ℝ F x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg v)

theorem norm_fderiv_radiusFourierKernel_le {n : ℕ}
    {m : Space n → C(RadiusInterval, ℂ)} (hm : Continuous m) (hc : HasCompactSupport m)
    (x : Space n) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r : RadiusInterval, ‖fderiv ℝ (𝓕⁻ (fun ξ => m ξ r)) x‖ ≤ B) :
    ‖fderiv ℝ (radiusFourierKernel m) x‖ ≤ B := by
  have hi : Integrable m := hm.integrable_of_hasCompactSupport hc
  apply norm_fderiv_radiusToL2_le (differentiable_fourierInv_compact hm hc) x hB
  intro r
  have he : (fun y => (𝓕⁻ m y) r) = 𝓕⁻ (fun ξ => m ξ r) :=
    funext (fun y => fourierInv_continuousMap_apply hi y r)
  rw [he]
  exact hbound r

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The actual annular thin-shell symbol and its Hilbert-valued kernel. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set

theorem continuous_shell_cutoff_symbol {n : ℕ} {χ : Space n → ℂ} (hχ : Continuous χ)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    Continuous (fun z : Space n × ℝ =>
      φ ((z.2 - ‖z.1‖) / δ) * χ ((2 * Real.pi) • z.1)) := by
  have hφ := φ.continuous
  fun_prop

noncomputable def shellCutoffSymbol {n : ℕ} (χ : Space n → ℂ) (hχ : Continuous χ)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) : Space n → C(RadiusInterval, ℂ) :=
  radiusCurry (fun z => φ ((z.2 - ‖z.1‖) / δ) * χ ((2 * Real.pi) • z.1))
    (continuous_shell_cutoff_symbol hχ φ δ)

@[simp] theorem shellCutoffSymbol_apply {n : ℕ} (χ : Space n → ℂ) (hχ : Continuous χ)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (ξ : Space n) (r : RadiusInterval) :
    shellCutoffSymbol χ hχ φ δ ξ r =
      φ (((r : ℝ) - ‖ξ‖) / δ) * χ ((2 * Real.pi) • ξ) := rfl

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

/-! The annular shell operator is convolution with its concrete
`L²([1,2])`-valued inverse-Fourier kernel. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ContDiff

theorem integrable_continuous_smul_compact {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : Space n → ℂ} {m : Space n → E} (ha : Continuous a)
    (hm : Continuous m) (hc : HasCompactSupport m) :
    Integrable (fun ξ => a ξ • m ξ) :=
  (ha.smul hm).integrable_of_hasCompactSupport hc.smul_left

theorem convolve_radiusFourierKernel {n : ℕ}
    {m : Space n → C(RadiusInterval, ℂ)} {f : Space n → ℂ}
    (hm : Integrable m) (hf : Integrable f) (x : Space n) :
    convolveKernel (radiusFourierKernel m) f x =
      radiusToL2 (𝓕⁻ (fun ξ => 𝓕 f ξ • m ξ) x) := by
  obtain ⟨hint, heq⟩ := inverseFourier_smul_eq_convolve hm hf x
  rw [heq]
  unfold convolveKernel radiusFourierKernel
  simp_rw [← radiusToL2.map_smul]
  exact radiusToL2.integral_comp_comm hint

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory Set FourierTransform Real
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end OAI.Analysis.PDE.Concentration
end
end

section
section
/-! A generic dominated-differentiation lemma, independent of matrix norm instances. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped Topology

end OAI.Analysis.Calculus.Quaternion
end
end
end

section
section
/-! Differentiation of averages over a compact parameter space. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped Topology

variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ]

end OAI.Analysis.Calculus.Quaternion
end
end
end

section
section
/-! Smoothness of finite compact averages of translates on an invariant open set. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped ContDiff Topology
variable {E F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

end OAI.Analysis.Calculus.Quaternion
end
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory Real FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform only in the real radius variable. -/
noncomputable def partialRadiusFourier (A : ℝ × E → ℂ) (η : ℝ) (ξ : E) : ℂ :=
  𝓕 (fun r : ℝ => A (r, ξ)) η

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_radius_slice {A : ℝ × E → ℂ}
    (hc : HasCompactSupport A) (ξ : E) : HasCompactSupport (fun r : ℝ => A (r, ξ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro r hr
  exact ⟨(r, ξ), subset_tsupport A hr, rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_space_slice {A : ℝ × E → ℂ}
    (hc : HasCompactSupport A) (r : ℝ) : HasCompactSupport (fun ξ : E => A (r, ξ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  intro ξ hξ
  exact ⟨(r, ξ), subset_tsupport A hξ, rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem partialRadiusFourier_reconstruction {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (s : ℝ) (ξ : E) :
    A (s, ξ) = ∫ η : ℝ,
      Complex.exp ((2 * Real.pi * s * η : ℝ) * Complex.I) * partialRadiusFourier A η ξ := by
  let f : SchwartzMap ℝ ℂ := (hasCompactSupport_radius_slice hc ξ).toSchwartzMap
    (ha.comp (contDiff_id.prodMk contDiff_const))
  have hfInv : (𝓕⁻ (𝓕 f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) = f :=
    fourierInv_fourier_eq f
  have h := congrArg (fun g : SchwartzMap ℝ ℂ => g s) hfInv
  have he : (fun η => partialRadiusFourier A η ξ) = (𝓕 f : SchwartzMap ℝ ℂ) := by
    ext η
    exact (congrFun (SchwartzMap.fourier_coe f) η).symm
  change (𝓕⁻ (𝓕 f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) s = A (s, ξ) at h
  rw [SchwartzMap.fourierInv_coe, ← he] at h
  simpa [Real.fourierInv_eq', real_inner_comm,
    RCLike.inner_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using h.symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem partialRadiusFourier_support {A : ℝ × E → ℂ} {S : Set E}
    (hS : IsClosed S) (hs : tsupport A ⊆ Set.univ ×ˢ S) (η : ℝ) :
    tsupport (partialRadiusFourier A η) ⊆ S := by
  apply closure_minimal _ hS
  intro ξ hξ
  by_contra hn
  apply hξ
  have hz : (fun r : ℝ => A (r, ξ)) = 0 := by
    funext r
    by_contra hr
    exact hn (hs (subset_tsupport A hr)).2
  simp [partialRadiusFourier, hz, Real.fourier_eq]

/-- Fubini identifies the spatial inverse transform of the radius transform
with a single ordinary Fourier transform on the Hilbert product space. -/
theorem partialRadiusFourier_inverse_eq_joint {A : ℝ × E → ℂ}
    (ha : Continuous A) (hc : HasCompactSupport A) (η : ℝ) (x : E) :
    𝓕⁻ (partialRadiusFourier A η) x =
      𝓕 (fun z : WithLp 2 (ℝ × E) => A (WithLp.ofLp z)) (WithLp.toLp 2 (η, -x)) := by
  let F : ℝ × E → ℂ := fun p =>
    Complex.exp ((-2 * Real.pi * p.1 * η : ℝ) * Complex.I) *
      (Complex.exp ((2 * Real.pi * inner ℝ p.2 x : ℝ) * Complex.I) * A p)
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hFs : HasCompactSupport F := hc.mul_left.mul_left
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport hFs
  have hjoint :
      𝓕 (fun z : WithLp 2 (ℝ × E) => A (WithLp.ofLp z)) (WithLp.toLp 2 (η, -x)) =
        ∫ p : ℝ × E, F p := by
    rw [Real.fourier_eq']
    have he (z : WithLp 2 (ℝ × E)) :
        Complex.exp ((-2 * Real.pi * inner ℝ z (WithLp.toLp 2 (η, -x)) : ℝ) * Complex.I) •
            A (WithLp.ofLp z) = F (WithLp.ofLp z) := by
      simp only [WithLp.prod_inner_apply, inner_neg_right,
        RCLike.inner_apply, conj_trivial, smul_eq_mul, F]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [he]
    exact (WithLp.volume_preserving_ofLp ℝ E).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × E)).symm.measurableEmbedding F
  rw [hjoint, Measure.volume_eq_prod, integral_prod_symm _ hFi]
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [partialRadiusFourier, Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [RCLike.inner_apply, conj_trivial, F]
  ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem schwartz_hilbert_product_decay (K : SchwartzMap (WithLp 2 (ℝ × E)) ℂ)
    (a b : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, ∀ x : E,
    ‖K (WithLp.toLp 2 (η, x))‖ ≤
      C * (1 + |η|) ^ (-(a : ℝ)) * (1 + ‖x‖) ^ (-(b : ℝ)) := by
  let C := 2 ^ (a + b) * (Finset.Iic (a + b, 0)).sup
    (fun i => SchwartzMap.seminorm ℝ i.1 i.2) K
  refine ⟨C, by dsimp [C] <;> positivity, ?_⟩
  intro η x
  let z := WithLp.toLp 2 (η, x)
  have ha : |η| ≤ ‖z‖ := by simpa [z, Real.norm_eq_abs] using WithLp.norm_fst_le ℝ z
  have hb : ‖x‖ ≤ ‖z‖ := by simpa [z] using WithLp.norm_snd_le ℝ z
  have hweight : (1 + |η|) ^ a * (1 + ‖x‖) ^ b ≤ (1 + ‖z‖) ^ (a + b) := by
    rw [pow_add]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by linarith) a)
      (pow_le_pow_left₀ (by positivity) (by linarith) b) (by positivity) (by positivity)
  have hbnd : ‖K z‖ * ((1 + |η|) ^ a * (1 + ‖x‖) ^ b) ≤ C := by
    calc
      _ ≤ ‖K z‖ * (1 + ‖z‖) ^ (a + b) :=
        mul_le_mul_of_nonneg_left hweight (norm_nonneg _)
      _ ≤ C := by
        simpa only [C, norm_iteratedFDeriv_zero, mul_comm] using
          SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (a + b, 0))
            le_rfl le_rfl K z
  have hdiv := (le_div_iff₀ (by positivity : 0 < (1 + |η|) ^ a * (1 + ‖x‖) ^ b)).2 hbnd
  simpa [Real.rpow_neg (by positivity : 0 ≤ 1 + |η|),
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), Real.rpow_natCast,
    div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm, z] using hdiv

theorem partialRadiusFourier_inverse_decay {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, ∀ x : E,
    ‖𝓕⁻ (partialRadiusFourier A η) x‖ ≤
      C * (1 + |η|) ^ (-(a : ℝ)) * (1 + ‖x‖) ^ (-(b : ℝ)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let f : SchwartzMap (WithLp 2 (ℝ × E)) ℂ :=
    (hc.comp_homeomorph e.toHomeomorph).toSchwartzMap (ha.comp e.contDiff)
  let K : SchwartzMap (WithLp 2 (ℝ × E)) ℂ := 𝓕 f
  obtain ⟨C, hC, hbnd⟩ := schwartz_hilbert_product_decay K a b
  refine ⟨C, hC, ?_⟩
  intro η x
  rw [partialRadiusFourier_inverse_eq_joint ha.continuous hc]
  have he : (K : WithLp 2 (ℝ × E) → ℂ) =
      𝓕 (fun z : WithLp 2 (ℝ × E) => A (WithLp.ofLp z)) :=
    SchwartzMap.fourier_coe f
  rw [← he]
  simpa only [norm_neg] using hbnd η (-x)

theorem partialRadiusFourier_inverse_L1 {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ,
      Integrable (𝓕⁻ (partialRadiusFourier A η)) ∧
      (∫ x, ‖𝓕⁻ (partialRadiusFourier A η) x‖) ≤ C * (1 + |η|) ^ (-2 : ℝ) := by
  let w : E → ℝ := fun x => (1 + ‖x‖) ^ (-(Module.finrank ℝ E + 1 : ℝ))
  have hwi : Integrable w := integrable_one_add_norm (by linarith)
  obtain ⟨C, hC, hbnd⟩ := partialRadiusFourier_inverse_decay ha hc 2 (Module.finrank ℝ E + 1)
  refine ⟨C * ∫ x, w x, mul_nonneg hC (integral_nonneg fun x => by positivity), ?_⟩
  intro η
  have hbnd' (x : E) : ‖𝓕⁻ (partialRadiusFourier A η) x‖ ≤
      (C * (1 + |η|) ^ (-2 : ℝ)) * w x := by simpa [w] using hbnd η x
  have hm : AEStronglyMeasurable (𝓕⁻ (partialRadiusFourier A η)) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
    have hf : Integrable (fun z : WithLp 2 (ℝ × E) => A (WithLp.ofLp z)) :=
      (ha.comp e.contDiff).continuous.integrable_of_hasCompactSupport (hc.comp_homeomorph e.toHomeomorph)
    have he := funext (partialRadiusFourier_inverse_eq_joint ha.continuous hc η)
    rw [he]
    exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).comp (by fun_prop)).aestronglyMeasurable
  have hi : Integrable (𝓕⁻ (partialRadiusFourier A η)) :=
    (hwi.const_mul _).mono' hm (Filter.Eventually.of_forall hbnd')
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, (C * (1 + |η|) ^ (-2 : ℝ)) * w x :=
      integral_mono hi.norm (hwi.const_mul _) hbnd'
    _ = _ := by rw [integral_const_mul]; ring

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Radius-dependent compact amplitudes in the thin-shell operator. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set

theorem continuous_amplitude_shell_symbol {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    Continuous (fun z : Space n × ℝ =>
      A (z.2, z.1) * φ ((z.2 - ‖z.1‖) / δ)) := by
  have hφ := φ.continuous
  fun_prop

noncomputable def amplitudeShellSymbol {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    Space n → C(RadiusInterval, ℂ) :=
  radiusCurry (fun z => A (z.2, z.1) * φ ((z.2 - ‖z.1‖) / δ))
    (continuous_amplitude_shell_symbol hA φ δ)

@[simp] theorem amplitudeShellSymbol_apply {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (ξ : Space n) (r : RadiusInterval) :
    amplitudeShellSymbol A hA φ δ ξ r =
      A (r, ξ) * φ (((r : ℝ) - ‖ξ‖) / δ) := rfl

theorem continuous_amplitudeShellSymbol {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    Continuous (amplitudeShellSymbol A hA φ δ) := continuous_radiusCurry _ _

theorem hasCompactSupport_amplitudeShellSymbol {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    HasCompactSupport (amplitudeShellSymbol A hA φ δ) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  intro ξ hξ
  by_contra hnot
  apply hξ
  ext r
  have hz : A (r, ξ) = 0 := by
    by_contra hn
    exact hnot ⟨(r, ξ), subset_tsupport A hn, rfl⟩
  simp only [amplitudeShellSymbol_apply, hz, zero_mul, ContinuousMap.zero_apply]

noncomputable def amplitudeShellKernel {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) : Space n → RadiusHilbert :=
  radiusFourierKernel (amplitudeShellSymbol A hA φ δ)

theorem differentiable_amplitudeShellKernel {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    Differentiable ℝ (amplitudeShellKernel A hA φ δ) :=
  differentiable_radiusFourierKernel (continuous_amplitudeShellSymbol A hA φ δ)
    (hasCompactSupport_amplitudeShellSymbol A hA hc φ δ)

noncomputable def amplitudeShellRadiusMap {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : C(RadiusInterval, ℂ) :=
  𝓕⁻ (fun ξ => 𝓕 (f : Space n → ℂ) ξ • amplitudeShellSymbol A hA φ δ ξ) x

noncomputable def amplitudeShellHilbert {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : RadiusHilbert :=
  radiusToL2 (amplitudeShellRadiusMap A hA φ δ f x)

theorem amplitudeShellRadiusMap_apply {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) (r : RadiusInterval) :
    amplitudeShellRadiusMap A hA φ δ f x r =
      𝓕⁻ (fun ξ => A (r, ξ) * φ (((r : ℝ) - ‖ξ‖) / δ) * 𝓕 (f : Space n → ℂ) ξ) x := by
  have hi : Integrable (fun ξ =>
      𝓕 (f : Space n → ℂ) ξ • amplitudeShellSymbol A hA φ δ ξ) :=
    integrable_continuous_smul_compact (𝓕 f).continuous
      (continuous_amplitudeShellSymbol A hA φ δ)
      (hasCompactSupport_amplitudeShellSymbol A hA hc φ δ)
  unfold amplitudeShellRadiusMap
  rw [fourierInv_continuousMap_apply hi]
  apply congrArg (fun g : Space n → ℂ => 𝓕⁻ g x)
  funext ξ
  simp only [ContinuousMap.smul_apply, smul_eq_mul, amplitudeShellSymbol_apply]
  ring

theorem continuous_amplitudeShellRadiusMap {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Continuous (amplitudeShellRadiusMap A hA φ δ f) :=
  (differentiable_fourierInv_compact
    ((𝓕 f).continuous.smul (continuous_amplitudeShellSymbol A hA φ δ))
    (hasCompactSupport_amplitudeShellSymbol A hA hc φ δ).smul_left).continuous

theorem continuous_amplitudeShellHilbert {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Continuous (amplitudeShellHilbert A hA φ δ f) :=
  radiusToL2.continuous.comp (continuous_amplitudeShellRadiusMap A hA hc φ δ f)

theorem convolve_amplitudeShellKernel {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    convolveKernel (amplitudeShellKernel A hA φ δ) f x =
      amplitudeShellHilbert A hA φ δ f x :=
  convolve_radiusFourierKernel
    ((continuous_amplitudeShellSymbol A hA φ δ).integrable_of_hasCompactSupport
      (hasCompactSupport_amplitudeShellSymbol A hA hc φ δ)) f.integrable x

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory Real FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_joint_partialRadiusFourier {A : ℝ × E → ℂ}
    (ha : Continuous A) (hc : HasCompactSupport A) :
    Continuous (fun p : ℝ × E => partialRadiusFourier A p.1 p.2) := by
  obtain ⟨B, hB⟩ := ha.bounded_above_of_compact_support hc
  let S := Prod.fst '' tsupport A
  have hS : IsCompact S := hc.image continuous_fst
  have hb : Integrable (S.indicator (fun _ : ℝ => B)) :=
    (integrable_indicator_iff hS.measurableSet).2
      (integrableOn_const (C := B) hS.measure_lt_top.ne)
  unfold partialRadiusFourier
  simp_rw [Real.fourier_eq', smul_eq_mul]
  apply continuous_of_dominated (bound := S.indicator (fun _ : ℝ => B))
  · intro p
    apply Continuous.aestronglyMeasurable
    fun_prop
  · intro p
    apply Filter.Eventually.of_forall
    intro r
    by_cases hr : r ∈ S
    · simpa [hr, Complex.norm_exp] using hB (r, p.2)
    · have hz : A (r, p.2) = 0 := by
        by_contra hn
        exact hr ⟨(r, p.2), subset_tsupport A hn, rfl⟩
      simp [hz, hr]
  · exact hb
  · apply Filter.Eventually.of_forall
    intro r
    fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_partialRadiusFourier {A : ℝ × E → ℂ}
    (ha : Continuous A) (hc : HasCompactSupport A) (η : ℝ) :
    Continuous (partialRadiusFourier A η) :=
  (continuous_joint_partialRadiusFourier ha hc).comp (continuous_const.prodMk continuous_id)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_partialRadiusFourier {A : ℝ × E → ℂ}
    (hc : HasCompactSupport A) (η : ℝ) : HasCompactSupport (partialRadiusFourier A η) := by
  have hS := hc.image continuous_snd
  apply hS.of_isClosed_subset (isClosed_tsupport _)
  exact partialRadiusFourier_support hS.isClosed (fun p hp => ⟨trivial, ⟨p, hp, rfl⟩⟩) η

/-- The separated multipliers are genuine smooth compactly supported symbols.
Smoothness follows from a Schwartz slice of the joint Fourier transform and
Fourier inversion; there is no parameterwise regularity assumption. -/
theorem contDiff_partialRadiusFourier {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (η : ℝ) :
    ContDiff ℝ ∞ (partialRadiusFourier A η) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let f : SchwartzMap (WithLp 2 (ℝ × E)) ℂ :=
    (hc.comp_homeomorph e.toHomeomorph).toSchwartzMap (ha.comp e.contDiff)
  let K : SchwartzMap (WithLp 2 (ℝ × E)) ℂ := 𝓕 f
  let g : E → WithLp 2 (ℝ × E) := fun x => e.symm (η, -x)
  let L : E →L[ℝ] WithLp 2 (ℝ × E) :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hg : g.HasTemperateGrowth := by
    have ht : (fun x => e.symm (η, 0) - L x).HasTemperateGrowth := by fun_prop
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    dsimp [g, L]
    rw [← map_sub]
    simp
  have hnorm (x : E) : ‖x‖ ≤ 1 * (1 + ‖g x‖) ^ 1 := by
    have h := WithLp.norm_snd_le ℝ (g x)
    change ‖-x‖ ≤ ‖g x‖ at h
    simp only [norm_neg] at h
    simpa only [one_mul, pow_one] using h.trans (show ‖g x‖ ≤ 1 + ‖g x‖ by linarith)
  let Ks : SchwartzMap E ℂ := SchwartzMap.compCLM ℝ hg ⟨1, 1, hnorm⟩ K
  have he : (Ks : E → ℂ) = 𝓕⁻ (partialRadiusFourier A η) := by
    funext x
    change K (g x) = _
    rw [partialRadiusFourier_inverse_eq_joint ha.continuous hc]
    exact congrFun (SchwartzMap.fourier_coe f) (g x)
  have hci := continuous_partialRadiusFourier ha.continuous hc η
  have hi : Integrable (partialRadiusFourier A η) :=
    hci.integrable_of_hasCompactSupport (hasCompactSupport_partialRadiusFourier hc η)
  have hinv : Integrable (𝓕⁻ (partialRadiusFourier A η)) := by rw [← he]; exact Ks.integrable
  have hfour : Integrable (𝓕 (partialRadiusFourier A η)) := by
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hinv.comp_neg
  have hid := hci.fourier_fourierInv_eq hi hfour
  rw [← he] at hid
  have hs : ((𝓕 Ks : SchwartzMap E ℂ) : E → ℂ) = partialRadiusFourier A η :=
    (SchwartzMap.fourier_coe Ks).trans hid
  rw [← hs]
  exact (𝓕 Ks : SchwartzMap E ℂ).smooth ⊤

end OAI.Analysis.Fourier.WavePackets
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
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The separated amplitude acts on the spatial input by an integrable
Fourier multiplier, with a summable bound in the separation parameter. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

noncomputable def amplitudeInput {n : ℕ} (A : ℝ × Space n → ℂ)
    (η : ℝ) (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η) f

theorem amplitudeInput_symbol_temperate {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (η : ℝ) :
    Function.HasTemperateGrowth (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η) :=
  (OAI.Analysis.Fourier.WavePackets.hasCompactSupport_partialRadiusFourier hc η).hasTemperateGrowth
    (OAI.Analysis.Fourier.WavePackets.contDiff_partialRadiusFourier hA hc η)

theorem fourier_amplitudeInput {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (η : ℝ)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    (𝓕 (amplitudeInput A η f) : SchwartzMap (Space n) ℂ) ξ =
      OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ := by
  rw [amplitudeInput, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (amplitudeInput_symbol_temperate hA hc η)]
  rfl

theorem amplitudeInput_eq_convolve {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (η : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    amplitudeInput A η f x =
      convolveKernel (𝓕⁻ (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η)) f x := by
  have hi : Integrable (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η) :=
    (OAI.Analysis.Fourier.WavePackets.contDiff_partialRadiusFourier hA hc η).continuous.integrable_of_hasCompactSupport
      (OAI.Analysis.Fourier.WavePackets.hasCompactSupport_partialRadiusFourier hc η)
  rw [amplitudeInput, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe]
  have he : (SchwartzMap.smulLeftCLM ℂ (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η) (𝓕 f) : Space n → ℂ) =
      fun ξ => 𝓕 (f : Space n → ℂ) ξ • OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ := by
    funext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (amplitudeInput_symbol_temperate hA hc η)]
    simp only [smul_eq_mul, SchwartzMap.fourier_coe, mul_comm]
  rw [he]
  exact (inverseFourier_smul_eq_convolve hi f.integrable x).2

theorem norm_compact_symbol_le_inverse_L1 {n : ℕ} {m : Space n → ℂ}
    (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) (ξ : Space n) :
    ‖m ξ‖ ≤ ∫ x, ‖𝓕⁻ m x‖ := by
  let g : SchwartzMap (Space n) ℂ := hc.toSchwartzMap hm
  have he : 𝓕 (𝓕⁻ m) = m := by
    change 𝓕 (𝓕⁻ (g : Space n → ℂ)) = (g : Space n → ℂ)
    rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  calc
    ‖m ξ‖ = ‖𝓕 (𝓕⁻ m) ξ‖ := congrArg norm (congrFun he ξ).symm
    _ ≤ _ := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ (Space n)) (𝓕⁻ m) ξ

theorem amplitudeInput_bound {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ,
      (∀ ξ, ‖OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ‖ ≤ C * (1 + |η|) ^ (-2 : ℝ)) ∧
      ∀ (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
        eLpNorm (amplitudeInput A η f) p volume ≤
          ENNReal.ofReal (C * (1 + |η|) ^ (-2 : ℝ)) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Fourier.WavePackets.partialRadiusFourier_inverse_L1 hA hc
  refine ⟨C, hC, ?_⟩
  intro η
  have hm := OAI.Analysis.Fourier.WavePackets.contDiff_partialRadiusFourier hA hc η
  have hcm := OAI.Analysis.Fourier.WavePackets.hasCompactSupport_partialRadiusFourier hc η
  constructor
  · intro ξ
    exact (norm_compact_symbol_le_inverse_L1 hm hcm ξ).trans (hb η).2
  intro f p hp hpt
  have hK : Continuous (𝓕⁻ (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η)) :=
    (differentiable_fourierInv_compact hm.continuous hcm).continuous
  have he : (amplitudeInput A η f : Space n → ℂ) =
      convolveKernel (𝓕⁻ (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η)) f :=
    funext (amplitudeInput_eq_convolve hA hc η f)
  rw [he]
  apply (eLpNorm_convolveKernel_le hK f.continuous.measurable hp hpt).trans
  apply mul_le_mul' ?_ le_rfl
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (hb η).1]
  exact ENNReal.ofReal_le_ofReal (hb η).2

theorem partialRadiusFourier_cutoff {n : ℕ} {A : ℝ × Space n → ℂ}
    {χ : Space n → ℂ} (hcut : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1)
    (η : ℝ) (ξ : Space n) (ha : OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ ≠ 0) :
    χ ((2 * Real.pi) • ξ) = 1 := by
  by_contra hn
  have hz : (fun r : ℝ => A (r, ξ)) = 0 := by
    funext r
    by_contra hr
    exact hn (hcut r ξ hr)
  apply ha
  simp [OAI.Analysis.Fourier.WavePackets.partialRadiusFourier, hz, Real.fourier_eq]

theorem annularProject_amplitudeInput {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hcut : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1)
    (η : ℝ) (f : SchwartzMap (Space n) ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 (amplitudeInput A η f) = amplitudeInput A η f := by
  have he : (𝓕 (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 (amplitudeInput A η f)) :
      SchwartzMap (Space n) ℂ) = 𝓕 (amplitudeInput A η f) := by
    ext ξ
    rw [OAI.Analysis.Fourier.BochnerRiesz.fourier_annularProject hχ hcχ (by positivity), one_smul,
      fourier_amplitudeInput hA hcA]
    by_cases hz : OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ = 0
    · simp only [hz, zero_mul, mul_zero]
    · rw [partialRadiusFourier_cutoff hcut η ξ hz, one_mul]
  calc
    _ = (𝓕⁻ (𝓕 (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 (amplitudeInput A η f)) :
        SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ) :=
      (fourierInv_fourier_eq _).symm
    _ = _ := by rw [he, fourierInv_fourier_eq]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Bounded amplitudes and unitary modulations in the radius Hilbert space. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal NNReal

noncomputable def radiusModulation (η : ℝ) : C(RadiusInterval, ℂ) :=
  ⟨fun r => Complex.exp ((2 * Real.pi * (r : ℝ) * η : ℝ) * Complex.I), by fun_prop⟩

theorem norm_radiusModulation (η : ℝ) (r : RadiusInterval) :
    ‖radiusModulation η r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_radiusModulation : Continuous radiusModulation := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ℝ × RadiusInterval =>
    Complex.exp ((2 * Real.pi * (z.2 : ℝ) * z.1 : ℝ) * Complex.I))
  fun_prop

theorem norm_radiusModulation_le (η : ℝ) : ‖radiusModulation η‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro r
  exact (norm_radiusModulation η r).le

theorem enorm_radiusToL2_modulation (η : ℝ) (b : C(RadiusInterval, ℂ)) :
    ‖radiusToL2 (radiusModulation η * b)‖ₑ = ‖radiusToL2 b‖ₑ := by
  rw [enorm_radiusToL2, enorm_radiusToL2]
  apply eLpNorm_congr_norm_ae
  filter_upwards [] with r
  change ‖radiusModulation η r * b r‖ = ‖b r‖
  rw [norm_mul, norm_radiusModulation, one_mul]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Exact amplitude separation in the continuous radius space. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

noncomputable def pureShellSymbol {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (ξ : Space n) : C(RadiusInterval, ℂ) :=
  radiusCurry (fun z : Space n × ℝ => φ ((z.2 - ‖z.1‖) / δ))
    (by have hφ := φ.continuous; fun_prop) ξ

theorem continuous_pureShellSymbol {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    Continuous (pureShellSymbol (n := n) φ δ) := by
  unfold pureShellSymbol
  exact continuous_radiusCurry _ _

theorem norm_pureShellSymbol_le {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (ξ : Space n) :
    ‖pureShellSymbol φ δ ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
  apply (ContinuousMap.norm_le _ (apply_nonneg _ _)).2
  intro r
  exact SchwartzMap.norm_le_seminorm ℝ φ _

noncomputable def separatedAmplitudeSymbol {n : ℕ} (A : ℝ × Space n → ℂ)
    (φ : SchwartzMap ℝ ℂ) (δ η : ℝ) (ξ : Space n) : C(RadiusInterval, ℂ) :=
  OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ • (radiusModulation η * pureShellSymbol φ δ ξ)

theorem continuous_separatedAmplitudeSymbol {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    Continuous (fun z : ℝ × Space n => separatedAmplitudeSymbol A φ δ z.1 z.2) :=
  (OAI.Analysis.Fourier.WavePackets.continuous_joint_partialRadiusFourier hA.continuous hc).smul
    ((continuous_radiusModulation.comp continuous_fst).mul
      ((continuous_pureShellSymbol φ δ).comp continuous_snd))

theorem norm_separatedAmplitudeSymbol_le {n : ℕ} (A : ℝ × Space n → ℂ)
    (φ : SchwartzMap ℝ ℂ) (δ η : ℝ) (ξ : Space n) :
    ‖separatedAmplitudeSymbol A φ δ η ξ‖ ≤
      ‖OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ‖ * SchwartzMap.seminorm ℝ 0 0 φ := by
  rw [separatedAmplitudeSymbol, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖radiusModulation η‖ * ‖pureShellSymbol φ δ ξ‖ := norm_mul_le _ _
    _ ≤ 1 * SchwartzMap.seminorm ℝ 0 0 φ :=
      mul_le_mul (norm_radiusModulation_le η) (norm_pureShellSymbol_le φ δ ξ)
        (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem integrable_separation_weight :
    Integrable (fun η : ℝ => (1 + |η|) ^ (-2 : ℝ)) := by
  have h : Integrable (fun η : ℝ => (1 + ‖η‖) ^ (-2 : ℝ)) :=
    integrable_one_add_norm (by norm_num)
  simpa only [Real.norm_eq_abs] using h

theorem continuous_left_slice {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {F : X × Y → Z}
    (hF : Continuous F) (y : Y) : Continuous (fun x => F (x, y)) :=
  hF.comp (continuous_id.prodMk continuous_const)

theorem integrable_of_separation_decay {H : Type*} [NormedAddCommGroup H]
    {F : ℝ → H} (hF : Continuous F) {C : ℝ}
    (hb : ∀ η, ‖F η‖ ≤ C * (1 + |η|) ^ (-2 : ℝ)) : Integrable F :=
  (integrable_separation_weight.const_mul C).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

theorem integrable_separatedAmplitudeSymbol {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (ξ : Space n) : Integrable (fun η => separatedAmplitudeSymbol A φ δ η ξ) := by
  obtain ⟨C, hC, hb⟩ := amplitudeInput_bound hA hc
  have hm : Continuous (fun η => separatedAmplitudeSymbol A φ δ η ξ) :=
    continuous_left_slice (continuous_separatedAmplitudeSymbol hA hc φ δ) ξ
  apply integrable_of_separation_decay hm (C := C * SchwartzMap.seminorm ℝ 0 0 φ)
  intro η
  calc
    _ ≤ (C * (1 + |η|) ^ (-2 : ℝ)) * SchwartzMap.seminorm ℝ 0 0 φ :=
      (norm_separatedAmplitudeSymbol_le A φ δ η ξ).trans
        (mul_le_mul_of_nonneg_right ((hb η).1 ξ) (apply_nonneg _ _))
    _ = _ := by ring

theorem integral_separatedAmplitudeSymbol {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (ξ : Space n) :
    (∫ η : ℝ, separatedAmplitudeSymbol A φ δ η ξ) =
      amplitudeShellSymbol A hA.continuous φ δ ξ := by
  ext r
  rw [ContinuousMap.integral_apply (integrable_separatedAmplitudeSymbol hA hc φ δ ξ)]
  change (∫ η : ℝ, OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ *
    (Complex.exp ((2 * Real.pi * (r : ℝ) * η : ℝ) * Complex.I) *
      φ (((r : ℝ) - ‖ξ‖) / δ))) = A (r, ξ) * φ (((r : ℝ) - ‖ξ‖) / δ)
  simp_rw [mul_left_comm (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A _ ξ), ← mul_assoc]
  rw [integral_mul_const, ← OAI.Analysis.Fourier.WavePackets.partialRadiusFourier_reconstruction hA hc]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Fubini reconstruction of the actual radius-dependent shell operator. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

noncomputable def separatedShellIntegrand {n : ℕ} (A : ℝ × Space n → ℂ)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ) (x : Space n)
    (z : ℝ × Space n) : C(RadiusInterval, ℂ) :=
  spatialPhase x z.2 • (𝓕 (f : Space n → ℂ) z.2 • separatedAmplitudeSymbol A φ δ z.1 z.2)

theorem continuous_separatedShellIntegrand {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Continuous (separatedShellIntegrand A φ δ f x) :=
  ((continuous_spatialPhase x).comp continuous_snd).smul
    (((𝓕 f).continuous.comp continuous_snd).smul
      (continuous_separatedAmplitudeSymbol hA hc φ δ))

theorem norm_separatedShellIntegrand_le {n : ℕ} (A : ℝ × Space n → ℂ)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ) (x : Space n)
    (z : ℝ × Space n) {C : ℝ}
    (hC : ‖OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A z.1 z.2‖ ≤ C * (1 + |z.1|) ^ (-2 : ℝ)) :
    ‖separatedShellIntegrand A φ δ f x z‖ ≤
      (C * (1 + |z.1|) ^ (-2 : ℝ)) * (SchwartzMap.seminorm ℝ 0 0 φ * ‖(𝓕 f) z.2‖) := by
  simp only [separatedShellIntegrand, norm_smul, norm_spatialPhase, one_mul]
  calc
    _ ≤ ‖𝓕 (f : Space n → ℂ) z.2‖ *
        (‖OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A z.1 z.2‖ * SchwartzMap.seminorm ℝ 0 0 φ) :=
      mul_le_mul_of_nonneg_left (norm_separatedAmplitudeSymbol_le A φ δ z.1 z.2) (norm_nonneg _)
    _ ≤ ‖𝓕 (f : Space n → ℂ) z.2‖ *
        ((C * (1 + |z.1|) ^ (-2 : ℝ)) * SchwartzMap.seminorm ℝ 0 0 φ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (apply_nonneg _ _)) (norm_nonneg _)
    _ = _ := by rw [SchwartzMap.fourier_coe]; ring

theorem integrable_separatedShellIntegrand {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (separatedShellIntegrand A φ δ f x) (volume.prod volume) := by
  obtain ⟨C, hC, hb⟩ := amplitudeInput_bound hA hc
  apply ((integrable_separation_weight.const_mul C).mul_prod
    ((𝓕 f).integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ))).mono'
      (continuous_separatedShellIntegrand hA hc φ δ f x).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => norm_separatedShellIntegrand_le A φ δ f x z ((hb z.1).1 z.2)

theorem integrable_separatedShellIntegrand_slice {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) (η : ℝ) :
    Integrable (fun ξ => separatedShellIntegrand A φ δ f x (η, ξ)) := by
  obtain ⟨C, hC, hb⟩ := amplitudeInput_bound hA hc
  have hf : Integrable (fun ξ : Space n => ‖(𝓕 f) ξ‖) volume := (𝓕 f).integrable.norm
  apply ((hf.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).const_mul
    (C * (1 + |η|) ^ (-2 : ℝ))).mono'
      ((continuous_separatedShellIntegrand hA hc φ δ f x).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ => norm_separatedShellIntegrand_le A φ δ f x (η, ξ) ((hb η).1 ξ)

theorem integral_separatedShellIntegrand_radius {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x ξ : Space n) :
    (∫ η : ℝ, separatedShellIntegrand A φ δ f x (η, ξ)) =
      spatialPhase x ξ • (𝓕 (f : Space n → ℂ) ξ • amplitudeShellSymbol A hA.continuous φ δ ξ) := by
  simp only [separatedShellIntegrand, integral_smul,
    integral_separatedAmplitudeSymbol hA hc φ δ ξ]

theorem integral_separatedShellIntegrand_space {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) (η : ℝ) :
    (∫ ξ : Space n, separatedShellIntegrand A φ δ f x (η, ξ)) =
      radiusModulation η * thinShellRadiusMap φ δ (amplitudeInput A η f) x := by
  ext r
  rw [ContinuousMap.integral_apply (integrable_separatedShellIntegrand_slice hA hc φ δ f x η)]
  change (∫ ξ : Space n, spatialPhase x ξ * (𝓕 (f : Space n → ℂ) ξ *
      (OAI.Analysis.Fourier.WavePackets.partialRadiusFourier A η ξ * (radiusModulation η r * φ (((r : ℝ) - ‖ξ‖) / δ))))) =
    radiusModulation η r * thinShellCycles φ δ (amplitudeInput A η f) x r
  unfold thinShellCycles
  rw [fourierInv_eq_spatialPhase_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [smul_eq_mul, fourier_amplitudeInput hA hc η f ξ, SchwartzMap.fourier_coe]
  ring

theorem amplitudeShellRadiusMap_eq_integral {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    amplitudeShellRadiusMap A hA.continuous φ δ f x =
      ∫ η : ℝ, radiusModulation η * thinShellRadiusMap φ δ (amplitudeInput A η f) x := by
  rw [amplitudeShellRadiusMap, fourierInv_eq_spatialPhase_smul]
  trans ∫ ξ : Space n, ∫ η : ℝ, separatedShellIntegrand A φ δ f x (η, ξ)
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => (integral_separatedShellIntegrand_radius hA hc φ δ f x ξ).symm
  · rw [integral_integral_swap
      (f := fun ξ η => separatedShellIntegrand A φ δ f x (η, ξ))
      (integrable_separatedShellIntegrand hA hc φ δ f x).swap]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (integral_separatedShellIntegrand_space hA hc φ δ f x)

noncomputable def separatedShellOutput {n : ℕ} (A : ℝ × Space n → ℂ)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ)
    (z : Space n × ℝ) : C(RadiusInterval, ℂ) :=
  radiusModulation z.2 * thinShellRadiusMap φ δ (amplitudeInput A z.2 f) z.1

theorem integrable_separatedShellOutput {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (fun η => separatedShellOutput A φ δ f (x, η)) := by
  have h := (integrable_separatedShellIntegrand hA hc φ δ f x).integral_prod_left
  simpa only [separatedShellOutput, integral_separatedShellIntegrand_space hA hc φ δ f x] using h

theorem amplitudeShellHilbert_eq_integral {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    amplitudeShellHilbert A hA.continuous φ δ f x =
      ∫ η : ℝ, radiusToL2 (separatedShellOutput A φ δ f (x, η)) := by
  rw [amplitudeShellHilbert, amplitudeShellRadiusMap_eq_integral hA hc]
  exact (radiusToL2.integral_comp_comm (integrable_separatedShellOutput hA hc φ δ f x)).symm

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Jointly continuous representatives of the separated shell family. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

theorem continuous_separatedShellOutput {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Continuous (separatedShellOutput A φ δ f) := by
  obtain ⟨C, hC, hb⟩ := amplitudeInput_bound hA hc
  let B := SchwartzMap.seminorm ℝ 0 0 φ
  let F : (Space n × ℝ) → Space n → C(RadiusInterval, ℂ) :=
    fun z ξ => separatedShellIntegrand A φ δ f z.1 (z.2, ξ)
  have he : separatedShellOutput A φ δ f = fun z => ∫ ξ, F z ξ := by
    funext z
    exact (integral_separatedShellIntegrand_space hA hc φ δ f z.1 z.2).symm
  rw [he]
  have hm (z : Space n × ℝ) : AEStronglyMeasurable (F z) volume :=
    (integrable_separatedShellIntegrand_slice hA hc φ δ f z.1 z.2).aestronglyMeasurable
  have hbound (z : Space n × ℝ) (ξ : Space n) : ‖F z ξ‖ ≤ C * (B * ‖(𝓕 f) ξ‖) := by
    have hw : (1 + |z.2|) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.2]) (by norm_num)
    calc
      _ ≤ (C * (1 + |z.2|) ^ (-2 : ℝ)) * (B * ‖(𝓕 f) ξ‖) :=
        norm_separatedShellIntegrand_le A φ δ f z.1 (z.2, ξ) ((hb z.2).1 ξ)
      _ ≤ (C * 1) * (B * ‖(𝓕 f) ξ‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC)
          (mul_nonneg (apply_nonneg _ _) (norm_nonneg _))
      _ = _ := by rw [mul_one]
  have hcont (ξ : Space n) : Continuous (fun z : Space n × ℝ => F z ξ) := by
    have hp : Continuous (fun x : Space n => spatialPhase x ξ) := by
      unfold spatialPhase
      fun_prop
    have hs : Continuous (fun η => separatedAmplitudeSymbol A φ δ η ξ) :=
      continuous_left_slice (continuous_separatedAmplitudeSymbol hA hc φ δ) ξ
    exact (hp.comp continuous_fst).smul
      ((hs.comp continuous_snd).const_smul (𝓕 (f : Space n → ℂ) ξ))
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => C * (B * ‖(𝓕 f) ξ‖))
  · exact Filter.Eventually.of_forall hm
  · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall (hbound z)
  · exact ((𝓕 f).integrable.norm.const_mul B).const_mul C
  · exact Filter.Eventually.of_forall fun ξ => (hcont ξ).tendsto z

theorem continuous_separatedShellHilbert {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ => radiusToL2 (separatedShellOutput A φ δ f z)) :=
  radiusToL2.continuous.comp (continuous_separatedShellOutput hA hc φ δ f)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Weighted integral synthesis for Hilbert-valued shell families. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

/-- A weighted average of uniformly bounded `Lᵖ` slices has the expected
`Lᵖ` bound. The domination formulation also applies to integrals represented
in a different Banach space. -/
theorem eLpNorm_weighted_integral_domination
    {X Y H G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [NormedAddCommGroup G]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X × Y → H} (hF : Measurable F)
    {κ : Y → ℝ≥0∞} (hκ : Measurable κ)
    {T : X → G} (hT : AEStronglyMeasurable T μ)
    {p : ℝ} (hp : 1 ≤ p) {B : ℝ≥0∞}
    (hbound : ∀ y, eLpNorm (fun x => F (x, y)) (ENNReal.ofReal p) μ ≤ B)
    (hdom : ∀ x, ‖T x‖ₑ ≤ ∫⁻ y, κ y * ‖F (x, y)‖ₑ ∂ν) :
    eLpNorm T (ENNReal.ofReal p) μ ≤ (∫⁻ y, κ y ∂ν) * B := by
  have hp0 : 0 < p := by linarith
  have hFx (y : Y) : Measurable (fun x => F (x, y)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hFy (x : X) : Measurable (fun y => F (x, y)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hslice (y : Y) : (∫⁻ x, ‖F (x, y)‖ₑ ^ p ∂μ) ≤ B ^ p := by
    rw [← eLpNorm_rpow_eq_moment μ (hFx y).aestronglyMeasurable hp0]
    exact ENNReal.rpow_le_rpow (hbound y) hp0.le
  have hpoint (x : X) : ‖T x‖ₑ ^ p ≤
      (∫⁻ y, κ y ∂ν) ^ (p - 1) * ∫⁻ y, κ y * ‖F (x, y)‖ₑ ^ p ∂ν := by
    apply (ENNReal.rpow_le_rpow (hdom x) hp0.le).trans
    exact OAI.Analysis.Fourier.WavePackets.lintegral_weighted_rpow_le hκ (hFy x).enorm hp
  have hm : Measurable (fun z : X × Y => κ z.2 * ‖F z‖ₑ ^ p) :=
    (hκ.comp measurable_snd).mul (hF.enorm.pow_const p)
  have hi : (∫⁻ x, ‖T x‖ₑ ^ p ∂μ) ≤ (∫⁻ y, κ y ∂ν) ^ p * B ^ p := by
    calc
      _ ≤ ∫⁻ x, (∫⁻ y, κ y ∂ν) ^ (p - 1) *
          (∫⁻ y, κ y * ‖F (x, y)‖ₑ ^ p ∂ν) ∂μ := lintegral_mono hpoint
      _ = (∫⁻ y, κ y ∂ν) ^ (p - 1) *
          (∫⁻ x, ∫⁻ y, κ y * ‖F (x, y)‖ₑ ^ p ∂ν ∂μ) :=
        lintegral_const_mul'' _ hm.lintegral_prod_right.aemeasurable
      _ = (∫⁻ y, κ y ∂ν) ^ (p - 1) *
          (∫⁻ y, ∫⁻ x, κ y * ‖F (x, y)‖ₑ ^ p ∂μ ∂ν) := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
      _ ≤ (∫⁻ y, κ y ∂ν) ^ (p - 1) * (∫⁻ y, κ y * B ^ p ∂ν) := by
        apply mul_le_mul' le_rfl
        apply lintegral_mono
        intro y
        dsimp only
        rw [lintegral_const_mul'' _ ((hFx y).enorm.pow_const p).aemeasurable]
        exact mul_le_mul' le_rfl (hslice y)
      _ = (∫⁻ y, κ y ∂ν) ^ (p - 1) * ((∫⁻ y, κ y ∂ν) * B ^ p) := by
        rw [lintegral_mul_const'' _ hκ.aemeasurable]
      _ = _ := by
        rw [← mul_assoc]
        congr 1
        calc
          _ = (∫⁻ y, κ y ∂ν) ^ (p - 1) * (∫⁻ y, κ y ∂ν) ^ (1 : ℝ) := by
            rw [ENNReal.rpow_one]
          _ = (∫⁻ y, κ y ∂ν) ^ (p - 1 + 1) :=
            (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
          _ = _ := by congr 1; ring
  rw [← eLpNorm_rpow_eq_moment μ hT hp0] at hi
  have hroot := ENNReal.rpow_le_rpow hi (by positivity : 0 ≤ 1 / p)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using hroot

/-- An integrable majorant for the norms of the slices controls their
Bochner integral. This form does not require measurability into an `Lp`+quotient, only joint measurability of the representatives. -/
theorem eLpNorm_integral_domination_of_slice_bound
    {X Y H G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [NormedAddCommGroup G]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X × Y → H} (hF : Measurable F)
    {w : Y → ℝ} (hw : Measurable w) (hwpos : ∀ y, 0 < w y)
    {T : X → G} (hT : AEStronglyMeasurable T μ)
    {p : ℝ} (hp : 1 ≤ p) {B : ℝ≥0∞}
    (hbound : ∀ y, eLpNorm (fun x => F (x, y)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (w y) * B)
    (hdom : ∀ x, ‖T x‖ₑ ≤ ∫⁻ y, ‖F (x, y)‖ₑ ∂ν) :
    eLpNorm T (ENNReal.ofReal p) μ ≤ (∫⁻ y, ENNReal.ofReal (w y) ∂ν) * B := by
  let F₀ : X × Y → H := fun z => (w z.2)⁻¹ • F z
  have hF₀ : Measurable F₀ := (hw.comp measurable_snd).inv.smul hF
  have hid (y : Y) : ENNReal.ofReal (w y) * ENNReal.ofReal ((w y)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (hwpos y).le, mul_inv_cancel₀ (hwpos y).ne', ENNReal.ofReal_one]
  apply eLpNorm_weighted_integral_domination hF₀ hw.ennreal_ofReal hT hp
  · intro y
    change eLpNorm ((w y)⁻¹ • fun x => F (x, y)) (ENNReal.ofReal p) μ ≤ B
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr (hwpos y).le)]
    calc
      _ ≤ ENNReal.ofReal ((w y)⁻¹) * (ENNReal.ofReal (w y) * B) :=
        mul_le_mul' le_rfl (hbound y)
      _ = B := by rw [← mul_assoc, mul_comm (ENNReal.ofReal ((w y)⁻¹)), hid, one_mul]
  · intro x
    apply (hdom x).trans_eq
    apply lintegral_congr
    intro y
    simp only [F₀, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr (hwpos y).le)]
    rw [← mul_assoc, hid, one_mul]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Synthesis of the separated amplitude estimates in spatial `Lᵖ`. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

noncomputable def separationMass : ℝ≥0∞ :=
  ∫⁻ η : ℝ, ENNReal.ofReal ((1 + |η|) ^ (-2 : ℝ))

theorem separationMass_ne_top : separationMass ≠ ⊤ := by
  have h := integrable_separation_weight.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at h
  have hn (η : ℝ) : 0 ≤ (1 + |η|) ^ (-2 : ℝ) := by positivity
  simpa only [separationMass, Real.enorm_eq_ofReal (hn _)] using h.ne

theorem eLpNorm_amplitudeShellHilbert_synthesis {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) {p : ℝ} (hp : 1 ≤ p) {B : ℝ≥0∞}
    (hb : ∀ η : ℝ, eLpNorm (thinShellHilbert φ δ (amplitudeInput A η f))
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ((1 + |η|) ^ (-2 : ℝ)) * B) :
    eLpNorm (amplitudeShellHilbert A hA.continuous φ δ f) (ENNReal.ofReal p) volume ≤
      separationMass * B := by
  let : MeasurableSpace RadiusHilbert := borel RadiusHilbert
  let : BorelSpace RadiusHilbert := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let F : Space n × ℝ → RadiusHilbert :=
    fun z => radiusToL2 (separatedShellOutput A φ δ f z)
  have hF : Continuous F := continuous_separatedShellHilbert hA hc φ δ f
  apply eLpNorm_integral_domination_of_slice_bound hF.measurable
    (w := fun η : ℝ => (1 + |η|) ^ (-2 : ℝ)) (by fun_prop) (fun η => by positivity)
    (continuous_amplitudeShellHilbert A hA.continuous hc φ δ f).aestronglyMeasurable hp
  · intro η
    have he : eLpNorm (fun x => F (x, η)) (ENNReal.ofReal p) volume =
        eLpNorm (thinShellHilbert φ δ (amplitudeInput A η f)) (ENNReal.ofReal p) volume := by
      apply eLpNorm_congr_enorm_ae
      filter_upwards [] with x
      exact enorm_radiusToL2_modulation η _
    rw [he]
    exact hb η
  · intro x
    rw [amplitudeShellHilbert_eq_integral hA hc]
    exact enorm_integral_le_lintegral_enorm _

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Actual amplitude-shell operator estimates: Plancherel at `p = 2`, and
local smoothing for general finite `p ≥ 2`. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal ContDiff

theorem amplitudeShellHilbert_two_bound {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (amplitudeShellHilbert A hA.continuous φ δ f) 2 volume ≤
        (ENNReal.ofReal δ ^ (1 / 2 : ℝ) * C) * eLpNorm f 2 volume := by
  obtain ⟨C, hC, hb⟩ := amplitudeInput_bound hA hc
  refine ⟨separationMass * ENNReal.ofReal C * eLpNorm φ 2 volume,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top separationMass_ne_top ENNReal.ofReal_ne_top)
      (SchwartzMap.memLp φ 2 volume).eLpNorm_ne_top, ?_⟩
  intro δ hδ f
  have hs := eLpNorm_amplitudeShellHilbert_synthesis hA hc φ δ f (p := 2) (by norm_num)
    (B := ENNReal.ofReal C * (ENNReal.ofReal δ ^ (1 / 2 : ℝ) * eLpNorm φ 2 volume) *
      eLpNorm f 2 volume) (fun η => ?_)
  · simpa only [ENNReal.ofReal_ofNat, mul_assoc, mul_comm, mul_left_comm] using hs
  norm_num only [ENNReal.ofReal_ofNat]
  calc
    _ ≤ ENNReal.ofReal δ ^ (1 / 2 : ℝ) * eLpNorm φ 2 volume *
        eLpNorm (amplitudeInput A η f) 2 volume := thinShellHilbert_two_bound φ hδ _
    _ ≤ ENNReal.ofReal δ ^ (1 / 2 : ℝ) * eLpNorm φ 2 volume *
        (ENNReal.ofReal (C * (1 + |η|) ^ (-2 : ℝ)) * eLpNorm f 2 volume) :=
      mul_le_mul' le_rfl ((hb η).2 f 2 (by norm_num) (by norm_num))
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ac_rfl

theorem localSmoothing_amplitudeShellHilbert (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
    {χ ψ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzψ : (0 : Space n) ∉ tsupport ψ)
    (hχψ : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (hAχ : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (amplitudeShellHilbert A hA.continuous φ δ f) (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := amplitudeInput_bound hA hcA
  obtain ⟨D, hD, hd⟩ := localSmoothing_projected_thinShellHilbert hls hn hχ hcχ hψ hcψ
    hzψ hχψ φ hp hε
  refine ⟨separationMass * ENNReal.ofReal C * D,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top separationMass_ne_top ENNReal.ofReal_ne_top) hD, ?_⟩
  intro δ hδ hδone f
  have hs := eLpNorm_amplitudeShellHilbert_synthesis hA hcA φ δ f (by linarith : 1 ≤ p)
    (B := ENNReal.ofReal C * (D * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
      eLpNorm f (ENNReal.ofReal p) volume) (fun η => ?_)
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using hs
  have hproj := annularProject_amplitudeInput hA hcA hχ hcχ hAχ η f
  have hthin := hd δ hδ hδone (amplitudeInput A η f)
  rw [hproj] at hthin
  calc
    _ ≤ (D * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
        eLpNorm (amplitudeInput A η f) (ENNReal.ofReal p) volume := hthin
    _ ≤ (D * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
        (ENNReal.ofReal (C * (1 + |η|) ^ (-2 : ℝ)) * eLpNorm f (ENNReal.ofReal p) volume) :=
      mul_le_mul' le_rfl ((hb η).2 f (ENNReal.ofReal p) (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)) ENNReal.ofReal_ne_top)
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ac_rfl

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

theorem convolution_bound_of_schwartz {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hKi : Integrable K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let B := eLpNorm K 1 volume
  have hB : B ≠ ⊤ := (memLp_one_iff_integrable.mpr hKi).eLpNorm_ne_top
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η, hη, herror⟩ := exists_pos_mul_ofReal_le (C := A + B)
    (ENNReal.add_ne_top.2 ⟨hA, hB⟩) hε
  obtain ⟨g, hg⟩ := exists_schwartz_eLpNorm_sub_le hp hpt hfp hη
  have hgm : Measurable (g : Space n → ℂ) := g.continuous.measurable
  have hnormg : eLpNorm g p volume ≤ eLpNorm f p volume + ENNReal.ofReal η := by
    have hid : (g : Space n → ℂ) = f - (f - (g : Space n → ℂ)) := by ext x; simp
    calc
      _ = eLpNorm (f - (f - (g : Space n → ℂ))) p volume := congrArg (fun u => eLpNorm u p volume) hid
      _ ≤ eLpNorm f p volume + eLpNorm (f - (g : Space n → ℂ)) p volume :=
        eLpNorm_sub_le hfm.aestronglyMeasurable (hfm.sub hgm).aestronglyMeasurable hp
      _ ≤ _ := add_le_add le_rfl hg
  have hsum : convolveKernel K f =
      fun x => convolveKernel K g x + convolveKernel K (f - (g : Space n → ℂ)) x := by
    have hid : f = (g : Space n → ℂ) + (f - (g : Space n → ℂ)) := by ext x; simp
    exact (congrArg (convolveKernel K) hid).trans
      (convolveKernel_add hK hKb g.integrable (hfi.sub g.integrable))
  calc
    _ = eLpNorm (fun x => convolveKernel K g x + convolveKernel K (f - (g : Space n → ℂ)) x) p volume :=
      congrArg (fun u => eLpNorm u p volume) hsum
    _ ≤ eLpNorm (convolveKernel K g) p volume +
        eLpNorm (convolveKernel K (f - (g : Space n → ℂ))) p volume :=
        eLpNorm_add_le (continuous_convolveKernel g.integrable hK hKb).aestronglyMeasurable
          (continuous_convolveKernel (hfi.sub g.integrable) hK hKb).aestronglyMeasurable hp
    _ ≤ A * eLpNorm g p volume + B * eLpNorm (f - (g : Space n → ℂ)) p volume :=
      add_le_add (hbound g) (eLpNorm_convolveKernel_le hK (hfm.sub hgm) hp hpt)
    _ ≤ A * (eLpNorm f p volume + ENNReal.ofReal η) + B * ENNReal.ofReal η := by
      gcongr
    _ = A * eLpNorm f p volume + (A + B) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl herror

theorem convolution_bound_of_schwartz_ae {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hKi : Integrable K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let g := hfi.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := hfi.aestronglyMeasurable.ae_eq_mk
  have hcg : convolveKernel K f = convolveKernel K g := by
    funext x
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  rw [hcg, eLpNorm_congr_ae hfg]
  have hgp : MemLp g p volume := by
    refine ⟨hfi.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable, ?_⟩
    rw [← eLpNorm_congr_ae hfg]
    exact hfp.eLpNorm_lt_top
  exact convolution_bound_of_schwartz hK hKi hKb hp hpt hA hbound
    hfi.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hfi.congr hfg) hgp

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Operator bounds for the actual Hilbert-valued shell convolution kernel. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal ContDiff

theorem norm_radiusFourierKernel_le_integral {n : ℕ}
    (m : Space n → C(RadiusInterval, ℂ)) (x : Space n) :
    ‖radiusFourierKernel m x‖ ≤ ∫ ξ, ‖m ξ‖ := by
  apply (norm_radiusToL2_le _).trans
  rw [fourierInv_eq_spatialPhase_smul]
  simpa only [norm_smul, norm_spatialPhase, one_mul] using
    norm_integral_le_integral_norm (fun ξ => spatialPhase x ξ • m ξ)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Extension of the amplitude-shell estimates from Schwartz functions to
the full integrable `Lp` domain of the actual convolution. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff

theorem bddAbove_norm_amplitudeShellKernel {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) :
    BddAbove (range fun x => ‖amplitudeShellKernel A hA φ δ x‖) := by
  refine ⟨∫ ξ, ‖amplitudeShellSymbol A hA φ δ ξ‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact norm_radiusFourierKernel_le_integral _ x

theorem amplitudeShellKernel_two_integrable {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ →
      Integrable (amplitudeShellKernel A hA.continuous φ δ) →
      ∀ f : Space n → ℂ, Integrable f → MemLp f 2 volume →
      eLpNorm (convolveKernel (amplitudeShellKernel A hA.continuous φ δ) f) 2 volume ≤
        (ENNReal.ofReal δ ^ (1 / 2 : ℝ) * C) * eLpNorm f 2 volume := by
  obtain ⟨C, hC, hb⟩ := amplitudeShellHilbert_two_bound hA hcA φ
  refine ⟨C, hC, fun δ hδ hKi f hfi hfp => ?_⟩
  apply convolution_bound_of_schwartz_ae
    (differentiable_amplitudeShellKernel A hA.continuous hcA φ δ).continuous hKi
    (bddAbove_norm_amplitudeShellKernel A hA.continuous φ δ)
    (by norm_num) (by norm_num)
    (ENNReal.mul_ne_top
      ((ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne) hC)
    ?_ hfi hfp
  intro g
  rw [funext (convolve_amplitudeShellKernel A hA.continuous hcA φ δ g)]
  exact hb δ hδ g

theorem localSmoothing_amplitudeShellKernel_integrable (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
    {χ ψ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzψ : (0 : Space n) ∉ tsupport ψ)
    (hχψ : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (hAχ : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Integrable (amplitudeShellKernel A hA.continuous φ δ) →
      ∀ f : Space n → ℂ, Integrable f → MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (convolveKernel (amplitudeShellKernel A hA.continuous φ δ) f)
        (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_amplitudeShellHilbert hls hn hA hcA hχ hcχ
    hψ hcψ hzψ hχψ hAχ φ hp hε
  refine ⟨C, hC, fun δ hδ hδone hKi f hfi hfp => ?_⟩
  apply convolution_bound_of_schwartz_ae
    (differentiable_amplitudeShellKernel A hA.continuous hcA φ δ).continuous hKi
    (bddAbove_norm_amplitudeShellKernel A hA.continuous φ δ)
    (by simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith))
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) ?_ hfi hfp
  intro g
  rw [funext (convolve_amplitudeShellKernel A hA.continuous hcA φ δ g)]
  exact hb δ hδ hδone g

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The source's combining-dilates theorem for actual normalized dilations
of one kernel. The scalar operator bounds are preserved by change of variables. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

theorem combining_normalized_dilates {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : Space n → H) (f : s → Space n → ℂ)
    {p q C δ : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖K u‖ ≤ (C * δ ^ (-q)) * (‖u‖ + 1) ^ (-q))
    (hK' : ∀ u, ‖fderiv ℝ K u‖ ≤ (C * δ ^ (-q)) * (‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hf2 : ∀ i, MemLp (f i) 2 volume)
    (hfp : ∀ i, MemLp (f i) (ENNReal.ofReal p) volume)
    {B₂ Bₚ : ℝ≥0∞} (hB₂ : B₂ ≠ ∞)
    (h2 : ∀ (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel K g) 2 volume ≤ B₂ * eLpNorm g 2 volume)
    (hP : ∀ (g : Space n → ℂ), Integrable g → MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (convolveKernel K g) (ENNReal.ofReal p) volume ≤ Bₚ * eLpNorm g (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (dilatedKernel K ((2 : ℝ) ^ i.val)) (f i) x))
      (ENNReal.ofReal p) volume ≤
      (combiningLogConstant n p q *
        (ENNReal.ofReal (C * δ) + ENNReal.ofReal (1 + Real.log (1 / δ)) ^
          (1 / 2 - 1 / p) * Bₚ + B₂)) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  apply combining_dyadic_kernels s (fun i => dilatedKernel K ((2 : ℝ) ^ i.val)) f hp hq hC hδ hδ1
    (fun i => differentiable_dilatedKernel hKd _)
    (fun i => dilatedKernel_decay (by positivity) hK)
    (fun i => dilatedKernel_derivative_decay (by positivity) hKd hK')
    hfm hfi hfb hf2 hB₂
  · intro i g hgi hg2
    exact convolve_dilatedKernel_bound K g hgi hg2 h2 (by positivity)
  · intro i
    exact convolve_dilatedKernel_bound K (f i) (hfi i) (hfp i) hP (by positivity)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Exact insertion of the annular Littlewood--Paley projections into
every normalized dilation of the shell kernel. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Fixed annular projections are absorbed by every dilation of the
radius-dependent amplitude kernel. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff

theorem amplitudeShellRadiusMap_annularProject {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hcA : HasCompactSupport A) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hcut : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    amplitudeShellRadiusMap A hA φ δ (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f) x =
      amplitudeShellRadiusMap A hA φ δ f x := by
  ext r
  rw [amplitudeShellRadiusMap_apply A hA hcA, amplitudeShellRadiusMap_apply A hA hcA]
  apply congrArg (fun g : Space n → ℂ => 𝓕⁻ g x)
  funext ξ
  simp only [← SchwartzMap.fourier_coe]
  rw [OAI.Analysis.Fourier.BochnerRiesz.fourier_annularProject hχ hcχ (by positivity)]
  simp only [one_smul]
  by_cases hz : A (r, ξ) = 0
  · simp only [hz, zero_mul]
  · rw [hcut r ξ hz, one_mul]

theorem convolve_amplitudeShellKernel_annularProject {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hcA : HasCompactSupport A) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hcut : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    convolveKernel (amplitudeShellKernel A hA φ δ) (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f) x =
      convolveKernel (amplitudeShellKernel A hA φ δ) f x := by
  rw [convolve_amplitudeShellKernel A hA hcA, convolve_amplitudeShellKernel A hA hcA]
  unfold amplitudeShellHilbert
  rw [amplitudeShellRadiusMap_annularProject hA hcA hχ hcχ hcut]

theorem convolve_dilated_amplitudeShellKernel_annularProject {n : ℕ}
    {A : ℝ × Space n → ℂ} (hA : Continuous A) (hcA : HasCompactSupport A)
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hcut : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    convolveKernel (dilatedKernel (amplitudeShellKernel A hA φ δ) a)
        (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ a⁻¹ f) x =
      convolveKernel (dilatedKernel (amplitudeShellKernel A hA φ δ) a) f x := by
  rw [convolve_dilatedKernel _ _ ha, convolve_dilatedKernel _ _ ha]
  change convolveKernel (amplitudeShellKernel A hA φ δ)
      (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate a⁻¹ (inv_ne_zero ha.ne')
        (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ a⁻¹ f)) (a • x) =
    convolveKernel (amplitudeShellKernel A hA φ δ)
      (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate a⁻¹ (inv_ne_zero ha.ne') f) (a • x)
  have hd := OAI.Analysis.Fourier.BochnerRiesz.annularProject_schwartzDilate hχ hcχ
    (h := 1) (by positivity) (inv_pos.mpr ha) f
  simp only [one_mul] at hd
  rw [← hd]
  exact convolve_amplitudeShellKernel_annularProject hA hcA hχ hcχ hcut φ δ _ _

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Combining normalized dilates of an annular convolution kernel, with
the input square-function estimate furnished by annular Littlewood--Paley. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ContDiff ENNReal

theorem combining_annular_kernel_family {n N : ℕ} [NeZero n]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {ψ : Space n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hband : ∀ ξ, ψ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Space n → H), Differentiable ℝ K →
      (∀ a : ℝ, 0 < a → ∀ (f : SchwartzMap (Space n) ℂ) x,
        convolveKernel (dilatedKernel K a) (OAI.Analysis.Fourier.BochnerRiesz.annularProject ψ a⁻¹ f) x =
          convolveKernel (dilatedKernel K a) f x) →
      ∀ (s : Finset ℤ) (f : SchwartzMap (Space n) ℂ)
      {q C τ : ℝ}, (n : ℝ) + 1 < q → 0 ≤ C → 0 < τ → τ ≤ 1 →
      (∀ u, ‖K u‖ ≤ (C * τ ^ (-q)) * (‖u‖ + 1) ^ (-q)) →
      (∀ u, ‖fderiv ℝ K u‖ ≤ (C * τ ^ (-q)) * (‖u‖ + 1) ^ (-q)) →
      ∀ {B₂ Bₚ : ℝ≥0∞}, B₂ ≠ ⊤ →
      (∀ g : Space n → ℂ, Integrable g → MemLp g 2 volume →
        eLpNorm (convolveKernel K g) 2 volume ≤ B₂ * eLpNorm g 2 volume) →
      (∀ g : Space n → ℂ, Integrable g → MemLp g (ENNReal.ofReal p) volume →
        eLpNorm (convolveKernel K g) (ENNReal.ofReal p) volume ≤
          Bₚ * eLpNorm g (ENNReal.ofReal p) volume) →
      eLpNorm (fun x => vectorNorm (fun i : s =>
        convolveKernel (dilatedKernel K ((2 : ℝ) ^ i.val)) f x))
        (ENNReal.ofReal p) volume ≤
        ((combiningLogConstant n p q *
          (ENNReal.ofReal (C * τ) + ENNReal.ofReal (1 + Real.log (1 / τ)) ^
            (1 / 2 - 1 / p) * Bₚ + B₂)) * ENNReal.ofReal A) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hLP⟩ := OAI.Analysis.Fourier.BochnerRiesz.littlewoodPaley_annular_projection hψ hcψ hband hp
  refine ⟨A, hA, ?_⟩
  intro K hKd hproj s f q C τ hq hC hτ hτone hK hK' B₂ Bₚ hB₂ h2 hP
  let g : s → SchwartzMap (Space n) ℂ := fun i =>
    OAI.Analysis.Fourier.BochnerRiesz.annularProject ψ ((2 : ℝ) ^ (-i.val)) f
  have hgb (i : s) : BddAbove (range fun x => ‖g i x‖) := by
    refine ⟨SchwartzMap.seminorm ℝ 0 0 (g i), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact SchwartzMap.norm_le_seminorm ℝ (g i) x
  have hb := combining_normalized_dilates s K (fun i => g i) hp hq hC hτ hτone
    hKd hK hK' (fun i => (g i).continuous.measurable)
    (fun i => (g i).integrable) hgb (fun i => (g i).memLp 2)
    (fun i => (g i).memLp (ENNReal.ofReal p)) hB₂ h2 hP
  have he : (fun x => vectorNorm (fun i : s =>
      convolveKernel (dilatedKernel K ((2 : ℝ) ^ i.val)) (g i) x)) =
    (fun x => vectorNorm (fun i : s =>
      convolveKernel (dilatedKernel K ((2 : ℝ) ^ i.val)) f x)) := by
    funext x
    congr 1
    funext i
    simpa only [g, zpow_neg] using hproj ((2 : ℝ) ^ i.val) (by positivity) f x
  rw [he] at hb
  exact hb.trans (by
    simpa only [mul_assoc] using mul_le_mul' (le_refl
      (combiningLogConstant n p q *
        (ENNReal.ofReal (C * τ) + ENNReal.ofReal (1 + Real.log (1 / τ)) ^
          (1 / 2 - 1 / p) * Bₚ + B₂))) (hLP s f))

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Passage from finite vector estimates to the square function over all
dyadic scales, without an a priori finiteness assumption. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory
open scoped ENNReal

theorem rpow_iSup_positive {I : Sort*} (f : I → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, f i) ^ p = ⨆ i, f i ^ p := (ENNReal.orderIsoRpow p hp).map_iSup f

theorem ennreal_eLpNorm_iSup_directed {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} {f : I → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hd : Directed (· ≤ ·) f) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => ⨆ i, f i x) (ENNReal.ofReal p) μ =
      ⨆ i, eLpNorm (f i) (ENNReal.ofReal p) μ := by
  have hm : Measurable (fun x => ⨆ i, f i x) := Measurable.iSup hf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity)
    ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.le, enorm_eq_self]
  simp_rw [rpow_iSup_positive _ hp]
  rw [lintegral_iSup_directed_of_measurable (fun i => (hf i).pow_const p)]
  · rw [rpow_iSup_positive _ (one_div_pos.mpr hp)]
    congr 1
    funext i
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hp.le, enorm_eq_self]
  · intro i j
    obtain ⟨k, hik, hjk⟩ := hd i j
    exact ⟨k, fun x => ENNReal.rpow_le_rpow (hik x) hp.le,
      fun x => ENNReal.rpow_le_rpow (hjk x) hp.le⟩

noncomputable def countableSquareNorm {X I H : Type*} [NormedAddCommGroup H]
    (u : I → X → H) (x : X) : ℝ≥0∞ :=
  (∑' i, ‖u i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem finite_square_eq_vectorNorm {I H : Type*} [NormedAddCommGroup H]
    (s : Finset I) (u : I → H) :
    (∑ i ∈ s, ‖u i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (vectorNorm (fun i : s => u i)) := by
  have h : ENNReal.ofReal (vectorNorm (fun i : s => u i)) ^ (2 : ℝ) =
      ∑ i ∈ s, ‖u i‖ₑ ^ (2 : ℝ) := by
    exact (enorm_vectorNorm_sq (fun i : s => u i)).trans
      (Finset.sum_coe_sort s (fun i => ‖u i‖ₑ ^ (2 : ℝ)))
  rw [← h, ← ENNReal.rpow_mul]
  norm_num

theorem eLpNorm_countableSquareNorm {X I H : Type*} [MeasurableSpace X] [Countable I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure X} (u : I → X → H) (hu : ∀ i, Measurable (u i))
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (countableSquareNorm u) (ENNReal.ofReal p) μ =
      ⨆ s : Finset I, eLpNorm (fun x => vectorNorm (fun i : s => u i x)) (ENNReal.ofReal p) μ := by
  classical
  let F : Finset I → X → ℝ≥0∞ := fun s x =>
    (∑ i ∈ s, ‖u i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hF (s : Finset I) : Measurable (F s) :=
    (Finset.measurable_sum s (fun i _ => (hu i).enorm.pow_const (2 : ℝ))).pow_const _
  have hd : Directed (· ≤ ·) F := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro x
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset Finset.subset_union_left) (by norm_num)
    · intro x
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset Finset.subset_union_right) (by norm_num)
  have he : countableSquareNorm u = fun x => ⨆ s, F s x := by
    funext x
    unfold countableSquareNorm
    rw [ENNReal.tsum_eq_iSup_sum]
    exact (ENNReal.orderIsoRpow (1 / 2) (by norm_num)).map_iSup _
  rw [he, ennreal_eLpNorm_iSup_directed hF hd hp]
  congr 1
  funext s
  have hs : F s = fun x => ENNReal.ofReal (vectorNorm (fun i : s => u i x)) := by
    funext x
    exact finite_square_eq_vectorNorm s (fun i => u i x)
  rw [hs, eLpNorm_ofReal_eq μ (measurable_vectorNorm _ (fun i : s => hu i))
    (fun x => vectorNorm_nonneg _)]

theorem countableSquareNorm_bound {X I H : Type*} [MeasurableSpace X] [Countable I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure X} (u : I → X → H) (hu : ∀ i, Measurable (u i))
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hb : ∀ s : Finset I,
      eLpNorm (fun x => vectorNorm (fun i : s => u i x)) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm (countableSquareNorm u) (ENNReal.ofReal p) μ ≤ B := by
  rw [eLpNorm_countableSquareNorm u hu hp]
  exact iSup_le hb

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The frequency-shell kernel may have different spatial-decay and
small-parameter exponents. A power reparametrization preserves the
logarithmic combining loss. -/

namespace OAI.Analysis.Fourier.SquareFunction

open scoped ENNReal

theorem power_window_le {δ Q : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hQ : 0 ≤ Q) :
    δ ^ (Q + 1) ≤ δ :=
  Real.rpow_le_self_of_le_one hδ.le hδone (by linarith)

theorem power_window_decay {δ Q q : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hQ : 0 ≤ Q) (hq : 1 ≤ q) :
    δ ^ (-Q) ≤ (δ ^ (Q + 1)) ^ (-q) := by
  rw [← Real.rpow_mul hδ.le]
  apply Real.rpow_le_rpow_of_exponent_ge hδ hδone
  nlinarith [mul_nonneg hQ (sub_nonneg.mpr hq)]

theorem power_window_log {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q) :
    1 + Real.log (1 / δ ^ (Q + 1)) ≤
      (Q + 1) * (1 + Real.log (1 / δ)) := by
  rw [one_div, one_div, Real.log_inv, Real.log_rpow hδ, Real.log_inv]
  nlinarith

theorem power_window_log_rpow {δ Q θ : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q) (hθ : 0 ≤ θ) :
    ENNReal.ofReal (1 + Real.log (1 / δ ^ (Q + 1))) ^ θ ≤
      ENNReal.ofReal (Q + 1) ^ θ * ENNReal.ofReal (1 + Real.log (1 / δ)) ^ θ := by
  have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (power_window_log hδ hQ)) hθ
  rwa [ENNReal.ofReal_mul (by linarith : 0 ≤ Q + 1), ENNReal.mul_rpow_of_nonneg _ _ hθ] at h

theorem power_window_decay_nat {δ q : ℝ} {Q : ℕ} (hδ : 0 < δ)
    (hδone : δ ≤ 1) (hq : 1 ≤ q) :
    (δ⁻¹) ^ Q ≤ (δ ^ ((Q : ℝ) + 1)) ^ (-q) := by
  have he : (δ⁻¹) ^ Q = δ ^ (-(Q : ℝ)) := by
    rw [← Real.rpow_natCast, Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
  rw [he]
  exact power_window_decay hδ hδone (Nat.cast_nonneg Q) hq

theorem shell_combining_coefficient_le {δ Q C σ θ : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (hθ : 0 ≤ θ) (P B : ℝ≥0∞) :
    ENNReal.ofReal (C * δ ^ (Q + 1)) +
        ENNReal.ofReal (1 + Real.log (1 / δ ^ (Q + 1))) ^ θ *
          (P * ENNReal.ofReal (δ ^ (1 / 2 - σ))) +
        ENNReal.ofReal δ ^ (1 / 2 : ℝ) * B ≤
      (ENNReal.ofReal C + ENNReal.ofReal (Q + 1) ^ θ * P + B) *
        (ENNReal.ofReal (1 + Real.log (1 / δ)) ^ θ *
          ENNReal.ofReal (δ ^ (1 / 2 - σ))) := by
  let w := ENNReal.ofReal (1 + Real.log (1 / δ)) ^ θ
  let d := ENNReal.ofReal (δ ^ (1 / 2 - σ))
  have hw : 1 ≤ w := by
    have hl : (1 : ℝ) ≤ 1 + Real.log (1 / δ) := by
      have := Real.log_nonneg ((one_le_div hδ).mpr hδone)
      linarith
    simpa [w] using ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hl) hθ
  have hd : d ≤ w * d := by simpa using mul_le_mul' hw (le_refl d)
  have he : ENNReal.ofReal (δ ^ (Q + 1)) ≤ d := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδone
    linarith
  have he₂ : ENNReal.ofReal δ ^ (1 / 2 : ℝ) ≤ d := by
    rw [ENNReal.ofReal_rpow_of_pos hδ]
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδone
    linarith
  have h₁ : ENNReal.ofReal (C * δ ^ (Q + 1)) ≤ ENNReal.ofReal C * (w * d) := by
    rw [ENNReal.ofReal_mul hC]
    exact mul_le_mul' le_rfl (he.trans hd)
  have h₂ : ENNReal.ofReal (1 + Real.log (1 / δ ^ (Q + 1))) ^ θ * (P * d) ≤
      (ENNReal.ofReal (Q + 1) ^ θ * P) * (w * d) := by
    calc
      _ ≤ (ENNReal.ofReal (Q + 1) ^ θ * w) * (P * d) :=
        mul_le_mul' (power_window_log_rpow hδ hQ hθ) le_rfl
      _ = _ := by ring
  have h₃ : ENNReal.ofReal δ ^ (1 / 2 : ℝ) * B ≤ B * (w * d) := by
    exact (mul_le_mul' (he₂.trans hd) le_rfl).trans_eq (mul_comm _ _)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory Set Metric Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The norm can be replaced on a compact set away from the origin by a
globally smooth, compactly supported real function. -/
theorem exists_smooth_compact_norm_replacement {S : Set E} (hS : IsCompact S)
    (hz : (0 : E) ∉ S) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ EqOn ρ (fun x => ‖x‖) S := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hS.isClosed.isOpen_compl.mem_nhds hz)
  obtain ⟨R, hR, hRS⟩ := hS.isBounded.exists_pos_norm_le
  let a : ContDiffBump (0 : E) :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let b : ContDiffBump (0 : E) :=
    { rIn := R + 1, rOut := R + 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let ρ : E → ℝ := fun x => b x * ((1 - a x) * ‖x‖)
  refine ⟨ρ, ?_, b.hasCompactSupport.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    apply b.contDiffAt.mul
    by_cases hx : x = 0
    · subst x
      apply (show ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) 0 from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [a.eventuallyEq_one] with y hy
      simp only [hy, Pi.one_apply, sub_self, zero_mul]
    · exact (contDiffAt_const.sub a.contDiffAt).mul (contDiffAt_norm ℝ hx)
  · intro x hx
    have ha : a x = 0 := by
      apply a.zero_of_le_dist
      by_contra! hh
      have hm : x ∈ ball (0 : E) r := by
        rw [mem_ball]
        exact hh.trans (by dsimp [a] <;> linarith)
      exact hrs hm hx
    have hb : b x = 1 := by
      apply b.one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right]
      exact (hRS x hx).trans (by dsimp [b] <;> linarith)
    simp only [ρ, ha, hb, sub_zero, one_mul]

theorem schwartz_derivative_bound_upto (φ : SchwartzMap ℝ ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ C := by
  let C := ∑ i ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ 0 i φ
  refine ⟨C, Finset.sum_nonneg (fun i _ => apply_nonneg _ _), ?_⟩
  intro i hi x
  exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ i x).trans
    (Finset.single_le_sum (fun j _ => apply_nonneg _ _) (Finset.mem_range.mpr (by omega)))

omit [FiniteDimensional ℝ E] in
theorem norm_iteratedFDeriv_scaled_difference {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (r δ : ℝ) {i : ℕ} (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y => (r - ρ y) / δ) x‖ =
      |δ⁻¹| * ‖iteratedFDeriv ℝ i ρ x‖ := by
  have he : (fun y => (r - ρ y) / δ) = δ⁻¹ • (fun y => r - ρ y) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [he, iteratedFDeriv_const_smul_apply]
  · change ‖δ⁻¹ • iteratedFDeriv ℝ i ((fun _ : E => r) - ρ) x‖ = _
    rw [iteratedFDeriv_sub_apply contDiffAt_const (hρ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt]
    simp only [iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, zero_sub, norm_smul,
      Real.norm_eq_abs, norm_neg]
  · exact (contDiffAt_const.sub hρ.contDiffAt).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

omit [FiniteDimensional ℝ E] in
/-- The composition estimate keeps the singular dependence on the shell
width explicit; the radius parameter need not lie in a compact interval. -/
theorem scaled_composition_derivative_bound {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (φ : SchwartzMap ℝ ℂ) {N : ℕ} {B C : ℝ} (hB : 1 ≤ B)
    (hρB : ∀ i, 1 ≤ i → i ≤ N → ∀ x, ‖iteratedFDeriv ℝ i ρ x‖ ≤ B)
    (hφC : ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ C)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) {i : ℕ} (hi : i ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y => φ ((r - ρ y) / δ)) x‖ ≤
      (i.factorial : ℝ) * C * (B * δ⁻¹) ^ i := by
  have hinner : ContDiff ℝ ∞ (fun y => (r - ρ y) / δ) :=
    (contDiff_const.sub hρ).div_const δ
  apply norm_iteratedFDeriv_comp_le (φ.smooth ⊤) hinner (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x
  · intro j hj
    exact hφC j (hj.trans hi) _
  · intro j hj hj'
    rw [norm_iteratedFDeriv_scaled_difference hρ r δ hj x, abs_of_pos (inv_pos.mpr hδ)]
    have hiδ : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδone
    have hpB : B ≤ B ^ j := le_self_pow₀ hB (by omega)
    have hpδ : δ⁻¹ ≤ (δ⁻¹) ^ j := le_self_pow₀ hiδ (by omega)
    calc
      _ ≤ δ⁻¹ * B := mul_le_mul_of_nonneg_left (hρB j hj (hj'.trans hi) x) (inv_nonneg.mpr hδ.le)
      _ ≤ (δ⁻¹) ^ j * B ^ j := mul_le_mul hpδ hpB (by positivity) (by linarith)
      _ = _ := by rw [mul_pow]; ring

omit [FiniteDimensional ℝ E] in
theorem uniform_scaled_shell_derivative_bound {ρ : E → ℝ} {b : E → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hsρ : HasCompactSupport ρ)
    (hb : ContDiff ℝ ∞ b) (hsb : HasCompactSupport b)
    (φ : SchwartzMap ℝ ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x,
      ‖iteratedFDeriv ℝ N (fun y => φ ((r - ρ y) / δ) * b y) x‖ ≤ C * (δ⁻¹) ^ N := by
  obtain ⟨B₀, hB₀, hρB⟩ := hsρ.exists_bound_iteratedFDeriv hρ N
  obtain ⟨D, hD, hbD⟩ := hsb.exists_bound_iteratedFDeriv hb N
  obtain ⟨A, hA, hφA⟩ := schwartz_derivative_bound_upto φ N
  let B := B₀ + 1
  let c : ℕ → ℝ := fun i => (N.choose i : ℝ) * ((i.factorial : ℝ) * A * B ^ i) * D
  have hc (i : ℕ) : 0 ≤ c i := by dsimp [c, B] <;> positivity
  refine ⟨∑ i ∈ Finset.range (N + 1), c i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro r δ hδ hδone x
  have hiδ : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδone
  have hcomp : ContDiff ℝ ∞ (fun y => φ ((r - ρ y) / δ)) :=
    (φ.smooth ⊤).comp ((contDiff_const.sub hρ).div_const δ)
  calc
    _ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => φ ((r - ρ y) / δ)) x‖ *
          ‖iteratedFDeriv ℝ (N - i) b x‖ :=
      norm_iteratedFDeriv_mul_le hcomp hb x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    _ ≤ ∑ i ∈ Finset.range (N + 1), c i * (δ⁻¹) ^ N := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := by simpa using hi
      have hci := scaled_composition_derivative_bound hρ φ
        (show 1 ≤ B by dsimp [B] <;> linarith)
        (fun j _ hj y => (hρB j hj y).trans (by dsimp [B] <;> linarith))
        hφA r hδ hδone hiN x
      calc
        _ ≤ (N.choose i : ℝ) * ((i.factorial : ℝ) * A * (B * δ⁻¹) ^ i) * D :=
          mul_le_mul (mul_le_mul_of_nonneg_left hci (by positivity))
            (hbD (N - i) (Nat.sub_le _ _) x) (norm_nonneg _) (by positivity)
        _ = c i * (δ⁻¹) ^ i := by dsimp [c]; rw [mul_pow]; ring
        _ ≤ c i * (δ⁻¹) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hiδ hiN) (hc i)
    _ = _ := by rw [Finset.sum_mul]

noncomputable def annularShellSymbol (b : E → ℂ) (φ : SchwartzMap ℝ ℂ) (r δ : ℝ) : E → ℂ :=
  fun ξ => φ ((r - ‖ξ‖) / δ) * b ξ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem annularShellSymbol_eq_replaced {b : E → ℂ} {ρ : E → ℝ}
    (he : EqOn ρ (fun x => ‖x‖) (tsupport b)) (φ : SchwartzMap ℝ ℂ) (r δ : ℝ) :
    annularShellSymbol b φ r δ = fun ξ => φ ((r - ρ ξ) / δ) * b ξ := by
  funext ξ
  by_cases hξ : b ξ = 0
  · simp [annularShellSymbol, hξ]
  · simp only [annularShellSymbol, he (subset_tsupport b hξ)]

theorem contDiff_annularShellSymbol {b : E → ℂ} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hz : (0 : E) ∉ tsupport b)
    (φ : SchwartzMap ℝ ℂ) (r δ : ℝ) : ContDiff ℝ ∞ (annularShellSymbol b φ r δ) := by
  obtain ⟨ρ, hρ, _, he⟩ := exists_smooth_compact_norm_replacement hs hz
  rw [annularShellSymbol_eq_replaced he]
  exact ((φ.smooth ⊤).comp ((contDiff_const.sub hρ).div_const δ)).mul hb

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory Set Metric
open scoped ContDiff

theorem norm_iteratedFDeriv_affine_restriction
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ℂ} (hf : ContDiff ℝ ∞ f) (L : X →L[ℝ] Y) (a : Y) (j : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ j (fun y => f (a + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (a + L x)‖ * ‖L‖ ^ j := by
  have ht : ContDiff ℝ ∞ (fun y : Y => f (a + y)) := hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ j ((fun y : Y => f (a + y)) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right ht x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  simpa using (iteratedFDeriv ℝ j f (a + L x)).norm_compContinuousLinearMap_le (fun _ => L)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A common compact spatial support away from zero permits one smooth
replacement of the shell phase on the entire amplitude support. -/
theorem exists_compact_shell_phase {A : ℝ × E → ℂ}
    (hc : HasCompactSupport A) (hz : ∀ r : ℝ, (r, (0 : E)) ∉ tsupport A) :
    ∃ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ∀ z, A (WithLp.ofLp z) ≠ 0 → ψ z = -(z.fst - ‖z.snd‖) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  have hS : IsCompact (Prod.snd '' tsupport A) := hc.image continuous_snd
  have hzero : (0 : E) ∉ Prod.snd '' tsupport A := by
    rintro ⟨⟨r, x⟩, hx, he⟩
    change x = 0 at he
    subst x
    exact hz r hx
  obtain ⟨ρ, hρ, _, heρ⟩ := exists_smooth_compact_norm_replacement hS hzero
  have hc' : HasCompactSupport (fun z : WithLp 2 (ℝ × E) => A (WithLp.ofLp z)) :=
    hc.comp_homeomorph e.toHomeomorph
  obtain ⟨R, hR, hRb⟩ := hc'.isBounded.exists_pos_norm_le
  let β : ContDiffBump (0 : WithLp 2 (ℝ × E)) :=
    { rIn := R + 1, rOut := R + 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  refine ⟨fun z => -(β z * (z.fst - ρ z.snd)), ?_, ?_, ?_⟩
  · exact (β.contDiff.mul ((contDiff_fst.comp e.contDiff).sub
      (hρ.comp (contDiff_snd.comp e.contDiff)))).neg
  · exact β.hasCompactSupport.mul_right.neg
  · intro z hzA
    have hb : β z = 1 := by
      apply β.one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right]
      exact (hRb z (subset_tsupport _ hzA)).trans (by dsimp [β] <;> linarith)
    have hρz := heρ ⟨WithLp.ofLp z, subset_tsupport A hzA, rfl⟩
    change ρ z.snd = ‖z.snd‖ at hρz
    simp only [hb, one_mul, hρz]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Polynomial shell-width control remains uniform for a genuinely
radius-dependent compact smooth amplitude. -/
theorem uniform_amplitude_shell_derivative_bound {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hz : ∀ r : ℝ, (r, (0 : E)) ∉ tsupport A)
    (φ : SchwartzMap ℝ ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x,
      ‖iteratedFDeriv ℝ N (fun ξ => A (r, ξ) * φ ((r - ‖ξ‖) / δ)) x‖ ≤
        C * (δ⁻¹) ^ N := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let a : WithLp 2 (ℝ × E) → ℂ := fun z => A (WithLp.ofLp z)
  have ha' : ContDiff ℝ ∞ a := ha.comp e.contDiff
  have hc' : HasCompactSupport a := hc.comp_homeomorph e.toHomeomorph
  obtain ⟨ψ, hψ, hsψ, heψ⟩ := exists_compact_shell_phase hc hz
  obtain ⟨C, hC, hb⟩ := uniform_scaled_shell_derivative_bound hψ hsψ ha' hc' φ N
  let L : E →L[ℝ] WithLp 2 (ℝ × E) :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  refine ⟨C * ‖L‖ ^ N, by positivity, ?_⟩
  intro r δ hδ hδone x
  let F : WithLp 2 (ℝ × E) → ℂ := fun z => φ ((0 - ψ z) / δ) * a z
  have hF : ContDiff ℝ ∞ F := ((φ.smooth ⊤).comp ((contDiff_const.sub hψ).div_const δ)).mul ha'
  have he (ξ : E) : F (e.symm (r, 0) + L ξ) = A (r, ξ) * φ ((r - ‖ξ‖) / δ) := by
    have hp : e.symm (r, 0) + L ξ = e.symm (r, ξ) := by
      dsimp [L]
      rw [← map_add]
      simp
    rw [hp]
    by_cases hzA : A (r, ξ) = 0
    · simp [F, a, e, hzA]
    · have hh := heψ (e.symm (r, ξ)) hzA
      simpa [F, a, e, hh, mul_comm] using congrArg (fun t => φ ((0 - t) / δ) * A (r, ξ)) hh
  have hb' := hb 0 δ hδ hδone (e.symm (r, 0) + L x)
  have hrest := norm_iteratedFDeriv_affine_restriction hF L (e.symm (r, 0)) N x
  rw [show (fun y => F (e.symm (r, 0) + L y)) =
      (fun ξ => A (r, ξ) * φ ((r - ‖ξ‖) / δ)) by funext ξ; exact he ξ] at hrest
  exact hrest.trans (by nlinarith [mul_le_mul_of_nonneg_right hb' (pow_nonneg (norm_nonneg L) N)])

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory Set FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def amplitudeShellFunction (A : ℝ × E → ℂ) (φ : SchwartzMap ℝ ℂ)
    (r δ : ℝ) (ξ : E) : ℂ := A (r, ξ) * φ ((r - ‖ξ‖) / δ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem amplitudeShellFunction_support (A : ℝ × E → ℂ)
    (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (r δ : ℝ) :
    tsupport (amplitudeShellFunction A φ r δ) ⊆ Prod.snd '' tsupport A := by
  apply closure_minimal _ (hc.image continuous_snd).isClosed
  intro ξ hξ
  refine ⟨(r, ξ), subset_tsupport A ?_, rfl⟩
  intro hz
  exact hξ (by simp [amplitudeShellFunction, hz])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_amplitudeShellFunction {A : ℝ × E → ℂ}
    (hc : HasCompactSupport A) (φ : SchwartzMap ℝ ℂ) (r δ : ℝ) :
    HasCompactSupport (amplitudeShellFunction A φ r δ) :=
  (hc.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
    (amplitudeShellFunction_support A hc φ r δ)

omit [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_amplitudeShellFunction {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hz : ∀ r : ℝ, (r, (0 : E)) ∉ tsupport A)
    (φ : SchwartzMap ℝ ℂ) (r δ : ℝ) : ContDiff ℝ ∞ (amplitudeShellFunction A φ r δ) := by
  have hAr : ContDiff ℝ ∞ (fun ξ : E => A (r, ξ)) := ha.comp (contDiff_const.prodMk contDiff_id)
  have hzAr : (0 : E) ∉ tsupport (fun ξ : E => A (r, ξ)) := by
    intro hn
    exact hz r (tsupport_comp_subset_preimage A (continuous_const.prodMk continuous_id) hn)
  have he : amplitudeShellFunction A φ r δ =
      annularShellSymbol (fun ξ => A (r, ξ)) φ r δ := by
    funext ξ
    exact mul_comm _ _
  rw [he]
  exact contDiff_annularShellSymbol hAr (hasCompactSupport_space_slice hc r) hzAr φ r δ

noncomputable def amplitudeShellSchwartz {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hz : ∀ r : ℝ, (r, (0 : E)) ∉ tsupport A)
    (φ : SchwartzMap ℝ ℂ) (r δ : ℝ) : SchwartzMap E ℂ :=
  (hasCompactSupport_amplitudeShellFunction hc φ r δ).toSchwartzMap
    (contDiff_amplitudeShellFunction ha hc hz φ r δ)

omit [MeasurableSpace E] [BorelSpace E] in
theorem uniform_amplitudeShell_seminorm_bound {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hz : ∀ r : ℝ, (r, (0 : E)) ∉ tsupport A)
    (φ : SchwartzMap ℝ ℂ) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r δ : ℝ, 0 < δ → δ ≤ 1 →
      SchwartzMap.seminorm ℝ k N (amplitudeShellSchwartz ha hc hz φ r δ) ≤ C * (δ⁻¹) ^ N := by
  obtain ⟨D, hD, hbnd⟩ := uniform_amplitude_shell_derivative_bound ha hc hz φ N
  obtain ⟨R, hR, hRS⟩ := (hc.image continuous_snd).isBounded.exists_pos_norm_le
  refine ⟨R ^ k * D, by positivity, ?_⟩
  intro r δ hδ hδone
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ N (amplitudeShellFunction A φ r δ) x‖ ≤ _
  by_cases hx : x ∈ Prod.snd '' tsupport A
  · calc
      _ ≤ R ^ k * (D * (δ⁻¹) ^ N) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hRS x hx) k)
          (hbnd r δ hδ hδone x) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hzD : iteratedFDeriv ℝ N (amplitudeShellFunction A φ r δ) x = 0 := by
      by_contra hn
      exact hx (amplitudeShellFunction_support A hc φ r δ (support_iteratedFDeriv_subset N hn))
    rw [hzD, norm_zero, mul_zero]
    positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem uniform_amplitudeShell_finite_seminorm_bound {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hz : ∀ r : ℝ, (r, (0 : E)) ∉ tsupport A)
    (φ : SchwartzMap ℝ ℂ) (s : Finset (ℕ × ℕ)) :
    ∃ Q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r δ : ℝ, 0 < δ → δ ≤ 1 →
      s.sup (schwartzSeminormFamily ℝ E ℂ) (amplitudeShellSchwartz ha hc hz φ r δ) ≤
        C * (δ⁻¹) ^ Q := by
  choose C hC hbnd using fun m : ℕ × ℕ => uniform_amplitudeShell_seminorm_bound ha hc hz φ m.1 m.2
  refine ⟨s.sup Prod.snd, ∑ m ∈ s, C m, Finset.sum_nonneg (fun m _ => hC m), ?_⟩
  intro r δ hδ hδone
  calc
    _ ≤ ∑ m ∈ s, schwartzSeminormFamily ℝ E ℂ m (amplitudeShellSchwartz ha hc hz φ r δ) := by
      have h := (Seminorm.finset_sup_le_sum (schwartzSeminormFamily ℝ E ℂ) s)
        (amplitudeShellSchwartz ha hc hz φ r δ)
      change _ ≤ FunLike.coeAddMonoidHom _ _ _ (∑ m ∈ s, schwartzSeminormFamily ℝ E ℂ m)
        (amplitudeShellSchwartz ha hc hz φ r δ) at h
      simp only [map_sum, Finset.sum_apply] at h
      convert h using 1
      all_goals try with_reducible_and_instances rfl
      congr 1
    _ ≤ ∑ m ∈ s, C m * (δ⁻¹) ^ (s.sup Prod.snd) := by
      apply Finset.sum_le_sum
      intro m hm
      exact (hbnd m r δ hδ hδone).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ((one_le_inv₀ hδ).2 hδone) (Finset.le_sup hm)) (hC m))
    _ = _ := by rw [Finset.sum_mul]

theorem uniform_amplitudeShell_inverse_decay {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hz : ∀ r : ℝ, (r, (0 : E)) ∉ tsupport A)
    (φ : SchwartzMap ℝ ℂ) (q : ℕ) :
    ∃ Q : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ r δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : E,
      ‖𝓕⁻ (amplitudeShellFunction A φ r δ) x‖ ≤
        C * (δ⁻¹) ^ Q * (1 + ‖x‖) ^ (-(q : ℝ)) ∧
      ‖fderiv ℝ (𝓕⁻ (amplitudeShellFunction A φ r δ)) x‖ ≤
        C * (δ⁻¹) ^ Q * (1 + ‖x‖) ^ (-(q : ℝ)) := by
  let p := schwartzSeminormFamily ℝ E ℂ
  let t : Seminorm ℝ (SchwartzMap E ℂ) := (Finset.Iic (q, 1)).sup p
  let F := fourierInvCLM ℝ (SchwartzMap E ℂ)
  have ht : Continuous t := Seminorm.continuous_finsetSup fun m _ =>
    (schwartz_withSeminorms ℝ E ℂ).continuous_seminorm m
  have htF : Continuous (t.comp F.toLinearMap) := ht.comp F.continuous
  obtain ⟨s, B, _, hB⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ E ℂ) (t.comp F.toLinearMap) htF
  obtain ⟨Q, D, hD, hDb⟩ := uniform_amplitudeShell_finite_seminorm_bound ha hc hz φ s
  let C := 2 ^ q * (B : ℝ) * D + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  refine ⟨Q, C, hC, ?_⟩
  intro r δ hδ hδone x
  let f := amplitudeShellSchwartz ha hc hz φ r δ
  let K : SchwartzMap E ℂ := 𝓕⁻ f
  have htK : t K ≤ (B : ℝ) * D * (δ⁻¹) ^ Q := by
    calc
      _ ≤ (B : ℝ) * s.sup p f := hB f
      _ ≤ (B : ℝ) * (D * (δ⁻¹) ^ Q) :=
        mul_le_mul_of_nonneg_left (hDb r δ hδ hδone) B.coe_nonneg
      _ = _ := by ring
  have hbound (j : ℕ) (hj : j ≤ 1) :
      ‖iteratedFDeriv ℝ j K x‖ ≤ C * (δ⁻¹) ^ Q * (1 + ‖x‖) ^ (-(q : ℝ)) := by
    have hx : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hx q)).mpr
    calc
      _ = (1 + ‖x‖) ^ q * ‖iteratedFDeriv ℝ j K x‖ := by ring
      _ ≤ 2 ^ q * t K :=
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (q, 1)) le_rfl hj K x
      _ ≤ 2 ^ q * ((B : ℝ) * D * (δ⁻¹) ^ Q) :=
        mul_le_mul_of_nonneg_left htK (by positivity)
      _ ≤ C * (δ⁻¹) ^ Q := by dsimp [C] <;> nlinarith [pow_nonneg (inv_nonneg.mpr hδ.le) Q]
  have he : (K : E → ℂ) = 𝓕⁻ (amplitudeShellFunction A φ r δ) := SchwartzMap.fourierInv_coe f
  rw [← he]
  constructor
  · simpa using hbound 0 (by omega)
  · simpa only [norm_iteratedFDeriv_one] using hbound 1 le_rfl

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory FourierTransform
open scoped ContDiff

/-- Uniform polynomial width loss and arbitrary spatial decay for a smooth
compact radius-dependent shell amplitude supported away from zero frequency. -/
theorem amplitudeShellKernel_polynomial_decay {n : ℕ} {A : ℝ × Space n → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hz : ∀ r : ℝ, (r, (0 : Space n)) ∉ tsupport A)
    (φ : SchwartzMap ℝ ℂ) (q : ℕ) :
    ∃ Q : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : Space n,
      ‖OAI.Analysis.Fourier.SquareFunction.amplitudeShellKernel A ha.continuous φ δ x‖ ≤
        C * (δ⁻¹) ^ Q * (1 + ‖x‖) ^ (-(q : ℝ)) ∧
      ‖fderiv ℝ (OAI.Analysis.Fourier.SquareFunction.amplitudeShellKernel A ha.continuous φ δ) x‖ ≤
        C * (δ⁻¹) ^ Q * (1 + ‖x‖) ^ (-(q : ℝ)) := by
  obtain ⟨Q, C, hC, hbnd⟩ := uniform_amplitudeShell_inverse_decay ha hc hz φ q
  refine ⟨Q, C, hC, ?_⟩
  intro δ hδ hδone x
  have hm := OAI.Analysis.Fourier.SquareFunction.continuous_amplitudeShellSymbol A ha.continuous φ δ
  have hmc := OAI.Analysis.Fourier.SquareFunction.hasCompactSupport_amplitudeShellSymbol A ha.continuous hc φ δ
  have hB : 0 ≤ C * (δ⁻¹) ^ Q * (1 + ‖x‖) ^ (-(q : ℝ)) := by positivity
  constructor
  · apply OAI.Analysis.Fourier.SquareFunction.norm_radiusFourierKernel_le (hm.integrable_of_hasCompactSupport hmc) x hB
    intro r
    exact (hbnd r δ hδ hδone x).1
  · apply OAI.Analysis.Fourier.SquareFunction.norm_fderiv_radiusFourierKernel_le hm hmc x hB
    intro r
    exact (hbnd r δ hδ hδone x).2

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The all-dyadic square-function estimate with a smooth compact amplitude.
All scalar bounds and quantitative kernel assumptions are discharged. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable def dyadicAmplitudeShellHilbert {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : Space n → ℂ)
    (k : ℤ) : Space n → RadiusHilbert :=
  convolveKernel (dilatedKernel (amplitudeShellKernel A hA φ δ) ((2 : ℝ) ^ k)) f

noncomputable def dyadicAmplitudeShellSquare {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : Space n → ℂ) :
    Space n → ℝ≥0∞ :=
  countableSquareNorm (dyadicAmplitudeShellHilbert A hA φ δ f)

theorem localSmoothing_dyadicAmplitudeShellSquare (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n N : ℕ} (hn : 2 ≤ n) {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
    (hzA : ∀ r, (r, (0 : Space n)) ∉ tsupport A)
    {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzψ : (0 : Space n) ∉ tsupport ψ)
    (hcut : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (hAχ : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1)
    (hband : ∀ ξ, ψ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (dyadicAmplitudeShellSquare A hA.continuous φ δ f) (ENNReal.ofReal p) volume ≤
        D * ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) *
          ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
            eLpNorm f (ENNReal.ofReal p) volume := by
  classical
  let : NeZero n := ⟨by omega⟩
  let : MeasurableSpace RadiusHilbert := borel RadiusHilbert
  let : BorelSpace RadiusHilbert := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  have hσ : 0 ≤ OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε := by
    have : 0 ≤ OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := le_max_left _ _
    linarith
  obtain ⟨Q, C, hC, hdecay⟩ :=
    OAI.Analysis.Fourier.WavePackets.amplitudeShellKernel_polynomial_decay hA hcA hzA φ (n + 2)
  obtain ⟨L, hL, hcombine⟩ := combining_annular_kernel_family
    (H := RadiusHilbert) hψ hcψ hband hp
  obtain ⟨P, hP, hop⟩ := localSmoothing_amplitudeShellKernel_integrable hls hn hA hcA
    hχ hcχ hψ hcψ hzψ hcut hAχ φ hp.le hε
  obtain ⟨B, hB, htwo⟩ := amplitudeShellKernel_two_integrable hA hcA φ
  let E := ENNReal.ofReal C + ENNReal.ofReal ((Q : ℝ) + 1) ^ (1 / 2 - 1 / p) * P + B
  let D := (combiningLogConstant n p ((n : ℝ) + 2) * E) * ENNReal.ofReal L
  have hE : E ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hθ ENNReal.ofReal_ne_top) hP⟩, hB⟩
  refine ⟨D, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (combiningLogConstant_ne_top hp) hE) ENNReal.ofReal_ne_top, ?_⟩
  intro δ hδ hδone f
  let τ := δ ^ ((Q : ℝ) + 1)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hδ _
  have hτone : τ ≤ 1 := (power_window_le hδ hδone (Nat.cast_nonneg Q)).trans hδone
  have hq : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
  have hqone : 1 ≤ (n : ℝ) + 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hkernel (x : Space n) : ‖amplitudeShellKernel A hA.continuous φ δ x‖ ≤
      (C * τ ^ (-((n : ℝ) + 2))) * (‖x‖ + 1) ^ (-((n : ℝ) + 2)) := by
    have hd := (hdecay δ hδ hδone x).1
    simp only [Nat.cast_add, Nat.cast_ofNat] at hd
    rw [add_comm 1 ‖x‖] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (power_window_decay_nat (Q := Q) hδ hδone hqone) hC.le)
      (Real.rpow_nonneg (by positivity : 0 ≤ ‖x‖ + 1) _))
  have hderiv (x : Space n) : ‖fderiv ℝ (amplitudeShellKernel A hA.continuous φ δ) x‖ ≤
      (C * τ ^ (-((n : ℝ) + 2))) * (‖x‖ + 1) ^ (-((n : ℝ) + 2)) := by
    have hd := (hdecay δ hδ hδone x).2
    simp only [Nat.cast_add, Nat.cast_ofNat] at hd
    rw [add_comm 1 ‖x‖] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (power_window_decay_nat (Q := Q) hδ hδone hqone) hC.le)
      (Real.rpow_nonneg (by positivity : 0 ≤ ‖x‖ + 1) _))
  have hkd := differentiable_amplitudeShellKernel A hA.continuous hcA φ δ
  have hki : Integrable (amplitudeShellKernel A hA.continuous φ δ) := by
    apply integrable_of_polynomial_decay (a := 1) (C := C * τ ^ (-((n : ℝ) + 2)))
      (by norm_num) (show (n : ℝ) < (n : ℝ) + 2 by linarith) hkd.continuous.aestronglyMeasurable
    simpa only [one_pow, mul_one, one_mul] using hkernel
  have hmeas (k : ℤ) : Measurable (dyadicAmplitudeShellHilbert A hA.continuous φ δ f k) := by
    have hdk : Continuous (dilatedKernel (amplitudeShellKernel A hA.continuous φ δ) ((2 : ℝ) ^ k)) := by
      have hs : Continuous (fun x : Space n => ((2 : ℝ) ^ k) • x) :=
        continuous_id.const_smul ((2 : ℝ) ^ k)
      unfold dilatedKernel
      exact (hkd.continuous.comp hs).const_smul ((((2 : ℝ) ^ k) ^ n : ℝ) : ℂ)
    apply Continuous.measurable
    apply continuous_convolveKernel f.integrable hdk
    refine ⟨(C * τ ^ (-((n : ℝ) + 2))) * ((2 : ℝ) ^ k) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) (by positivity)
      (by positivity) (dilatedKernel_decay (by positivity) hkernel) x
  have hAψ : ∀ r ξ, A (r, ξ) ≠ 0 → ψ ((2 * Real.pi) • ξ) = 1 := by
    intro r ξ ha
    exact hcut _ (by rw [hAχ r ξ ha]; exact one_ne_zero)
  apply countableSquareNorm_bound _ hmeas (by linarith)
  intro s
  have htwofinite : ENNReal.ofReal δ ^ (1 / 2 : ℝ) * B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hB
  have hb := hcombine (amplitudeShellKernel A hA.continuous φ δ) hkd
    (fun a ha f x => convolve_dilated_amplitudeShellKernel_annularProject
      hA.continuous hcA hψ hcψ hAψ φ δ ha f x)
    s f hq hC.le hτ hτone hkernel hderiv
    (B₂ := ENNReal.ofReal δ ^ (1 / 2 : ℝ) * B)
    (Bₚ := P * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) htwofinite
    (htwo δ hδ hki) (hop δ hδ hδone hki)
  have hc := shell_combining_coefficient_le hδ hδone (Nat.cast_nonneg Q) hC.le hσ hθ P B
  refine hb.trans ?_
  calc
    _ ≤ ((combiningLogConstant n p ((n : ℝ) + 2) *
        (E * (ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) *
          ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))))) * ENNReal.ofReal L) *
          eLpNorm f (ENNReal.ofReal p) volume :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc) le_rfl) le_rfl
    _ = _ := by dsimp [D] <;> ring

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Exact spatial dilation for classical Fourier multipliers in the cycles
normalization used by the square-function kernels. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform

theorem fourier_dilate_cycles {n : ℕ} (f : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (ξ : Space n) :
    𝓕 (fun x => f (r • x)) ξ = (r ^ n)⁻¹ • 𝓕 f (r⁻¹ • ξ) := by
  rw [← OAI.Analysis.Fourier.Wave.angularFourier_scaled, OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate f hr,
    smul_comm r⁻¹ (2 * Real.pi) ξ, OAI.Analysis.Fourier.Wave.angularFourier_scaled]

theorem fourierInv_dilate_cycles {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (g : Space n → H)
    {r : ℝ} (hr : 0 < r) (x : Space n) :
    𝓕⁻ (fun ξ => g (r • ξ)) x = (r ^ n)⁻¹ • 𝓕⁻ g (r⁻¹ • x) := by
  have hid (ξ : Space n) : spatialPhase (r⁻¹ • x) (r • ξ) = spatialPhase x ξ := by
    unfold spatialPhase
    rw [real_inner_smul_left, inner_smul_right]
    congr 3
    field_simp
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ => spatialPhase (r⁻¹ • x) ξ • g ξ) r (hR := hr.le)
  simpa only [hid, Space, finrank_euclideanSpace_fin, fourierInv_eq_spatialPhase_smul] using h

theorem fourierInv_smul_real_cycles {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (g : Space n → H) (c : ℝ) (x : Space n) :
    𝓕⁻ (fun ξ => c • g ξ) x = c • 𝓕⁻ g x := by
  rw [fourierInv_eq_spatialPhase_smul, fourierInv_eq_spatialPhase_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  exact smul_comm _ _ _

theorem fourierMultiplier_dilate_cycles {n : ℕ} (m f : Space n → ℂ)
    {r : ℝ} (hr : 0 < r) (x : Space n) :
    𝓕⁻ (fun ξ => m ξ * 𝓕 (fun y => f (r • y)) ξ) x =
      𝓕⁻ (fun ξ => m (r • ξ) * 𝓕 f ξ) (r • x) := by
  let g : Space n → ℂ := fun ξ => m (r • ξ) * 𝓕 f ξ
  have he : (fun ξ => m ξ * 𝓕 (fun y => f (r • y)) ξ) =
      fun ξ => (r ^ n)⁻¹ • g (r⁻¹ • ξ) := by
    funext ξ
    rw [fourier_dilate_cycles f hr]
    simp only [g, smul_inv_smul₀ hr.ne', Complex.real_smul]
    ring
  rw [he]
  rw [fourierInv_smul_real_cycles]
  rw [fourierInv_dilate_cycles g (inv_pos.mpr hr)]
  simp only [inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hr.ne'), one_smul, g]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The actual radius profile represented by the amplitude-shell convolution,
including every spatial dilation. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal ContDiff

noncomputable def amplitudeShellProfile {n : ℕ} (A : ℝ × Space n → ℂ)
    (φ : SchwartzMap ℝ ℂ) (δ a : ℝ) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) (r : ℝ) : ℂ :=
  𝓕⁻ (fun ξ : Space n => A (r, a⁻¹ • ξ) * φ ((r - a⁻¹ * ‖ξ‖) / δ) *
    𝓕 (f : Space n → ℂ) ξ) x

theorem amplitudeShellRadiusMap_dilate {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hcA : HasCompactSupport A)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) (r : RadiusInterval) :
    amplitudeShellRadiusMap A hA φ δ
        (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate a⁻¹ (inv_ne_zero ha.ne') f) (a • x) r =
      amplitudeShellProfile A φ δ a f x r := by
  rw [amplitudeShellRadiusMap_apply A hA hcA]
  let m : Space n → ℂ := fun ξ => A (r, ξ) * φ (((r : ℝ) - ‖ξ‖) / δ)
  change 𝓕⁻ (fun ξ => m ξ * 𝓕 (fun y => f (a⁻¹ • y)) ξ) (a • x) = _
  rw [fourierMultiplier_dilate_cycles m f (inv_pos.mpr ha), inv_smul_smul₀ ha.ne']
  unfold amplitudeShellProfile
  apply congrArg (fun b : Space n → ℂ => 𝓕⁻ b x)
  funext ξ
  simp only [m, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]

theorem convolve_dilated_amplitudeShellKernel_hilbert {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hcA : HasCompactSupport A)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    convolveKernel (dilatedKernel (amplitudeShellKernel A hA φ δ) a) f x =
      amplitudeShellHilbert A hA φ δ
        (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate a⁻¹ (inv_ne_zero ha.ne') f) (a • x) := by
  rw [convolve_dilatedKernel _ _ ha]
  exact convolve_amplitudeShellKernel A hA hcA φ δ
    (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate a⁻¹ (inv_ne_zero ha.ne') f) (a • x)

theorem enorm_convolve_dilated_amplitudeShellKernel {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hcA : HasCompactSupport A)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖convolveKernel (dilatedKernel (amplitudeShellKernel A hA φ δ) a) f x‖ₑ =
      eLpNorm (amplitudeShellProfile A φ δ a f x) 2
        (volume.restrict (Icc (1 : ℝ) 2)) := by
  rw [convolve_dilated_amplitudeShellKernel_hilbert hA hcA φ δ ha f x]
  unfold amplitudeShellHilbert
  rw [enorm_radiusToL2]
  have he := funext (amplitudeShellRadiusMap_dilate hA hcA φ δ ha f x)
  rw [he, eLpNorm_radius_restriction]

theorem dyadicAmplitudeShellSquare_eq_radius_norms {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hcA : HasCompactSupport A)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dyadicAmplitudeShellSquare A hA φ δ f x =
      (∑' k : ℤ, eLpNorm (amplitudeShellProfile A φ δ ((2 : ℝ) ^ k) f x) 2
        (volume.restrict (Icc (1 : ℝ) 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  unfold dyadicAmplitudeShellSquare countableSquareNorm dyadicAmplitudeShellHilbert
  congr 1
  apply tsum_congr
  intro k
  rw [enorm_convolve_dilated_amplitudeShellKernel hA hcA φ δ (by positivity)]

theorem continuous_dyadicAmplitudeShellHilbert {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hcA : HasCompactSupport A)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ) (k : ℤ) :
    Continuous (dyadicAmplitudeShellHilbert A hA φ δ f k) := by
  have hk : 0 < (2 : ℝ) ^ k := by positivity
  have he := funext (convolve_dilated_amplitudeShellKernel_hilbert hA hcA φ δ hk f)
  change Continuous (convolveKernel (dilatedKernel (amplitudeShellKernel A hA φ δ) (2 ^ k)) f)
  rw [he]
  exact (continuous_amplitudeShellHilbert A hA hcA φ δ _).comp
    (continuous_id.const_smul ((2 : ℝ) ^ k))

theorem measurable_dyadicAmplitudeShellSquare {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hcA : HasCompactSupport A)
    (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Measurable (dyadicAmplitudeShellSquare A hA φ δ f) := by
  let : MeasurableSpace RadiusHilbert := borel RadiusHilbert
  let : BorelSpace RadiusHilbert := ⟨rfl⟩
  unfold dyadicAmplitudeShellSquare countableSquareNorm
  exact (Measurable.tsum (fun k =>
    (continuous_dyadicAmplitudeShellHilbert hA hcA φ δ f k).measurable.enorm.pow_const _)).pow_const _

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Dominated convergence for actual Fourier integrals, in a form suited
to dyadic multiplier decompositions. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Filter
open scoped Topology

theorem tendsto_fourierInv_of_dominated {n : ℕ}
    {u : ℕ → Space n → ℂ} {v : Space n → ℂ} {B : Space n → ℝ}
    (hu : ∀ j, AEStronglyMeasurable (u j) volume) (hB : Integrable B)
    (hb : ∀ j, ∀ᵐ ξ ∂volume, ‖u j ξ‖ ≤ B ξ)
    (hv : ∀ᵐ ξ ∂volume, Tendsto (fun j => u j ξ) atTop (𝓝 (v ξ)))
    (x : Space n) : Tendsto (fun j => 𝓕⁻ (u j) x) atTop (𝓝 (𝓕⁻ v x)) := by
  simp only [fourierInv_eq_spatialPhase_smul]
  apply tendsto_integral_of_dominated_convergence B
    (fun j => (continuous_spatialPhase x).aestronglyMeasurable.smul (hu j)) hB
  · intro j
    filter_upwards [hb j] with ξ hξ
    change ‖spatialPhase x ξ • u j ξ‖ ≤ B ξ
    simpa only [Pi.smul_apply, norm_smul, norm_spatialPhase, one_mul] using hξ
  · filter_upwards [hv] with ξ hξ
    exact tendsto_const_nhds.smul hξ

theorem fourierInv_finset_sum {n : ℕ} {ι : Type*}
    (s : Finset ι) (u : ι → Space n → ℂ) (hu : ∀ i ∈ s, Integrable (u i))
    (x : Space n) :
    𝓕⁻ (fun ξ => ∑ i ∈ s, u i ξ) x = ∑ i ∈ s, 𝓕⁻ (u i) x := by
  simp only [fourierInv_eq_spatialPhase_smul, smul_eq_mul, Finset.mul_sum]
  exact integral_finsetSum s (fun i hi => integrable_spatialPhase_mul x (hu i hi))

theorem tendsto_sum_fourierInv_of_dominated {n : ℕ}
    {u : ℕ → Space n → ℂ} {v : Space n → ℂ} {B : Space n → ℝ}
    (hu : ∀ j, Integrable (u j)) (hB : Integrable B)
    (hb : ∀ N, ∀ᵐ ξ ∂volume, ‖∑ j ∈ Finset.range N, u j ξ‖ ≤ B ξ)
    (hv : ∀ᵐ ξ ∂volume,
      Tendsto (fun N => ∑ j ∈ Finset.range N, u j ξ) atTop (𝓝 (v ξ)))
    (x : Space n) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, 𝓕⁻ (u j) x) atTop (𝓝 (𝓕⁻ v x)) := by
  have H := tendsto_fourierInv_of_dominated
    (fun N => (MeasureTheory.integrable_finsetSum _ (fun j _ => hu j)).aestronglyMeasurable) hB hb hv x
  simpa only [fourierInv_finset_sum (Finset.range _) u (fun j _ => hu j) x] using H

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Identification of the singular boundary series with the actual inverse
Fourier integral. Integrability is needed only at almost every radius. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set Filter
open scoped ENNReal Topology

noncomputable def boundaryRadiusDerivative {n : ℕ} (α r : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℂ :=
  𝓕⁻ (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
    (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ‖ξ‖)) : ℂ) * (𝓕 f) ξ) x

theorem dyadicShellWidth_power_coefficient (J j : ℕ) (a : ℝ) :
    dyadicShellWidth J j ^ a = ((2 : ℝ) ^ (J + j)) ^ (-a) := by
  rw [← inv_dyadicShellWidth, Real.inv_rpow (dyadicShellWidth_pos J j).le,
    Real.rpow_neg (dyadicShellWidth_pos J j).le, inv_inv]

noncomputable def boundaryShellSymbol {n : ℕ} (A : ℝ × Space n → ℂ)
    (α r : ℝ) (f : SchwartzMap (Space n) ℂ) (j : ℕ) (ξ : Space n) : ℂ :=
  Complex.ofReal (((2 : ℝ) ^ (2 + j)) ^ (-(α - 1))) * A (r, ξ) *
    OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1) ((2 : ℝ) ^ (2 + j) * (r - ‖ξ‖)) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ

theorem integrable_boundaryShellSymbol {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hc : HasCompactSupport A) (α r : ℝ)
    (f : SchwartzMap (Space n) ℂ) (j : ℕ) :
    Integrable (boundaryShellSymbol A α r f j) := by
  have hp := (OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1)).continuous
  have hf := (𝓕 f).continuous
  apply Continuous.integrable_of_hasCompactSupport (by unfold boundaryShellSymbol; fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  intro ξ hξ
  refine ⟨(r, ξ), subset_tsupport A ?_, rfl⟩
  intro hz
  exact hξ (by simp only [boundaryShellSymbol, hz, mul_zero, zero_mul])

theorem norm_sum_boundaryShellSymbol {n : ℕ} {A : ℝ × Space n → ℂ} {α r : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (ha : ∀ ξ : Space n, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
      A (r, ξ) = (2 * α * ‖ξ‖ ^ 2 * r ^ (-2 * α) * (r + ‖ξ‖) ^ (α - 1) : ℝ))
    (f : SchwartzMap (Space n) ℂ) (N : ℕ) (ξ : Space n) :
    ‖∑ j ∈ Finset.range N, boundaryShellSymbol A α r f j ξ‖ ≤
      ‖(radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ‖ := by
  simp only [boundaryShellSymbol, ← Finset.sum_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_radiusMultiplier_boundary_partial_sum (norm_nonneg ξ) hr1 hr2 (A (r, ξ))
      (ha ξ) (by norm_num) N) (norm_nonneg _)

theorem boundaryShellSymbol_hasSum {n : ℕ} {A : ℝ × Space n → ℂ} {α r : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (ha : ∀ ξ : Space n, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
      A (r, ξ) = (2 * α * ‖ξ‖ ^ 2 * r ^ (-2 * α) * (r + ‖ξ‖) ^ (α - 1) : ℝ))
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    HasSum (fun j => boundaryShellSymbol A α r f j ξ)
      ((radiusMultiplier α ‖ξ‖ r : ℂ) *
        (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ‖ξ‖)) : ℂ) *
          (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  have H := hasSum_radiusMultiplier_boundary (norm_nonneg ξ) hr1 hr2 (A (r, ξ)) (ha ξ)
  exact H.mul_right ((𝓕 f : SchwartzMap (Space n) ℂ) ξ)

theorem boundaryRadiusDerivative_tendsto {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hc : HasCompactSupport A) {α r : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (ha : ∀ ξ : Space n, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
      A (r, ξ) = (2 * α * ‖ξ‖ ^ 2 * r ^ (-2 * α) * (r + ‖ξ‖) ^ (α - 1) : ℝ))
    (f : SchwartzMap (Space n) ℂ)
    (hi : Integrable (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ))
    (x : Space n) :
    Tendsto (fun N => ∑ j ∈ Finset.range N,
      Complex.ofReal (dyadicShellWidth 2 j ^ (α - 1)) *
        amplitudeShellRadiusMap A hA (OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1))
          (dyadicShellWidth 2 j) f x ⟨r, hr1, hr2⟩)
      atTop (𝓝 (boundaryRadiusDerivative α r f x)) := by
  let u := boundaryShellSymbol A α r f
  have H := tendsto_sum_fourierInv_of_dominated (n := n) (u := u)
    (v := fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ‖ξ‖)) : ℂ) *
        (𝓕 f : SchwartzMap (Space n) ℂ) ξ)
    (B := fun ξ : Space n => ‖(radiusMultiplier α ‖ξ‖ r : ℂ) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ‖)
    (integrable_boundaryShellSymbol hA hc α r f) hi.norm
    (fun N => Eventually.of_forall (norm_sum_boundaryShellSymbol hr1 hr2 ha f N))
    (Eventually.of_forall fun ξ => (boundaryShellSymbol_hasSum hr1 hr2 ha f ξ).tendsto_sum_nat) x
  have he (j : ℕ) : 𝓕⁻ (u j) x =
      Complex.ofReal (dyadicShellWidth 2 j ^ (α - 1)) *
        amplitudeShellRadiusMap A hA (OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1))
          (dyadicShellWidth 2 j) f x ⟨r, hr1, hr2⟩ := by
    rw [amplitudeShellRadiusMap_apply A hA hc]
    simp only [fourierInv_eq_spatialPhase_smul, smul_eq_mul, u, boundaryShellSymbol,
      dyadicShellWidth_power_coefficient]
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ξ
    dsimp only
    rw [div_eq_mul_inv, inv_dyadicShellWidth]
    simp only [mul_comm (r - ‖ξ‖) ((2 : ℝ) ^ (2 + j)), ← SchwartzMap.fourier_coe]
    ring
  simpa only [he, boundaryRadiusDerivative] using H

theorem ae_integrable_radius_symbol_schwartz {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      Integrable (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ) := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) f₂ = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  filter_upwards [ae_memLp_radius_symbol hα f₂] with r hr
  apply integrable_radius_symbol (n := n) α r
    ((𝓕 f : SchwartzMap (Space n) ℂ) : Space n → ℂ)
  have hcoe : (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f₂) ξ) =ᵐ[volume]
      (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ) := by
    rw [hF]
    filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ]
  exact (memLp_congr_ae hcoe).mp hr

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Nested fixed annular cutoffs for the cycles-frequency shell interval. -/

namespace OAI.Analysis.Fourier.SquareFunction

open scoped ContDiff

theorem exists_stein_boundary_cutoffs (n : ℕ) :
    ∃ χ ψ : Space n → ℂ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (0 : Space n) ∉ tsupport ψ ∧
      (∀ ξ, 1 / 4 ≤ ‖ξ‖ → ‖ξ‖ ≤ 3 → χ ((2 * Real.pi) • ξ) = 1) ∧
      (∀ ξ, χ ξ ≠ 0 → ψ ξ = 1) ∧
      (∀ ξ, ψ ξ ≠ 0 → (2 : ℝ) ^ (-(6 : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (6 : ℤ)) := by
  have hπ := Real.pi_pos
  obtain ⟨χ, hχ, hcχ, _, hχone, hχsupp⟩ :=
    OAI.Analysis.Fourier.BochnerRiesz.exists_annular_cutoff (n := n)
      (a := Real.pi / 4) (b := Real.pi / 2) (c := 6 * Real.pi) (d := 8 * Real.pi)
      (by positivity) (by linarith) (by linarith) (by linarith)
  obtain ⟨ψ, hψ, hcψ, hzψ, hψone, hψsupp⟩ :=
    OAI.Analysis.Fourier.BochnerRiesz.exists_annular_cutoff (n := n)
      (a := Real.pi / 8) (b := Real.pi / 4) (c := 8 * Real.pi) (d := 16 * Real.pi)
      (by positivity) (by linarith) (by linarith) (by linarith)
  refine ⟨χ, ψ, hχ, hcχ, hψ, hcψ, hzψ, ?_, ?_, ?_⟩
  · intro ξ hlo hhi
    apply hχone
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith
  · intro ξ hξ
    exact hψone ξ (hχsupp ξ hξ).1.le (hχsupp ξ hξ).2.le
  · intro ξ hξ
    obtain ⟨hlo, hhi⟩ := hψsupp ξ hξ
    norm_num
    constructor
    · linarith [Real.pi_gt_three]
    · linarith [Real.pi_lt_four]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Summation of all singular boundary shells at the strict Stein index. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable def boundaryShellEnvelope {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (α : ℝ) (J : ℕ) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (dyadicShellWidth J j ^ (α - 1)) *
    dyadicAmplitudeShellSquare A hA (OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1))
      (dyadicShellWidth J j) f x

theorem localSmoothing_boundaryShellEnvelope (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
    (hzA : ∀ r, (r, (0 : Space n)) ∉ tsupport A)
    (hband : ∀ r ξ, A (r, ξ) ≠ 0 → 1 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3)
    {p α : ℝ} (hp : 2 < p) (hα : 1 / 2 + OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < α) (J : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (boundaryShellEnvelope A hA.continuous α J f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨χ, ψ, hχ, hcχ, hψ, hcψ, hzψ, hχone, hχψ, hψband⟩ :=
    exists_stein_boundary_cutoffs n
  have hAχ : ∀ r ξ, A (r, ξ) ≠ 0 → χ ((2 * Real.pi) • ξ) = 1 := by
    intro r ξ ha
    exact hχone ξ (hband r ξ ha).1 (hband r ξ ha).2
  let ε := (α - 1 / 2 - OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) / 2
  have hε : 0 < ε := by dsimp [ε] <;> linarith
  let d := α - 1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)
  have hd : 0 < d := by dsimp [d, ε] <;> linarith
  let θ := 1 / 2 - 1 / p
  have hθ : 0 ≤ θ := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    dsimp [θ]
    linarith
  obtain ⟨D, hD, hb⟩ := localSmoothing_dyadicAmplitudeShellSquare hls hn hA hcA hzA
    hχ hcχ hψ hcψ hzψ hχψ hAχ hψband (OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1)) hp hε
  let w := fun j : ℕ => dyadicShellWidth J j ^ d *
    (1 + Real.log (1 / dyadicShellWidth J j)) ^ θ
  have hw : Summable w := summable_dyadicShellWidth_log hd hθ J
  let W := ∑' j, ENNReal.ofReal (w j)
  have hW : W ≠ ⊤ := hw.tsum_ofReal_lt_top.ne
  refine ⟨D * W, ENNReal.mul_ne_top hD hW, fun f => ?_⟩
  have hj (j : ℕ) : eLpNorm (fun x => ENNReal.ofReal (dyadicShellWidth J j ^ (α - 1)) *
      dyadicAmplitudeShellSquare A hA.continuous (OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1))
        (dyadicShellWidth J j) f x) (ENNReal.ofReal p) volume ≤
      D * ENNReal.ofReal (w j) * eLpNorm f (ENNReal.ofReal p) volume := by
    let δ := dyadicShellWidth J j
    have hδ : 0 < δ := dyadicShellWidth_pos J j
    have hδone : δ ≤ 1 := dyadicShellWidth_le_one J j
    have hlog : 0 < 1 + Real.log (1 / δ) := by
      have := Real.log_nonneg ((one_le_div hδ).mpr hδone)
      linarith
    rw [eLpNorm_ennreal_const_mul volume
      (measurable_dyadicAmplitudeShellSquare hA.continuous hcA _ _ f) _ (by linarith : 0 < p)]
    apply (mul_le_mul' le_rfl (hb δ hδ hδone f)).trans_eq
    rw [ENNReal.ofReal_rpow_of_pos hlog]
    have he : ENNReal.ofReal (δ ^ (α - 1)) *
        ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) = ENNReal.ofReal (δ ^ d) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ← Real.rpow_add hδ]
      congr 2
      dsimp [d]
      ring
    calc
      _ = D * (ENNReal.ofReal (δ ^ (α - 1)) *
          ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
          ENNReal.ofReal ((1 + Real.log (1 / δ)) ^ θ)) *
            eLpNorm f (ENNReal.ofReal p) volume := by dsimp [θ, δ] <;> ring
      _ = _ := by rw [he, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
  unfold boundaryShellEnvelope
  apply (ennreal_eLpNorm_tsum_le (fun j =>
    (measurable_dyadicAmplitudeShellSquare hA.continuous hcA _ _ f).const_mul _)
    (by linarith : 1 ≤ p)).trans
  apply (ENNReal.tsum_le_tsum hj).trans_eq
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Infinite synthesis in the mixed radius/dyadic-scale square norm. The
argument only needs almost-everywhere convergence of finite partial sums. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Filter
open scoped ENNReal Topology

theorem eLpNorm_le_tsum_of_tendsto_sum {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {u : ℕ → X → E} {v : X → E}
    (hu : ∀ j, AEStronglyMeasurable (u j) μ) (hv : AEStronglyMeasurable v μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun N => ∑ j ∈ Finset.range N, u j x)
      atTop (𝓝 (v x))) :
    eLpNorm v p μ ≤ ∑' j, eLpNorm (u j) p μ := by
  apply Lp.eLpNorm_le_of_ae_tendsto (f := fun N x => ∑ j ∈ Finset.range N, u j x)
    (Filter.Eventually.of_forall fun N => ?_)
    (fun N => by fun_prop) hlim
  have he : (fun x => ∑ j ∈ Finset.range N, u j x) = ∑ j ∈ Finset.range N, u j := by
    funext x
    simp only [Finset.sum_apply]
  rw [he]
  exact (eLpNorm_sum_le (hfs := fun _ _ => by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (s := Finset.range N) hp).trans (ENNReal.sum_le_tsum _)

theorem eLpNorm_count_two (a : ℤ → ℝ≥0∞) :
    eLpNorm a 2 Measure.count = (∑' k, a k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, enorm_eq_self, lintegral_count]

noncomputable def dyadicRadiusNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : ℤ → X → ℂ) : ℝ≥0∞ :=
  (∑' k, eLpNorm (u k) 2 μ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem dyadicRadiusNorm_le_tsum {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : ℕ → ℤ → X → ℂ} {v : ℤ → X → ℂ}
    (hu : ∀ j k, AEStronglyMeasurable (u j k) μ)
    (hv : ∀ k, AEStronglyMeasurable (v k) μ)
    (hlim : ∀ k, ∀ᵐ x ∂μ, Tendsto (fun N => ∑ j ∈ Finset.range N, u j k x)
      atTop (𝓝 (v k x))) :
    dyadicRadiusNorm μ v ≤ ∑' j, dyadicRadiusNorm μ (u j) := by
  have hb (k : ℤ) : eLpNorm (v k) 2 μ ≤ ∑' j, eLpNorm (u j k) 2 μ :=
    eLpNorm_le_tsum_of_tendsto_sum (fun j => hu j k) (hv k) (by norm_num) (hlim k)
  calc
    _ ≤ (∑' k, (∑' j, eLpNorm (u j k) 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact ENNReal.tsum_le_tsum (fun k => ENNReal.rpow_le_rpow (hb k) (by norm_num))
    _ = eLpNorm (fun k => ∑' j, eLpNorm (u j k) 2 μ) 2 Measure.count :=
      (eLpNorm_count_two _).symm
    _ ≤ ∑' j, eLpNorm (fun k => eLpNorm (u j k) 2 μ) 2 Measure.count := by
      simpa only [ENNReal.ofReal_ofNat] using
        (ennreal_eLpNorm_tsum_le (μ := Measure.count)
          (fun j => measurable_of_countable (fun k => eLpNorm (u j k) 2 μ))
          (p := 2) (by norm_num))
    _ = _ := by
      apply tsum_congr
      intro j
      exact eLpNorm_count_two _

theorem dyadicRadiusNorm_congr_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u v : ℤ → X → ℂ} (he : ∀ k, u k =ᵐ[μ] v k) :
    dyadicRadiusNorm μ u = dyadicRadiusNorm μ v := by
  unfold dyadicRadiusNorm
  congr 1
  apply tsum_congr
  intro k
  rw [eLpNorm_congr_ae (he k)]

theorem dyadicRadiusNorm_add_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u v : ℤ → X → ℂ) (hu : ∀ k, AEStronglyMeasurable (u k) μ)
    (hv : ∀ k, AEStronglyMeasurable (v k) μ) :
    dyadicRadiusNorm μ (fun k x => u k x + v k x) ≤
      dyadicRadiusNorm μ u + dyadicRadiusNorm μ v := by
  have hb (k : ℤ) : eLpNorm (fun x => u k x + v k x) 2 μ ≤
      eLpNorm (u k) 2 μ + eLpNorm (v k) 2 μ := eLpNorm_add_le (hf := hu k) (hg := hv k) (by norm_num)
  calc
    _ ≤ (∑' k, (eLpNorm (u k) 2 μ + eLpNorm (v k) 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact ENNReal.tsum_le_tsum (fun k => ENNReal.rpow_le_rpow (hb k) (by norm_num))
    _ = eLpNorm (fun k => eLpNorm (u k) 2 μ + eLpNorm (v k) 2 μ) 2 Measure.count :=
      (eLpNorm_count_two _).symm
    _ ≤ eLpNorm (fun k => eLpNorm (u k) 2 μ) 2 Measure.count +
        eLpNorm (fun k => eLpNorm (v k) 2 μ) 2 Measure.count := eLpNorm_add_le (hf := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (hg := by first | fun_prop | assumption | solve_by_elim | exact Lp.aestronglyMeasurable _ | exact MemLp.aestronglyMeasurable (by assumption) | (apply Measurable.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (apply Measurable.aestronglyMeasurable; measurability) | measurability) (by norm_num)
    _ = _ := by rw [eLpNorm_count_two, eLpNorm_count_two]; rfl

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! Lebesgue-measure bookkeeping for the passage from radius blocks `[1,2]`
to the full Stein square function with measure `dr/r`. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

theorem setLIntegral_radius_dilate {a : ℝ} (ha : 0 < a)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Icc a (2 * a), F r) =
      ENNReal.ofReal a * ∫⁻ s in Icc (1 : ℝ) 2, F (a * s) := by
  have hm (s : ℝ) : a * s ∈ Icc a (2 * a) ↔ s ∈ Icc (1 : ℝ) 2 := by
    change (a ≤ a * s ∧ a * s ≤ 2 * a) ↔ (1 ≤ s ∧ s ≤ 2)
    rw [mul_comm 2 a]
    constructor
    · intro h
      exact ⟨(mul_le_mul_iff_right₀ ha).mp (by simpa using h.1), (mul_le_mul_iff_right₀ ha).mp h.2⟩
    · intro h
      exact ⟨by simpa using mul_le_mul_of_nonneg_left h.1 ha.le,
        mul_le_mul_of_nonneg_left h.2 ha.le⟩
  have he : (fun s => (Icc a (2 * a)).indicator F (a * s)) =
      (Icc (1 : ℝ) 2).indicator (fun s => F (a * s)) := by
    funext s
    by_cases hs : s ∈ Icc (1 : ℝ) 2 <;> simp [indicator, hm, hs]
  have hd := lintegral_dilate_real ((Icc a (2 * a)).indicator F)
    (hF.indicator measurableSet_Icc) ha
  rw [he, lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Icc] at hd
  have hc : ENNReal.ofReal a * ENNReal.ofReal a⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * ∫⁻ r in Icc a (2 * a), F r) := by
      rw [← mul_assoc, hc, one_mul]
    _ = _ := congrArg (fun z => ENNReal.ofReal a * z) hd.symm

theorem setLIntegral_radius_ratio_dilate {a : ℝ} (ha : 0 < a)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Icc a (2 * a), F r / ENNReal.ofReal r) =
      ∫⁻ s in Icc (1 : ℝ) 2, F (a * s) / ENNReal.ofReal s := by
  have hm : Measurable (fun r => F r / ENNReal.ofReal r) :=
    hF.div ENNReal.continuous_ofReal.measurable
  rw [setLIntegral_radius_dilate ha (fun r => F r / ENNReal.ofReal r) hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro s
  rw [ENNReal.ofReal_mul ha.le, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv]
  calc
    _ = (ENNReal.ofReal a * (ENNReal.ofReal a)⁻¹) *
        (F (a * s) * (ENNReal.ofReal s)⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  all_goals simp

theorem radius_ratio_dyadic_bound (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Ioi (0 : ℝ), F r / ENNReal.ofReal r) ≤
      ∑' k : ℤ, ∫⁻ s in Icc (1 : ℝ) 2, F ((2 : ℝ) ^ k * s) := by
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ k : ℤ, Icc ((2 : ℝ) ^ k) (2 * (2 : ℝ) ^ k) := by
    intro r hr
    obtain ⟨k, hlo, hhi⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
    apply mem_iUnion.mpr
    refine ⟨k, hlo, ?_⟩
    simpa only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] using hhi.le
  calc
    _ ≤ ∫⁻ r in ⋃ k : ℤ, Icc ((2 : ℝ) ^ k) (2 * (2 : ℝ) ^ k),
        F r / ENNReal.ofReal r := lintegral_mono_set hcover
    _ ≤ ∑' k : ℤ, ∫⁻ r in Icc ((2 : ℝ) ^ k) (2 * (2 : ℝ) ^ k),
        F r / ENNReal.ofReal r := lintegral_iUnion_le _ _
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [setLIntegral_radius_ratio_dilate (by positivity) F hF]
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      have hden : 1 ≤ ENNReal.ofReal s := by simpa using ENNReal.ofReal_le_ofReal hs.1
      calc
        _ ≤ F ((2 : ℝ) ^ k * s) / 1 := ENNReal.div_le_div_left hden _
        _ = _ := div_one _

theorem measurable_first_section {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {F : X × Y → Z} (hF : Measurable F) (y : Y) :
    Measurable (fun x => F (x, y)) :=
  hF.comp (measurable_id.prodMk measurable_const)

theorem radius_square_dyadic_bound (F : ℝ → ℂ) (hF : Measurable F) :
    (∫⁻ r in Ioi (0 : ℝ), ‖F r‖ₑ ^ (2 : ℝ) / ENNReal.ofReal r) ^ (1 / 2 : ℝ) ≤
      (∑' k : ℤ, eLpNorm (fun s => F ((2 : ℝ) ^ k * s))
        2 (volume.restrict (Icc (1 : ℝ) 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hb := radius_ratio_dyadic_bound (fun r => ‖F r‖ₑ ^ (2 : ℝ))
    (hF.enorm.pow_const (2 : ℝ))
  have he (k : ℤ) :
      eLpNorm (fun s => F ((2 : ℝ) ^ k * s))
          2 (volume.restrict (Icc (1 : ℝ) 2)) ^ (2 : ℝ) =
        ∫⁻ s in Icc (1 : ℝ) 2, ‖F ((2 : ℝ) ^ k * s)‖ₑ ^ (2 : ℝ) :=
    eLpNorm_two_rpow_general _ (hF.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  simp_rw [he]
  exact ENNReal.rpow_le_rpow hb (by norm_num)

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set Filter
open scoped ENNReal Topology

theorem measurable_radiusFourierIntegral {n : ℕ} {m : ℝ × Space n → ℂ}
    (hm : Measurable m) (f : SchwartzMap (Space n) ℂ) :
    Measurable (fun z : ℝ × Space n =>
      𝓕⁻ (fun ξ : Space n => m (z.1, ξ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) z.2) := by
  have hi : StronglyMeasurable (fun z : (ℝ × Space n) × Space n =>
      spatialPhase z.1.2 z.2 * (m (z.1.1, z.2) * (𝓕 f : SchwartzMap (Space n) ℂ) z.2)) := by
    apply Measurable.stronglyMeasurable
    have hf := (𝓕 f : SchwartzMap (Space n) ℂ).continuous.measurable
    have hm' : Measurable (fun z : (ℝ × Space n) × Space n => m (z.1.1, z.2)) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    unfold spatialPhase
    fun_prop
  simpa only [fourierInv_eq_spatialPhase_smul, smul_eq_mul] using
    (hi.integral_prod_right' (ν := (volume : Measure (Space n)))).measurable

theorem measurable_boundaryRadiusDerivative {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Measurable (fun z : ℝ × Space n => boundaryRadiusDerivative α z.1 f z.2) := by
  apply measurable_radiusFourierIntegral (n := n) (f := f)
    (m := fun z : ℝ × Space n => (radiusMultiplier α ‖z.2‖ z.1 : ℂ) *
      (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (z.1 - ‖z.2‖)) : ℂ))
  have hm : Measurable (fun z : ℝ × Space n => radiusMultiplier α ‖z.2‖ z.1) :=
    (measurable_radiusMultiplier α).comp ((continuous_norm.measurable.comp measurable_snd).prodMk measurable_fst)
  have hc := OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.continuous.measurable
  fun_prop

theorem measurable_amplitudeShellProfile_symbol {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ a : ℝ) :
    Measurable (fun z : ℝ × Space n =>
      A (z.1, a⁻¹ • z.2) * φ ((z.1 - a⁻¹ * ‖z.2‖) / δ)) := by
  have hφ := φ.continuous
  fun_prop

theorem measurable_radiusInverseFourier_fixed {n : ℕ} {m : ℝ × Space n → ℂ}
    (hm : Measurable m) {F : Space n → ℂ} (hF : Measurable F) (x : Space n) :
    Measurable (fun r : ℝ => 𝓕⁻ (fun ξ : Space n => m (r, ξ) * F ξ) x) := by
  have hi : StronglyMeasurable (fun z : ℝ × Space n =>
      spatialPhase x z.2 * (m (z.1, z.2) * F z.2)) := by
    apply Measurable.stronglyMeasurable
    have hm' : Measurable (fun z : ℝ × Space n => m (z.1, z.2)) := hm
    unfold spatialPhase
    fun_prop
  simpa only [fourierInv_eq_spatialPhase_smul, smul_eq_mul] using
    (hi.integral_prod_right' (ν := (volume : Measure (Space n)))).measurable

theorem measurable_amplitudeShellProfile {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (φ : SchwartzMap ℝ ℂ) (δ a : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Measurable (amplitudeShellProfile A φ δ a f x) := by
  unfold amplitudeShellProfile
  exact measurable_radiusInverseFourier_fixed
    (measurable_amplitudeShellProfile_symbol hA φ δ a)
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable (n := n) f.integrable).measurable x

noncomputable def dyadicBoundarySquare {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  dyadicRadiusNorm (volume.restrict (Icc (1 : ℝ) 2)) (fun k r =>
    boundaryRadiusDerivative α r
      (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate ((2 : ℝ) ^ k)⁻¹ (by positivity) f) ((2 : ℝ) ^ k • x))

theorem dyadicRadiusNorm_const_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : ℤ → X → ℂ) (c : ℂ) :
    dyadicRadiusNorm μ (fun k x => c * u k x) = ‖c‖ₑ * dyadicRadiusNorm μ u := by
  unfold dyadicRadiusNorm
  have hn (k : ℤ) : eLpNorm (fun x => c * u k x) 2 μ = ‖c‖ₑ * eLpNorm (u k) 2 μ := by
    change eLpNorm (c • u k) 2 μ = _
    rw [eLpNorm_const_smul]
  simp only [hn,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul]
  norm_num

theorem dyadicBoundarySquare_le_envelope {n : ℕ} [NeZero n] {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hc : HasCompactSupport A) {α : ℝ} (hα : 1 / 2 < α)
    (ha : ∀ r ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
      A (r, ξ) = (2 * α * ‖ξ‖ ^ 2 * r ^ (-2 * α) * (r + ‖ξ‖) ^ (α - 1) : ℝ))
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dyadicBoundarySquare α f x ≤ boundaryShellEnvelope A hA α 2 f x := by
  let g (k : ℤ) := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate ((2 : ℝ) ^ k)⁻¹ (by positivity) f
  let u (j : ℕ) (k : ℤ) (r : ℝ) := Complex.ofReal (dyadicShellWidth 2 j ^ (α - 1)) *
    amplitudeShellProfile A (OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1))
      (dyadicShellWidth 2 j) ((2 : ℝ) ^ k) f x r
  have H := dyadicRadiusNorm_le_tsum
    (μ := volume.restrict (Icc (1 : ℝ) 2)) (u := u)
    (v := fun k r => boundaryRadiusDerivative α r (g k) ((2 : ℝ) ^ k • x))
    (fun j k => ((measurable_amplitudeShellProfile hA _ _ _ f x).const_mul _).aestronglyMeasurable)
    (fun k => ((measurable_boundaryRadiusDerivative α (g k)).comp
      (show Measurable (fun r : ℝ => (r, (2 : ℝ) ^ k • x)) from
        measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
  · apply H.trans_eq
    unfold boundaryShellEnvelope
    apply tsum_congr
    intro j
    rw [show u j = (fun k r => Complex.ofReal (dyadicShellWidth 2 j ^ (α - 1)) *
      amplitudeShellProfile A (OAI.Analysis.Fourier.BochnerRiesz.dyadicPowerProfile (α - 1))
        (dyadicShellWidth 2 j) ((2 : ℝ) ^ k) f x r) from rfl,
      dyadicRadiusNorm_const_mul, dyadicAmplitudeShellSquare_eq_radius_norms hA hc]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (dyadicShellWidth_pos 2 j).le _)]
    rfl
  · intro k
    have hs : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun r hr => lt_of_lt_of_le (by norm_num) hr.1
    have hi := ae_restrict_of_ae_restrict_of_subset hs (ae_integrable_radius_symbol_schwartz hα (g k))
    filter_upwards [hi, ae_restrict_mem measurableSet_Icc] with r hir hr
    have ht := boundaryRadiusDerivative_tendsto hA hc hr.1 hr.2 (ha r hr) (g k) hir ((2 : ℝ) ^ k • x)
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    funext N
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [u]
    congr 1
    exact (amplitudeShellRadiusMap_dilate hA hc _ _
      (a := (2 : ℝ) ^ k) (by positivity) f x ⟨r, hr⟩).symm

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Compact smooth radius-dependent Fourier symbols, without any annular
support assumption. This includes the low-frequency Stein remainder. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set

noncomputable def smoothRadiusSymbol {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) : Space n → C(RadiusInterval, ℂ) :=
  radiusCurry (fun z => A (z.2, z.1)) (hA.comp continuous_swap)

@[simp] theorem smoothRadiusSymbol_apply {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (ξ : Space n) (r : RadiusInterval) :
    smoothRadiusSymbol A hA ξ r = A (r, ξ) := rfl

theorem continuous_smoothRadiusSymbol {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) : Continuous (smoothRadiusSymbol A hA) :=
  continuous_radiusCurry _ _

theorem hasCompactSupport_smoothRadiusSymbol {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) :
    HasCompactSupport (smoothRadiusSymbol A hA) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  intro ξ hξ
  by_contra hnot
  apply hξ
  ext r
  have hz : A (r, ξ) = 0 := by
    by_contra hn
    exact hnot ⟨(r, ξ), subset_tsupport A hn, rfl⟩
  simp only [smoothRadiusSymbol_apply, hz, ContinuousMap.zero_apply]

noncomputable def smoothRadiusKernel {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) : Space n → RadiusHilbert :=
  radiusFourierKernel (smoothRadiusSymbol A hA)

theorem differentiable_smoothRadiusKernel {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) :
    Differentiable ℝ (smoothRadiusKernel A hA) :=
  differentiable_radiusFourierKernel (continuous_smoothRadiusSymbol A hA)
    (hasCompactSupport_smoothRadiusSymbol A hA hc)

noncomputable def smoothRadiusOutput {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (f : Space n → ℂ) (x : Space n) : C(RadiusInterval, ℂ) :=
  𝓕⁻ (fun ξ => 𝓕 f ξ • smoothRadiusSymbol A hA ξ) x

theorem smoothRadiusOutput_apply {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) {f : Space n → ℂ}
    (hf : Integrable f) (x : Space n) (r : RadiusInterval) :
    smoothRadiusOutput A hA f x r =
      𝓕⁻ (fun ξ => A (r, ξ) * 𝓕 f ξ) x := by
  have hi : Integrable (fun ξ => 𝓕 f ξ • smoothRadiusSymbol A hA ξ) :=
    integrable_continuous_smul_compact (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf)
      (continuous_smoothRadiusSymbol A hA) (hasCompactSupport_smoothRadiusSymbol A hA hc)
  unfold smoothRadiusOutput
  rw [fourierInv_continuousMap_apply hi]
  apply congrArg (fun g : Space n → ℂ => 𝓕⁻ g x)
  funext ξ
  simp only [ContinuousMap.smul_apply, smul_eq_mul, smoothRadiusSymbol_apply, mul_comm]

theorem convolve_smoothRadiusKernel {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) {f : Space n → ℂ}
    (hf : Integrable f) (x : Space n) :
    convolveKernel (smoothRadiusKernel A hA) f x =
      radiusToL2 (smoothRadiusOutput A hA f x) :=
  convolve_radiusFourierKernel
    ((continuous_smoothRadiusSymbol A hA).integrable_of_hasCompactSupport
      (hasCompactSupport_smoothRadiusSymbol A hA hc)) hf x

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform
open scoped ENNReal

theorem eLpNorm_fourier_cycles {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
  let g₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := hg₂.toLp g
  have hcoe : (g₂ : Space n → ℂ) =ᵐ[volume] g := hg₂.coeFn_toLp
  have hfg : (fun x => ((Lp.fourierTransformₗᵢ (Space n) ℂ) g₂) x) =ᵐ[volume] 𝓕 g :=
    OAI.Analysis.Fourier.BochnerRiesz.fourier_toLp_ae hg hg₂
  rw [← eLpNorm_congr_ae hfg, ← Lp.enorm_def, ← ofReal_norm,
    LinearIsometryEquiv.norm_map, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae hcoe]

theorem eLpNorm_fourierInv_cycles {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    eLpNorm (𝓕⁻ g) 2 volume = eLpNorm g 2 volume := by
  let g₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := hg₂.toLp g
  have hcoe : (g₂ : Space n → ℂ) =ᵐ[volume] g := hg₂.coeFn_toLp
  have hfg : (fun x => ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g₂) x) =ᵐ[volume] 𝓕⁻ g := by
    filter_upwards [OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g₂ (hg.congr hcoe.symm)] with x hx
    exact hx.trans (Real.fourierInv_congr_ae hcoe x)
  rw [← eLpNorm_congr_ae hfg, ← Lp.enorm_def, ← ofReal_norm,
    LinearIsometryEquiv.norm_map, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae hcoe]

theorem lintegral_fourierInv_cycles {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    (∫⁻ x, ‖𝓕⁻ g x‖ₑ ^ (2 : ℝ)) = ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) := by
  have hc : Continuous (𝓕⁻ g) := OAI.Analysis.Fourier.BochnerRiesz.continuous_fourierInv_of_integrable hg
  rw [← eLpNorm_two_rpow_general volume hc.aestronglyMeasurable,
    eLpNorm_fourierInv_cycles hg hg₂,
    eLpNorm_two_rpow_general volume hg.aestronglyMeasurable]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Plancherel for the actual compact smooth radius-dependent symbol. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

theorem hasCompactSupport_radius_slice {n : ℕ} {A : ℝ × Space n → ℂ}
    (hc : HasCompactSupport A) (r : ℝ) :
    HasCompactSupport (fun ξ : Space n => A (r, ξ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  exact fun ξ hξ => ⟨(r, ξ), subset_tsupport A hξ, rfl⟩

theorem measurable_fourierInv_family {n : ℕ} {m : ℝ × Space n → ℂ}
    (hm : Measurable m) :
    Measurable (fun z : ℝ × Space n => 𝓕⁻ (fun ξ : Space n => m (z.1, ξ)) z.2) := by
  have hi : StronglyMeasurable (fun z : (ℝ × Space n) × Space n =>
      spatialPhase z.1.2 z.2 * m (z.1.1, z.2)) := by
    apply Measurable.stronglyMeasurable
    have hm' : Measurable (fun z : (ℝ × Space n) × Space n => m (z.1.1, z.2)) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    unfold spatialPhase
    fun_prop
  simpa only [fourierInv_eq_spatialPhase_smul, smul_eq_mul] using
    (hi.integral_prod_right' (ν := (volume : Measure (Space n)))).measurable

theorem enorm_smoothRadiusOutput {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) {f : Space n → ℂ}
    (hf : Integrable f) (x : Space n) :
    ‖radiusToL2 (smoothRadiusOutput A hA f x)‖ₑ =
      eLpNorm (fun r : ℝ => 𝓕⁻ (fun ξ : Space n => A (r, ξ) * 𝓕 f ξ) x)
        2 (volume.restrict (Icc (1 : ℝ) 2)) := by
  rw [enorm_radiusToL2]
  have he := funext (smoothRadiusOutput_apply A hA hc hf x)
  rw [he]
  exact eLpNorm_radius_restriction (fun r : ℝ =>
    𝓕⁻ (fun ξ : Space n => A (r, ξ) * 𝓕 f ξ) x) 2

theorem smoothRadiusOutput_energy {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) {f : Space n → ℂ}
    (hf : Integrable f) :
    (∫⁻ x : Space n, ‖radiusToL2 (smoothRadiusOutput A hA f x)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ ξ : Space n, (∫⁻ r in Icc (1 : ℝ) 2, ‖A (r, ξ)‖ₑ ^ (2 : ℝ)) *
        ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) := by
  let m : ℝ × Space n → ℂ := fun z => A z * 𝓕 f z.2
  have hm : Continuous m := hA.mul ((OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).comp continuous_snd)
  have hmc (r : ℝ) : HasCompactSupport (fun ξ : Space n => m (r, ξ)) :=
    (hasCompactSupport_radius_slice hc r).mul_right
  have hmr (r : ℝ) : Continuous (fun ξ : Space n => m (r, ξ)) :=
    hm.comp (continuous_const.prodMk continuous_id)
  have ho := measurable_fourierInv_family (n := n) hm.measurable
  have hs (x : Space n) : ‖radiusToL2 (smoothRadiusOutput A hA f x)‖ₑ ^ (2 : ℝ) =
      ∫⁻ r in Icc (1 : ℝ) 2, ‖𝓕⁻ (fun ξ : Space n => m (r, ξ)) x‖ₑ ^ (2 : ℝ) := by
    rw [enorm_smoothRadiusOutput A hA hc hf x]
    exact eLpNorm_two_rpow_general _ (ho.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  simp_rw [hs]
  rw [lintegral_lintegral_swap ((ho.comp measurable_swap).enorm.pow_const (2 : ℝ)).aemeasurable]
  have hp (r : ℝ) : (∫⁻ x : Space n, ‖𝓕⁻ (fun ξ : Space n => m (r, ξ)) x‖ₑ ^ (2 : ℝ)) =
      ∫⁻ ξ : Space n, ‖m (r, ξ)‖ₑ ^ (2 : ℝ) :=
    lintegral_fourierInv_cycles ((hmr r).integrable_of_hasCompactSupport (hmc r))
      ((hmr r).memLp_of_hasCompactSupport (hmc r))
  simp_rw [hp]
  rw [lintegral_lintegral_swap (hm.measurable.enorm.pow_const (2 : ℝ)).aemeasurable]
  apply lintegral_congr
  intro ξ
  simp only [m, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact lintegral_mul_const _ (((hA.comp (continuous_id.prodMk continuous_const)).measurable.enorm).pow_const (2 : ℝ))

theorem continuous_convolve_smoothRadiusKernel {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) {f : Space n → ℂ}
    (hf : Integrable f) : Continuous (convolveKernel (smoothRadiusKernel A hA) f) := by
  apply continuous_convolveKernel hf (differentiable_smoothRadiusKernel A hA hc).continuous
  refine ⟨∫ ξ, ‖smoothRadiusSymbol A hA ξ‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact norm_radiusFourierKernel_le_integral _ x

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

theorem hasCompactSupport_radius_frequency_dilate {n : ℕ} {A : ℝ × Space n → ℂ}
    (hc : HasCompactSupport A) {a : ℝ} (ha : a ≠ 0) :
    HasCompactSupport (fun z : ℝ × Space n => A (z.1, a⁻¹ • z.2)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hc.image (show Continuous (fun z : ℝ × Space n => (z.1, a • z.2)) by fun_prop))
  intro z hz
  refine ⟨(z.1, a⁻¹ • z.2), subset_tsupport A hz, ?_⟩
  simp only [smul_inv_smul₀ ha]

theorem smoothRadiusKernel_dilate {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) {a : ℝ} (ha : 0 < a) (x : Space n) :
    smoothRadiusKernel (fun z : ℝ × Space n => A (z.1, a⁻¹ • z.2)) (by fun_prop) x =
      dilatedKernel (smoothRadiusKernel A hA) a x := by
  change radiusToL2 (𝓕⁻ (fun ξ => smoothRadiusSymbol A hA (a⁻¹ • ξ)) x) = _
  rw [fourierInv_dilate_cycles _ (inv_pos.mpr ha), inv_pow, inv_inv, inv_inv]
  change (radiusToL2.restrictScalars ℝ) (a ^ n • 𝓕⁻ (smoothRadiusSymbol A hA) (a • x)) = _
  rw [map_smul]
  rfl

theorem smoothRadiusKernel_family_two_bound {n : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → ℝ × Space n → ℂ) (hA : ∀ i, Continuous (A i))
    (hc : ∀ i, HasCompactSupport (A i)) (M : ℝ≥0∞)
    (hM : ∀ ξ : Space n,
      ∑ i, ∫⁻ r in Icc (1 : ℝ) 2, ‖A i (r, ξ)‖ₑ ^ (2 : ℝ) ≤ M)
    {f : Space n → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (smoothRadiusKernel (A i) (hA i)) f x))
      2 volume ≤ M ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  classical
  let : MeasurableSpace RadiusHilbert := borel RadiusHilbert
  let : BorelSpace RadiusHilbert := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let V (i : ι) := convolveKernel (smoothRadiusKernel (A i) (hA i)) f
  have hV (i : ι) : Continuous (V i) := continuous_convolve_smoothRadiusKernel (A i) (hA i) (hc i) hf
  have hv : Measurable (fun x => vectorNorm (fun i => V i x)) := measurable_vectorNorm V (fun i => (hV i).measurable)
  have he (i : ι) : (∫⁻ x : Space n, ‖V i x‖ₑ ^ (2 : ℝ)) =
      ∫⁻ ξ : Space n, (∫⁻ r in Icc (1 : ℝ) 2, ‖A i (r, ξ)‖ₑ ^ (2 : ℝ)) *
        ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) := by
    simp only [V, convolve_smoothRadiusKernel (A i) (hA i) (hc i) hf]
    exact smoothRadiusOutput_energy (A i) (hA i) (hc i) hf
  have hm (i : ι) : Measurable (fun ξ : Space n =>
      (∫⁻ r in Icc (1 : ℝ) 2, ‖A i (r, ξ)‖ₑ ^ (2 : ℝ)) * ‖𝓕 f ξ‖ₑ ^ (2 : ℝ)) := by
    exact ((((hA i).measurable.comp measurable_swap).enorm.pow_const (2 : ℝ)).lintegral_prod_right).mul
      ((OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).measurable.enorm.pow_const (2 : ℝ))
  have hb : eLpNorm (fun x => vectorNorm (fun i => V i x)) 2 volume ^ (2 : ℝ) ≤
      M * eLpNorm f 2 volume ^ (2 : ℝ) := by
    rw [eLpNorm_two_rpow_general volume hv.aestronglyMeasurable]
    have hev (x : Space n) : ‖vectorNorm (fun i => V i x)‖ₑ ^ (2 : ℝ) =
        ∑ i, ‖V i x‖ₑ ^ (2 : ℝ) := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _),
        enorm_vectorNorm_sq]
    simp_rw [hev]
    rw [lintegral_finsetSum _ (fun i _ => ((hV i).measurable.enorm.pow_const (2 : ℝ)))]
    simp_rw [he]
    rw [← lintegral_finsetSum _ (fun i _ => hm i)]
    calc
      _ ≤ ∫⁻ ξ : Space n, M * ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) := by
        apply lintegral_mono
        intro ξ
        dsimp only
        rw [← Finset.sum_mul]
        exact mul_le_mul' (hM ξ) le_rfl
      _ = M * eLpNorm f 2 volume ^ (2 : ℝ) := by
        rw [lintegral_const_mul _ ((OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).measurable.enorm.pow_const (2 : ℝ)),
          ← eLpNorm_two_rpow_general volume (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).aestronglyMeasurable,
          eLpNorm_fourier_cycles hf hf2]
  have H := ENNReal.rpow_le_rpow hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, V] using H

theorem dyadic_smoothRadiusKernel_two_bound {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (hc : HasCompactSupport A) (s : Finset ℤ) (M : ℝ≥0∞)
    (hM : ∀ ξ : Space n, ∑ k ∈ s, ∫⁻ r in Icc (1 : ℝ) 2,
      ‖A (r, ((2 : ℝ) ^ k)⁻¹ • ξ)‖ₑ ^ (2 : ℝ) ≤ M)
    {f : Space n → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    eLpNorm (fun x => vectorNorm (fun i : s =>
      convolveKernel (dilatedKernel (smoothRadiusKernel A hA) ((2 : ℝ) ^ i.val)) f x)) 2 volume ≤
        M ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  let B (i : s) (z : ℝ × Space n) := A (z.1, ((2 : ℝ) ^ i.val)⁻¹ • z.2)
  have hB (i : s) : Continuous (B i) := by dsimp [B]; fun_prop
  have hcB (i : s) : HasCompactSupport (B i) :=
    hasCompactSupport_radius_frequency_dilate hc (by positivity)
  have hMB (ξ : Space n) : ∑ i : s, ∫⁻ r in Icc (1 : ℝ) 2,
      ‖B i (r, ξ)‖ₑ ^ (2 : ℝ) ≤ M := by
    exact (Finset.sum_coe_sort s (fun k => ∫⁻ r in Icc (1 : ℝ) 2,
      ‖A (r, ((2 : ℝ) ^ k)⁻¹ • ξ)‖ₑ ^ (2 : ℝ))).le.trans (hM ξ)
  have H := smoothRadiusKernel_family_two_bound B hB hcB M hMB hf hf2
  have he (i : s) : smoothRadiusKernel (B i) (hB i) =
      dilatedKernel (smoothRadiusKernel A hA) ((2 : ℝ) ^ i.val) := by
    funext x
    exact smoothRadiusKernel_dilate A hA (by positivity) x
  simpa only [he] using H

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
/-! The reverse dyadic-radius comparison, used to pass the exact Stein
Plancherel identity to the smooth low-frequency square function. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

theorem radius_ratio_dyadic_eq (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∑' k : ℤ, ∫⁻ s in Icc (1 : ℝ) 2, F ((2 : ℝ) ^ k * s) / ENNReal.ofReal s) =
      ∫⁻ r in Ioi (0 : ℝ), F r / ENNReal.ofReal r := by
  have hpow (k : ℤ) : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hdlt {i j : ℤ} (hij : i < j) :
      Disjoint (Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)))
        (Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) := by
    apply disjoint_left.mpr
    intro r hi hj
    have hp : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).2 (by omega)
    exact not_lt_of_ge (hp.trans hj.1) hi.2
  have hd : Pairwise (fun i j : ℤ => Disjoint
      (Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)))
      (Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdlt h
    · exact (hdlt h).symm
  have hu : (⋃ k : ℤ, Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) = Ioi 0 := by
    ext r
    constructor
    · intro hr
      obtain ⟨k, hk⟩ := mem_iUnion.mp hr
      exact lt_of_lt_of_le (by positivity : 0 < (2 : ℝ) ^ k) hk.1
    · intro hr
      obtain ⟨k, hk⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
      exact mem_iUnion.mpr ⟨k, hk⟩
  calc
    _ = ∑' k : ℤ, ∫⁻ r in Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        F r / ENNReal.ofReal r := by
      apply tsum_congr
      intro k
      rw [hpow, restrict_Ico_eq_restrict_Icc,
        setLIntegral_radius_ratio_dilate (by positivity) F hF]
    _ = _ := by rw [← lintegral_iUnion (fun _ => measurableSet_Ico) hd, hu]

theorem radius_dyadic_le_two_ratio (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∑' k : ℤ, ∫⁻ s in Icc (1 : ℝ) 2, F ((2 : ℝ) ^ k * s)) ≤
      2 * ∫⁻ r in Ioi (0 : ℝ), F r / ENNReal.ofReal r := by
  calc
    _ ≤ ∑' k : ℤ, 2 * ∫⁻ s in Icc (1 : ℝ) 2,
        F ((2 : ℝ) ^ k * s) / ENNReal.ofReal s := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hs2 : ENNReal.ofReal s ≤ 2 := by
        exact_mod_cast ENNReal.ofReal_le_ofReal hs.2
      calc
        _ = ENNReal.ofReal s * (F ((2 : ℝ) ^ k * s) / ENNReal.ofReal s) := by
          rw [div_eq_mul_inv]
          calc
            _ = F ((2 : ℝ) ^ k * s) *
                (ENNReal.ofReal s * (ENNReal.ofReal s)⁻¹) := by
              rw [ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
            _ = _ := by ring
        _ ≤ _ := mul_le_mul' hs2 le_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, radius_ratio_dyadic_eq F hF]

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open _root_.MeasureTheory Set
open scoped ENNReal

namespace OAI.Analysis.Fourier.SquareFunction

theorem radius_log_measure_scaling (F : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    (∫⁻ r in Ioi 0, F (c * r) / ENNReal.ofReal r) =
      ∫⁻ r in Ioi 0, F r / ENNReal.ofReal r := by
  have hImage : (fun r : ℝ => c * r) '' Ioi 0 = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact mul_pos hc hs
    · intro hr
      refine ⟨r / c, div_pos hr hc, ?_⟩
      field_simp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r (hr : r ∈ Ioi (0 : ℝ)) =>
      (hasDerivAt_mul_const c).hasDerivWithinAt)
    (show InjOn (fun r : ℝ => r * c) (Ioi 0) from
      (mul_left_injective₀ hc.ne').injOn)
    (fun r => F r / ENNReal.ofReal r)
  have hImage' : (fun r : ℝ => r * c) '' Ioi 0 = Ioi 0 := by
    simpa only [mul_comm] using hImage
  rw [hImage'] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp
  rw [abs_of_pos hc, ENNReal.ofReal_mul (le_of_lt hr)]
  rw [mul_comm r c, mul_comm (ENNReal.ofReal r) (ENNReal.ofReal c)]
  rw [← mul_div_assoc]
  exact (ENNReal.mul_div_mul_left (F (c * r)) (ENNReal.ofReal r)
    (by positivity) ENNReal.ofReal_ne_top).symm

theorem radiusMultiplier_scale {c : ℝ} (hc : 0 < c) (α ρ r : ℝ) :
    radiusMultiplier α (c * ρ) (c * r) = radiusMultiplier α ρ r := by
  unfold radiusMultiplier
  simp only [show c * ρ < c * r ↔ ρ < r by constructor <;> intro h <;> nlinarith]
  split_ifs
  · have he : (c * ρ) ^ 2 / (c * r) ^ 2 = ρ ^ 2 / r ^ 2 := by
      simp only [mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')
    rw [he]
  · rfl

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Uniform aggregate spectral energy for the smooth interior remainder.
Its quadratic zero at frequency zero is automatically accounted for by
domination by the full Stein multiplier. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal

theorem enorm_real_sq (a : ℝ) : ‖(a : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem radiusMultiplier_dyadic_energy_le {α ρ : ℝ}
    (hα : 1 / 2 < α) (hρ : 0 ≤ ρ) :
    (∑' k : ℤ, ∫⁻ r in Icc (1 : ℝ) 2,
      ‖(radiusMultiplier α (((2 : ℝ) ^ k)⁻¹ * ρ) r : ℂ)‖ₑ ^ 2) ≤
      2 * ENNReal.ofReal (α / (2 * α - 1)) := by
  by_cases hz : ρ = 0
  · simp only [hz, mul_zero, radiusMultiplier, zero_div, mul_zero, zero_mul, ite_self, Complex.ofReal_zero, enorm_zero,
      zero_pow (by norm_num : 2 ≠ 0), lintegral_zero, tsum_zero]
    positivity
  have hp : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hz)
  let F : ℝ → ℝ≥0∞ := fun r => ‖(radiusMultiplier α ρ r : ℂ)‖ₑ ^ 2
  have hm : Measurable F := by
    have hm' : Measurable (fun r : ℝ => radiusMultiplier α ρ r) :=
      (measurable_radiusMultiplier α).comp (measurable_const.prodMk measurable_id)
    exact (Complex.measurable_ofReal.comp hm').enorm.pow_const _
  have hs (k : ℤ) (r : ℝ) :
      radiusMultiplier α (((2 : ℝ) ^ k)⁻¹ * ρ) r =
        radiusMultiplier α ρ ((2 : ℝ) ^ k * r) := by
    have h := radiusMultiplier_scale (by positivity : 0 < (2 : ℝ) ^ k)
      α (((2 : ℝ) ^ k)⁻¹ * ρ) r
    rw [mul_inv_cancel_left₀ (by positivity : (2 : ℝ) ^ k ≠ 0)] at h
    exact h.symm
  simp_rw [hs]
  have he : (∫⁻ r in Ioi (0 : ℝ), F r / ENNReal.ofReal r) =
      ENNReal.ofReal (α / (2 * α - 1)) := by
    rw [← radius_lintegral hp hα]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only [F]
    rw [enorm_real_sq, ENNReal.ofReal_div_of_pos hr]
  exact (radius_dyadic_le_two_ratio F hm).trans_eq (by rw [he])

theorem remainder_spectral_energy_le {n : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    (A : ℝ × Space n → ℂ)
    (hA : ∀ r ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      ‖A (r, ξ)‖ₑ ≤ ‖(radiusMultiplier α ‖ξ‖ r : ℂ)‖ₑ)
    (s : Finset ℤ) (ξ : Space n) :
    (∑ k ∈ s, ∫⁻ r in Icc (1 : ℝ) 2,
      ‖A (r, ((2 : ℝ) ^ k)⁻¹ • ξ)‖ₑ ^ 2) ≤
      2 * ENNReal.ofReal (α / (2 * α - 1)) := by
  calc
    _ ≤ ∑ k ∈ s, ∫⁻ r in Icc (1 : ℝ) 2,
        ‖(radiusMultiplier α (((2 : ℝ) ^ k)⁻¹ * ‖ξ‖) r : ℂ)‖ₑ ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      apply setLIntegral_mono' measurableSet_Icc
      intro r hr
      have h := pow_le_pow_left' (hA r hr (((2 : ℝ) ^ k)⁻¹ • ξ)) 2
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ k)⁻¹)] using h
    _ ≤ ∑' k : ℤ, ∫⁻ r in Icc (1 : ℝ) 2,
        ‖(radiusMultiplier α (((2 : ℝ) ^ k)⁻¹ * ‖ξ‖) r : ℂ)‖ₑ ^ 2 :=
      ENNReal.sum_le_tsum s
    _ ≤ _ := radiusMultiplier_dyadic_energy_le hα (norm_nonneg ξ)

theorem norm_remainder_symbol_le (α ρ r : ℝ) :
    ‖(radiusMultiplier α ρ r : ℂ) *
      (1 - (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ρ)) : ℂ))‖ₑ ≤
      ‖(radiusMultiplier α ρ r : ℂ)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ρ)) :=
    OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.nonneg
  have h1 : OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ρ)) ≤ 1 :=
    OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.le_one
  rw [abs_of_nonneg (by linarith)]
  linarith

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory FourierTransform Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def compactSliceSchwartz {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (r : ℝ) : SchwartzMap E ℂ :=
  (hasCompactSupport_space_slice hc r).toSchwartzMap
    (ha.comp (contDiff_const.prodMk contDiff_id))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem uniform_compactSlice_seminorm {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r,
      SchwartzMap.seminorm ℝ k N (compactSliceSchwartz ha hc r) ≤ C := by
  obtain ⟨D, hD, hb⟩ := hc.exists_bound_iteratedFDeriv ha N
  obtain ⟨R, hR, hRS⟩ := (hc.image continuous_snd).isBounded.exists_pos_norm_le
  let L := ContinuousLinearMap.inr ℝ ℝ E
  refine ⟨R ^ k * D * ‖L‖ ^ N, by positivity, ?_⟩
  intro r
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ N (fun ξ => A (r, ξ)) x‖ ≤ _
  by_cases hx : x ∈ Prod.snd '' tsupport A
  · have hrest := norm_iteratedFDeriv_affine_restriction ha L (r, 0) N x
    have he : (fun y : E => A ((r, 0) + L y)) = (fun y => A (r, y)) := by
      funext y
      simp [L]
    rw [he] at hrest
    have hd : ‖iteratedFDeriv ℝ N (fun ξ => A (r, ξ)) x‖ ≤ D * ‖L‖ ^ N :=
      hrest.trans (mul_le_mul_of_nonneg_right (hb N le_rfl _) (by positivity))
    calc
      _ ≤ R ^ k * (D * ‖L‖ ^ N) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hRS x hx) k) hd
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hz : iteratedFDeriv ℝ N (fun ξ => A (r, ξ)) x = 0 := by
      by_contra hn
      have hs := support_iteratedFDeriv_subset N hn
      have hs' := tsupport_comp_subset_preimage A (continuous_const.prodMk continuous_id) hs
      exact hx ⟨(r, x), hs', rfl⟩
    rw [hz, norm_zero, mul_zero]
    positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem uniform_compactSlice_finite_seminorm {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (s : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r,
      s.sup (schwartzSeminormFamily ℝ E ℂ) (compactSliceSchwartz ha hc r) ≤ C := by
  choose C hC hb using fun m : ℕ × ℕ => uniform_compactSlice_seminorm ha hc m.1 m.2
  refine ⟨∑ m ∈ s, C m, Finset.sum_nonneg (fun m _ => hC m), ?_⟩
  intro r
  calc
    _ ≤ ∑ m ∈ s, schwartzSeminormFamily ℝ E ℂ m (compactSliceSchwartz ha hc r) := by
      have h := (Seminorm.finset_sup_le_sum (schwartzSeminormFamily ℝ E ℂ) s)
        (compactSliceSchwartz ha hc r)
      change _ ≤ FunLike.coeAddMonoidHom _ _ _ (∑ m ∈ s, schwartzSeminormFamily ℝ E ℂ m)
        (compactSliceSchwartz ha hc r) at h
      simp only [map_sum, Finset.sum_apply] at h
      convert h using 1
      all_goals try with_reducible_and_instances rfl
      congr 1
    _ ≤ _ := Finset.sum_le_sum (fun m _ => hb m r)

theorem uniform_compactSlice_inverse_decay {A : ℝ × E → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, ∀ x : E,
      ‖𝓕⁻ (fun ξ => A (r, ξ)) x‖ ≤ C * (1 + ‖x‖) ^ (-(q : ℝ)) ∧
      ‖fderiv ℝ (𝓕⁻ (fun ξ => A (r, ξ))) x‖ ≤ C * (1 + ‖x‖) ^ (-(q : ℝ)) := by
  let p := schwartzSeminormFamily ℝ E ℂ
  let t : Seminorm ℝ (SchwartzMap E ℂ) := (Finset.Iic (q, 1)).sup p
  let F := fourierInvCLM ℝ (SchwartzMap E ℂ)
  have ht : Continuous t := Seminorm.continuous_finsetSup fun m _ =>
    (schwartz_withSeminorms ℝ E ℂ).continuous_seminorm m
  have htF : Continuous (t.comp F.toLinearMap) := ht.comp F.continuous
  obtain ⟨s, B, _, hB⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ E ℂ) (t.comp F.toLinearMap) htF
  obtain ⟨D, hD, hDb⟩ := uniform_compactSlice_finite_seminorm ha hc s
  let C := 2 ^ q * (B : ℝ) * D + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  refine ⟨C, hC, ?_⟩
  intro r x
  let f := compactSliceSchwartz ha hc r
  let K : SchwartzMap E ℂ := 𝓕⁻ f
  have htK : t K ≤ (B : ℝ) * D :=
    (hB f).trans (mul_le_mul_of_nonneg_left (hDb r) B.coe_nonneg)
  have hbound (j : ℕ) (hj : j ≤ 1) :
      ‖iteratedFDeriv ℝ j K x‖ ≤ C * (1 + ‖x‖) ^ (-(q : ℝ)) := by
    have hx : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hx q)).mpr
    calc
      _ = (1 + ‖x‖) ^ q * ‖iteratedFDeriv ℝ j K x‖ := by ring
      _ ≤ 2 ^ q * t K :=
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (q, 1)) le_rfl hj K x
      _ ≤ 2 ^ q * ((B : ℝ) * D) := mul_le_mul_of_nonneg_left htK (by positivity)
      _ ≤ C := by dsimp [C] <;> ring_nf <;> linarith
  have he : (K : E → ℂ) = 𝓕⁻ (fun ξ => A (r, ξ)) := SchwartzMap.fourierInv_coe f
  rw [← he]
  exact ⟨by simpa using hbound 0 (by omega),
    by simpa only [norm_iteratedFDeriv_one] using hbound 1 le_rfl⟩

/-- Hilbert-valued smooth compact radius kernels and their spatial gradients
decay to arbitrary order, including when the symbol meets zero frequency. -/
theorem smoothRadiusKernel_decay {n : ℕ} {A : ℝ × Space n → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖OAI.Analysis.Fourier.SquareFunction.smoothRadiusKernel A ha.continuous x‖ ≤ C * (1 + ‖x‖) ^ (-(q : ℝ)) ∧
      ‖fderiv ℝ (OAI.Analysis.Fourier.SquareFunction.smoothRadiusKernel A ha.continuous) x‖ ≤
        C * (1 + ‖x‖) ^ (-(q : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := uniform_compactSlice_inverse_decay ha hc q
  refine ⟨C, hC, ?_⟩
  intro x
  have hm := OAI.Analysis.Fourier.SquareFunction.continuous_smoothRadiusSymbol A ha.continuous
  have hmc := OAI.Analysis.Fourier.SquareFunction.hasCompactSupport_smoothRadiusSymbol A ha.continuous hc
  have hB : 0 ≤ C * (1 + ‖x‖) ^ (-(q : ℝ)) := by positivity
  constructor
  · apply OAI.Analysis.Fourier.SquareFunction.norm_radiusFourierKernel_le (hm.integrable_of_hasCompactSupport hmc) x hB
    intro r
    exact (hb r x).1
  · apply OAI.Analysis.Fourier.SquareFunction.norm_fderiv_radiusFourierKernel_le hm hmc x hB
    intro r
    exact (hb r x).2

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The smooth remainder square function is bounded on every finite Lp,
p>2. Its aggregate L² estimate, not a sum of scalar bounds, is used here. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable def dyadicSmoothRadiusSquare {n : ℕ} (A : ℝ × Space n → ℂ)
    (hA : Continuous A) (f : Space n → ℂ) : Space n → ℝ≥0∞ :=
  countableSquareNorm (fun k : ℤ =>
    convolveKernel (dilatedKernel (smoothRadiusKernel A hA) ((2 : ℝ) ^ k)) f)

theorem continuous_convolve_dilated_smoothRadiusKernel {n : ℕ}
    (A : ℝ × Space n → ℂ) (hA : Continuous A) (hc : HasCompactSupport A)
    {a : ℝ} (ha : 0 < a) {f : Space n → ℂ} (hf : Integrable f) :
    Continuous (convolveKernel (dilatedKernel (smoothRadiusKernel A hA) a) f) := by
  have he := funext (smoothRadiusKernel_dilate A hA ha)
  rw [← he]
  exact continuous_convolve_smoothRadiusKernel _ _
    (hasCompactSupport_radius_frequency_dilate hc ha.ne') hf

theorem dyadicSmoothRadiusSquare_bound {n : ℕ} [NeZero n] {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (henergy : ∀ s : Finset ℤ, ∀ ξ : Space n, ∑ k ∈ s, ∫⁻ r in Icc (1 : ℝ) 2,
      ‖A (r, ((2 : ℝ) ^ k)⁻¹ • ξ)‖ₑ ^ (2 : ℝ) ≤ M)
    {p : ℝ} (hp : 2 < p) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (dyadicSmoothRadiusSquare A hA.continuous f) (ENNReal.ofReal p) volume ≤
        D * eLpNorm f (ENNReal.ofReal p) volume := by
  let : MeasurableSpace RadiusHilbert := borel RadiusHilbert
  let : BorelSpace RadiusHilbert := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨C, hC, hdec⟩ := OAI.Analysis.Fourier.WavePackets.smoothRadiusKernel_decay hA hc (n + 2)
  let q : ℝ := n + 2
  let K := smoothRadiusKernel A hA.continuous
  have hKd : Differentiable ℝ K := differentiable_smoothRadiusKernel A hA.continuous hc
  have hk (x : Space n) : ‖K x‖ ≤ C * (‖x‖ + 1) ^ (-q) := by
    simpa only [q, Nat.cast_add, Nat.cast_ofNat, add_comm 1 ‖x‖] using (hdec x).1
  have hk' (x : Space n) : ‖fderiv ℝ K x‖ ≤ C * (‖x‖ + 1) ^ (-q) := by
    simpa only [q, Nat.cast_add, Nat.cast_ofNat, add_comm 1 ‖x‖] using (hdec x).2
  have hB : M ^ (1 / 2 : ℝ) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM).ne
  refine ⟨commonInputLpConstant n p q C (M ^ (1 / 2 : ℝ)),
    commonInputLpConstant_ne_top hp hB, fun f => ?_⟩
  apply countableSquareNorm_bound (I := ℤ) (μ := volume) (p := p) _
    (fun k => (continuous_convolve_dilated_smoothRadiusKernel A hA.continuous hc
      (by positivity : 0 < (2 : ℝ) ^ k) f.integrable).measurable) (by linarith)
  intro s
  obtain ⟨F, hF, hfdec⟩ := OAI.Analysis.Fourier.BochnerRiesz.schwartz_kernel_decay f 0
  have hfb : BddAbove (range (fun x : Space n => ‖f x‖)) := by
    refine ⟨F, ?_⟩
    rintro y ⟨x, rfl⟩
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hfdec x).1
  apply littlewoodPaley_kernel_family s (fun i => dilatedKernel K ((2 : ℝ) ^ i.val)) f hp
    (by dsimp [q] <;> linarith) hC.le
    (fun i => differentiable_dilatedKernel hKd _)
    (fun i => dilatedKernel_decay (by positivity) hk)
    (fun i => dilatedKernel_derivative_decay (by positivity) hKd hk')
    f.continuous.measurable f.integrable hfb (f.memLp 2) hB
  intro g hg hg2
  exact dyadic_smoothRadiusKernel_two_bound A hA.continuous hc s M (henergy s) hg hg2

theorem dyadicRemainderSquare_bound {n : ℕ} [NeZero n] {A : ℝ × Space n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) {α p : ℝ}
    (hα : 1 / 2 < α) (hp : 2 < p)
    (hdom : ∀ r ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      ‖A (r, ξ)‖ₑ ≤ ‖(radiusMultiplier α ‖ξ‖ r : ℂ)‖ₑ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (dyadicSmoothRadiusSquare A hA.continuous f) (ENNReal.ofReal p) volume ≤
        D * eLpNorm f (ENNReal.ofReal p) volume := by
  apply dyadicSmoothRadiusSquare_bound hA hc
    (M := 2 * ENNReal.ofReal (α / (2 * α - 1))) (by finiteness) _ hp
  intro s ξ
  simpa only [ENNReal.rpow_two] using remainder_spectral_energy_le hα A hdom s ξ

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

theorem radiusDerivative_scaled {n : ℕ} (α r : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.SquareFunction.radiusDerivative α ((2 * Real.pi) * r) f x =
      radiusDerivativeCycles α r f x := by
  rw [OAI.Analysis.Fourier.SquareFunction.radiusDerivative, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  unfold radiusDerivativeCycles
  apply congrArg (fun g : Space n → ℂ => 𝓕⁻ g x)
  funext ξ
  rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  have hm : OAI.Analysis.Fourier.SquareFunction.radiusDerivativeSymbol α ((2 * Real.pi) * r)
      ((2 * Real.pi) • ξ) = radiusMultiplier α ‖ξ‖ r := by
    change radiusMultiplier α ‖(2 * Real.pi) • ξ‖ ((2 * Real.pi) * r) = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact radiusMultiplier_scale (by positivity) α ‖ξ‖ r
  rw [hm]
  rfl

theorem steinSquareFunction_eq_cycles {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f x =
      (∫⁻ r in Ioi 0, ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 /
        ENNReal.ofReal r) ^ (1 / 2 : ℝ) := by
  unfold OAI.Analysis.Fourier.SquareFunction.steinSquareFunction
  rw [← radius_log_measure_scaling
    (fun r => ‖OAI.Analysis.Fourier.SquareFunction.radiusDerivative α r f x‖ₑ ^ 2)
    (by positivity : 0 < 2 * Real.pi)]
  simp_rw [radiusDerivative_scaled]

theorem measurable_steinSquareFunction {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Measurable (OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f) := by
  have hm : Measurable (fun z : Space n × ℝ =>
      ‖radiusDerivativeCycles α z.2 f z.1‖ₑ ^ 2 / ENNReal.ofReal z.2) := by
    exact (((measurable_radiusDerivativeCycles α f).comp measurable_swap).enorm.pow_const
      (2 : ℕ)).div (ENNReal.measurable_ofReal.comp measurable_snd)
  have hi := hm.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
  rw [show OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f =
    (fun x => (∫⁻ r in Ioi 0, ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 /
      ENNReal.ofReal r) ^ (1 / 2 : ℝ)) from funext (steinSquareFunction_eq_cycles α f)]
  exact hi.pow_const _

/-- Exact `L²` identity for the manuscript's pointwise Stein square function. -/
theorem steinSquareFunction_integral_sq {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f x ^ (2 : ℝ)) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f.toLp 2 volume‖ ^ 2) := by
  simp_rw [steinSquareFunction_eq_cycles, ← ENNReal.rpow_mul]
  norm_num
  exact radiusDerivativeCycles_total_energy hα f

theorem memLp_steinSquareFunction {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    MemLp (OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f) 2 volume := by
  refine ⟨(measurable_steinSquareFunction α f).aestronglyMeasurable, ?_⟩
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).2
  simpa only [ENNReal.toReal_ofNat, enorm_eq_self, steinSquareFunction_integral_sq hα f]
    using (ENNReal.ofReal_lt_top :
      ENNReal.ofReal (α / (2 * α - 1) * ‖f.toLp 2 volume‖ ^ 2) < ∞)

theorem eLpNorm_steinSquareFunction {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f) 2 volume =
      ENNReal.ofReal (Real.sqrt (α / (2 * α - 1))) * eLpNorm f 2 volume := by
  have hc : 0 ≤ α / (2 * α - 1) := div_nonneg (by linarith) (by linarith)
  have hnorm : ENNReal.ofReal ‖f.toLp 2 volume‖ = eLpNorm f 2 volume := by
    rw [SchwartzMap.norm_toLp, ENNReal.ofReal_toReal (SchwartzMap.memLp f 2 volume).eLpNorm_ne_top]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, enorm_eq_self]
  rw [steinSquareFunction_integral_sq hα f,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hc, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _), hnorm]

/-- The full `p = 2` square-function estimate, with the sharp constant and no
local-smoothing hypothesis, in every positive Euclidean dimension. -/
theorem steinSquareFunction_L2 {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f) 2 volume ∧
      eLpNorm (OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f) 2 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  refine ⟨Real.sqrt (α / (2 * α - 1)), Real.sqrt_pos.2 ?_, ?_⟩
  · exact div_pos (by linarith) (by linarith)
  · intro f
    exact ⟨memLp_steinSquareFunction hα f, (eLpNorm_steinSquareFunction hα f).le⟩

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Exact dyadic-radius reduction of the manuscript's Stein square function. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

theorem radiusDerivativeCycles_dilate {n : ℕ} (α s : ℝ) {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    radiusDerivativeCycles α s
        (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate a⁻¹ (inv_ne_zero ha.ne') f) (a • x) =
      radiusDerivativeCycles α (a * s) f x := by
  unfold radiusDerivativeCycles
  change 𝓕⁻ (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ s : ℂ) *
    𝓕 (fun y => f (a⁻¹ • y)) ξ) (a • x) = _
  rw [fourierMultiplier_dilate_cycles _ f (inv_pos.mpr ha), inv_smul_smul₀ ha.ne']
  apply congrArg (fun m : Space n → ℂ => 𝓕⁻ m x)
  funext ξ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  have he := radiusMultiplier_scale ha α (a⁻¹ * ‖ξ‖) s
  rw [mul_inv_cancel_left₀ ha.ne'] at he
  rw [he, SchwartzMap.fourier_coe]

theorem steinSquareFunction_le_dyadic_radius_norms {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f x ≤
      (∑' k : ℤ, eLpNorm (fun s => radiusDerivativeCycles α ((2 : ℝ) ^ k * s) f x)
        2 (volume.restrict (Icc (1 : ℝ) 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hm := measurable_first_section (measurable_radiusDerivativeCycles α f) x
  have hb := radius_square_dyadic_bound (fun r => radiusDerivativeCycles α r f x) hm
  rw [steinSquareFunction_eq_cycles]
  simp only [ENNReal.rpow_two] at hb ⊢
  exact hb

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory FourierTransform Filter
open scoped ENNReal Topology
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

theorem fourierInv_add_integrable {n : ℕ} {a b : Space n → ℂ}
    (ha : Integrable a) (hb : Integrable b) :
    𝓕⁻ (fun ξ ↦ a ξ + b ξ) = fun x ↦ 𝓕⁻ a x + 𝓕⁻ b x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, smul_add]
  exact integral_add (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x ha) (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x hb)

end OAI.Analysis.Fourier.BochnerRiesz
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! Exact decomposition of the differentiated Bochner--Riesz operator
into the singular boundary part and its smooth interior remainder. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal

theorem boundary_add_smooth_remainder {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hc : HasCompactSupport A) (α : ℝ) (r : RadiusInterval)
    (heq : ∀ ξ : Space n, A (r, ξ) = (radiusMultiplier α ‖ξ‖ r : ℂ) *
      (1 - (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * ((r : ℝ) - ‖ξ‖)) : ℂ)))
    (f : SchwartzMap (Space n) ℂ)
    (hi : Integrable (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ))
    (x : Space n) :
    boundaryRadiusDerivative α r f x + smoothRadiusOutput A hA f x r =
      radiusDerivativeCycles α r f x := by
  let b : Space n → ℂ := fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) *
    (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * ((r : ℝ) - ‖ξ‖)) : ℂ) * (𝓕 f) ξ
  let q : Space n → ℂ := fun ξ => A (r, ξ) * (𝓕 f) ξ
  have hq : Integrable q :=
    ((hA.comp (continuous_const.prodMk continuous_id)).mul (𝓕 f).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_radius_slice hc r).mul_right
  have hb : Integrable b := (hi.sub hq).congr (Filter.Eventually.of_forall fun ξ => by
    dsimp only [Pi.sub_apply, b, q]
    rw [heq ξ]
    ring)
  have hs : (fun ξ => b ξ + q ξ) =
      (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ) := by
    funext ξ
    dsimp only [b, q]
    rw [heq ξ]
    ring
  rw [smoothRadiusOutput_apply A hA hc f.integrable, ← SchwartzMap.fourier_coe]
  change 𝓕⁻ b x + 𝓕⁻ q x = _
  rw [← congrFun (OAI.Analysis.Fourier.BochnerRiesz.fourierInv_add_integrable hb hq) x, hs]
  rfl

theorem dyadic_smooth_remainder_radius_norm {n : ℕ} {A : ℝ × Space n → ℂ}
    (hA : Continuous A) (hc : HasCompactSupport A) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) :
    dyadicRadiusNorm (volume.restrict (Icc (1 : ℝ) 2)) (fun k r =>
      𝓕⁻ (fun ξ : Space n => A (r, ξ) * 𝓕
        (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate ((2 : ℝ) ^ k)⁻¹ (by positivity) f : Space n → ℂ) ξ)
        ((2 : ℝ) ^ k • x)) =
      dyadicSmoothRadiusSquare A hA f x := by
  unfold dyadicRadiusNorm dyadicSmoothRadiusSquare countableSquareNorm
  congr 1
  apply tsum_congr
  intro k
  congr 1
  dsimp only
  rw [convolve_dilatedKernel _ _ (by positivity)]
  let g := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate ((2 : ℝ) ^ k)⁻¹ (by positivity) f
  change _ = ‖convolveKernel (smoothRadiusKernel A hA) g ((2 : ℝ) ^ k • x)‖ₑ
  rw [convolve_smoothRadiusKernel A hA hc g.integrable,
    enorm_smoothRadiusOutput A hA hc g.integrable]

theorem steinSquareFunction_le_boundary_add_remainder {n : ℕ} [NeZero n]
    {A : ℝ × Space n → ℂ} (hA : Continuous A) (hc : HasCompactSupport A)
    {α : ℝ} (hα : 1 / 2 < α)
    (heq : ∀ r ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      A (r, ξ) = (radiusMultiplier α ‖ξ‖ r : ℂ) *
        (1 - (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ‖ξ‖)) : ℂ)))
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f x ≤
      dyadicBoundarySquare α f x + dyadicSmoothRadiusSquare A hA f x := by
  let g (k : ℤ) := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate ((2 : ℝ) ^ k)⁻¹ (by positivity) f
  let b (k : ℤ) (r : ℝ) := boundaryRadiusDerivative α r (g k) ((2 : ℝ) ^ k • x)
  let q (k : ℤ) (r : ℝ) :=
    𝓕⁻ (fun ξ : Space n => A (r, ξ) * 𝓕 (g k : Space n → ℂ) ξ) ((2 : ℝ) ^ k • x)
  have he : ∀ k : ℤ, (fun r => radiusDerivativeCycles α ((2 : ℝ) ^ k * r) f x) =ᵐ[
      volume.restrict (Icc (1 : ℝ) 2)] (fun r => b k r + q k r) := by
    intro k
    have hs : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun r hr => lt_of_lt_of_le (by norm_num) hr.1
    have hi := ae_restrict_of_ae_restrict_of_subset hs (ae_integrable_radius_symbol_schwartz hα (g k))
    filter_upwards [hi, ae_restrict_mem measurableSet_Icc] with r hir hr
    have H := boundary_add_smooth_remainder hA hc α ⟨r, hr⟩ (heq r hr) (g k) hir ((2 : ℝ) ^ k • x)
    rw [smoothRadiusOutput_apply A hA hc (g k).integrable] at H
    change b k r + q k r = radiusDerivativeCycles α r (g k) ((2 : ℝ) ^ k • x) at H
    exact (radiusDerivativeCycles_dilate α r (a := (2 : ℝ) ^ k)
      (by positivity) f x).symm.trans H.symm
  apply (steinSquareFunction_le_dyadic_radius_norms α f x).trans
  change dyadicRadiusNorm _ _ ≤ _
  rw [dyadicRadiusNorm_congr_ae he]
  have hsec : ∀ F : ℝ × Space n → ℂ, Measurable F → ∀ c : Space n,
      Measurable (fun r => F (r, c)) := fun F hF c => hF.comp measurable_prodMk_right
  have hbm : ∀ k, Measurable (b k) := fun k => by
    have h := hsec (fun z => boundaryRadiusDerivative α z.1 (g k) z.2)
      (measurable_boundaryRadiusDerivative α (g k)) ((2 : ℝ) ^ k • x)
    exact h
  have hqm : ∀ k, Measurable (q k) := fun k => by
    have h := hsec (fun z => 𝓕⁻ (fun ξ : Space n => A (z.1, ξ) *
        (𝓕 (g k) : SchwartzMap (Space n) ℂ) ξ) z.2)
      (measurable_radiusFourierIntegral (m := A) hA.measurable (g k)) ((2 : ℝ) ^ k • x)
    simp only [SchwartzMap.fourier_coe] at h
    exact h
  apply (dyadicRadiusNorm_add_le _ b q (fun k => (hbm k).aestronglyMeasurable)
    (fun k => (hqm k).aestronglyMeasurable)).trans_eq
  rw [show dyadicRadiusNorm (volume.restrict (Icc (1 : ℝ) 2)) q =
      dyadicSmoothRadiusSquare A hA f x from dyadic_smooth_remainder_radius_norm hA hc f x]
  rfl

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Filter
open scoped ContDiff Topology

/-- A compact smooth extension of the exact radial Bochner--Riesz
derivative amplitude. Its support stays away from zero frequency and
nonpositive radius, uniformly independently of the shell width. -/
theorem exists_stein_amplitude (n : ℕ) (α : ℝ) :
    ∃ A : ℝ × Space n → ℂ,
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      (∀ r : ℝ, (r, (0 : Space n)) ∉ tsupport A) ∧
      (∀ r ξ, 1 ≤ r → r ≤ 2 → 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
        A (r, ξ) = (2 * α * ‖ξ‖ ^ 2 * r ^ (-2 * α) *
          (r + ‖ξ‖) ^ (α - 1) : ℝ)) ∧
      (∀ r ξ, A (r, ξ) ≠ 0 → 0 < r ∧ 1 / 4 < ‖ξ‖ ∧ ‖ξ‖ < 3) := by
  let β : ContDiffBump (3 / 2 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let γ : ContDiffBump (0 : Space n) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let ζ : ContDiffBump (0 : Space n) :=
    { rIn := 2, rOut := 3, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let b : ℝ × Space n → ℝ := fun p => β p.1 * ζ p.2 * (1 - γ p.2)
  let A : ℝ × Space n → ℂ := fun p =>
    (b p * (2 * α * ‖p.2‖ ^ 2 * p.1 ^ (-2 * α) * (p.1 + ‖p.2‖) ^ (α - 1)) : ℝ)
  have hb : ContDiff ℝ ∞ b :=
    ((β.contDiff.comp contDiff_fst).mul (ζ.contDiff.comp contDiff_snd)).mul
      (contDiff_const.sub (γ.contDiff.comp contDiff_snd))
  have hA0 {p : ℝ × Space n} (hz : b p = 0) : A p = 0 := by simp [A, hz]
  have hbs {r : ℝ} {ξ : Space n} (hn : b (r, ξ) ≠ 0) :
      0 < r ∧ 1 / 4 < ‖ξ‖ ∧ ‖ξ‖ < 3 := by
    have hβ : β r ≠ 0 := by intro hz; exact hn (by simp [b, hz])
    have hζ : ζ ξ ≠ 0 := by intro hz; exact hn (by simp [b, hz])
    have hγ : γ ξ ≠ 1 := by intro hz; exact hn (by simp [b, hz])
    have hr : |r - 3 / 2| < 1 := by
      have ht : r ∈ Function.support β := hβ
      simpa only [β.support_eq, mem_ball, Real.dist_eq, β] using ht
    have hξ3 : ‖ξ‖ < 3 := by
      have ht : ξ ∈ Function.support ζ := hζ
      simpa only [ζ.support_eq, mem_ball, dist_zero_right, ζ] using ht
    refine ⟨by have := (abs_lt.mp hr).1; linarith, ?_, hξ3⟩
    by_contra! he
    exact hγ (γ.one_of_mem_closedBall (by simpa only [mem_closedBall, dist_zero_right, γ] using he))
  have hsupport : tsupport A ⊆ closedBall (3 / 2 : ℝ) 1 ×ˢ
      {ξ : Space n | 1 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3} := by
    apply closure_minimal _ (isClosed_closedBall.prod
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)))
    rintro ⟨r, ξ⟩ hn
    have hbn : b (r, ξ) ≠ 0 := fun hz => hn (hA0 hz)
    have hβ : β r ≠ 0 := by intro hz; exact hbn (by simp [b, hz])
    have hr : r ∈ closedBall (3 / 2 : ℝ) 1 := by
      have ht := subset_tsupport (β : ℝ → ℝ) hβ
      simpa only [β.tsupport_eq, β] using ht
    exact ⟨hr, (hbs hbn).2.1.le, (hbs hbn).2.2.le⟩
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨r, ξ⟩
    by_cases hr : 0 < r
    · by_cases hξ : ξ = 0
      · subst ξ
        apply (show ContDiffAt ℝ ∞ (fun _ : ℝ × Space n => (0 : ℂ)) (r, 0) from
          contDiffAt_const).congr_of_eventuallyEq
        filter_upwards [γ.eventuallyEq_one.comp_tendsto continuousAt_snd] with p hp
        change γ p.2 = 1 at hp
        exact hA0 (p := p) (by simp [b, hp])
      · have hnorm : ContDiffAt ℝ ∞ (fun p : ℝ × Space n => ‖p.2‖) (r, ξ) :=
          (contDiffAt_norm ℝ hξ).comp _ contDiffAt_snd
        have hpow : ContDiffAt ℝ ∞ (fun p : ℝ × Space n => p.1 ^ (-2 * α)) (r, ξ) :=
          contDiffAt_fst.rpow_const_of_ne hr.ne'
        have hsum : ContDiffAt ℝ ∞ (fun p : ℝ × Space n => (p.1 + ‖p.2‖) ^ (α - 1)) (r, ξ) :=
          (contDiffAt_fst.add hnorm).rpow_const_of_ne (by dsimp <;> positivity)
        exact Complex.ofRealCLM.contDiff.comp_contDiffAt _
          (hb.contDiffAt.mul (((contDiffAt_const.mul (hnorm.pow 2)).mul hpow).mul hsum))
    · have hnot : r ∉ tsupport (β : ℝ → ℝ) := by
        rw [β.tsupport_eq]
        intro h
        have ht : |r - 3 / 2| ≤ 1 := by simpa only [mem_closedBall, Real.dist_eq, β] using h
        have := (abs_le.mp ht).1
        linarith
      apply (show ContDiffAt ℝ ∞ (fun _ : ℝ × Space n => (0 : ℂ)) (r, ξ) from
        contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto continuousAt_fst] with p hp
      change β p.1 = 0 at hp
      exact hA0 (p := p) (by simp [b, hp])
  · apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (3 / 2 : ℝ) 1).prod (isCompact_closedBall (0 : Space n) 3))
    intro p hp
    have ht := hsupport (subset_tsupport A hp)
    exact ⟨ht.1, by simpa only [mem_closedBall, dist_zero_right] using ht.2.2⟩
  · intro r hr
    have ht := (hsupport hr).2.1
    norm_num at ht
  · intro r ξ hr1 hr2 hξ1 hξ2
    have hβ : β r = 1 := β.one_of_mem_closedBall (by
      simp only [mem_closedBall, Real.dist_eq, β]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hζ : ζ ξ = 1 := ζ.one_of_mem_closedBall (by simpa only [mem_closedBall, dist_zero_right, ζ] using hξ2)
    have hγ : γ ξ = 0 := γ.zero_of_le_dist (by simpa only [dist_zero_right, γ] using hξ1)
    simp only [A, b, hβ, hζ, hγ, sub_zero, mul_one, one_mul]
  · intro r ξ hn
    exact hbs (fun hz => hn (hA0 hz))

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Filter
open scoped ContDiff Topology

noncomputable def steinRemainder {n : ℕ} (α : ℝ) (p : ℝ × Space n) : ℝ :=
  if ‖p.2‖ < p.1 then
    2 * α / p.1 ^ 2 * (1 - ‖p.2‖ ^ 2 / p.1 ^ 2) ^ (α - 1) *
      (1 - OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (p.1 - ‖p.2‖)))
  else 0

theorem steinRemainder_zero_near_cone {n : ℕ} (α : ℝ) {p : ℝ × Space n}
    (hp : p.1 - ‖p.2‖ < 1 / 4) : steinRemainder α p = 0 := by
  by_cases h : ‖p.2‖ < p.1
  · have hc : OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (p.1 - ‖p.2‖)) = 1 :=
      OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.one_of_mem_closedBall (by
        simp only [mem_closedBall, Real.dist_eq, sub_zero, OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    simp [steinRemainder, h, hc]
  · simp [steinRemainder, h]

theorem steinRemainder_eq_without_cutoff {n : ℕ} (α : ℝ) {p : ℝ × Space n}
    (hp : 1 / 2 < p.1 - ‖p.2‖) :
    steinRemainder α p = 2 * α / p.1 ^ 2 *
      (1 - ‖p.2‖ ^ 2 / p.1 ^ 2) ^ (α - 1) := by
  have hc : OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (p.1 - ‖p.2‖)) = 0 :=
    OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.zero_of_le_dist (by
      simp only [Real.dist_eq, sub_zero, OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff]
      rw [abs_of_pos (by linarith)]
      linarith)
  simp [steinRemainder, show ‖p.2‖ < p.1 by linarith, hc]

theorem contDiffAt_steinRemainder {n : ℕ} (α : ℝ) {p : ℝ × Space n}
    (hr : 1 / 2 < p.1) : ContDiffAt ℝ ∞ (steinRemainder α) p := by
  have hgap : Continuous (fun q : ℝ × Space n => q.1 - ‖q.2‖) :=
    continuous_fst.sub continuous_snd.norm
  by_cases hnear : p.1 - ‖p.2‖ < 1 / 4
  · apply (show ContDiffAt ℝ ∞ (fun _ : ℝ × Space n => (0 : ℝ)) p from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hgap continuous_const).mem_nhds hnear] with q hq
    exact steinRemainder_zero_near_cone α hq
  have hρ : ‖p.2‖ < p.1 := by linarith
  have hr0 : p.1 ≠ 0 := by linarith
  have hbase : 0 < 1 - ‖p.2‖ ^ 2 / p.1 ^ 2 := by
    have hr2 : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hr0
    have hsq : ‖p.2‖ ^ 2 < p.1 ^ 2 := by nlinarith [norm_nonneg p.2]
    have hd : ‖p.2‖ ^ 2 / p.1 ^ 2 < 1 := (div_lt_one hr2).mpr hsq
    linarith
  have hden : ContDiffAt ℝ ∞ (fun q : ℝ × Space n => q.1 ^ 2) p :=
    contDiffAt_fst.pow 2
  have hnzero : (fun q : ℝ × Space n => q.1 ^ 2) p ≠ 0 := pow_ne_zero 2 hr0
  have hrat : ContDiffAt ℝ ∞ (fun q : ℝ × Space n => 2 * α / q.1 ^ 2) p :=
    contDiffAt_const.div hden hnzero
  have hinner : ContDiffAt ℝ ∞ (fun q : ℝ × Space n =>
      1 - ‖q.2‖ ^ 2 / q.1 ^ 2) p :=
    contDiffAt_const.sub ((contDiffAt_snd.norm_sq ℝ).div hden hnzero)
  have hmain : ContDiffAt ℝ ∞ (fun q : ℝ × Space n =>
      2 * α / q.1 ^ 2 * (1 - ‖q.2‖ ^ 2 / q.1 ^ 2) ^ (α - 1)) p :=
    hrat.mul (hinner.rpow_const_of_ne hbase.ne')
  by_cases hz : p.2 = 0
  · apply hmain.congr_of_eventuallyEq
    have hlarge : 1 / 2 < p.1 - ‖p.2‖ := by simpa [hz] using hr
    filter_upwards [(isOpen_lt continuous_const hgap).mem_nhds hlarge] with q hq
    exact steinRemainder_eq_without_cutoff α hq
  · have hnorm : ContDiffAt ℝ ∞ (fun q : ℝ × Space n => ‖q.2‖) p :=
      (contDiffAt_norm ℝ hz).comp p contDiffAt_snd
    have hc : ContDiffAt ℝ ∞ (fun q : ℝ × Space n =>
        1 - OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (q.1 - ‖q.2‖))) p :=
      contDiffAt_const.sub (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff.contDiff.comp_contDiffAt p
        (contDiffAt_const.mul (contDiffAt_fst.sub hnorm)))
    apply (hmain.mul hc).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_fst).mem_nhds hρ] with q hq
    simp only [steinRemainder, ite_eq_left hq]

/-- Smooth compact low-frequency remainder after removal of the singular
boundary shells, with the quadratic zero at the origin factored out. -/
theorem exists_stein_remainder (n : ℕ) (α : ℝ) :
    ∃ C : ℝ × Space n → ℂ, ContDiff ℝ ∞ C ∧ HasCompactSupport C ∧
      (∀ r ξ, 1 ≤ r → r ≤ 2 →
        (‖ξ‖ ^ 2 : ℝ) * C (r, ξ) =
          (OAI.Analysis.Fourier.SquareFunction.radiusMultiplier α ‖ξ‖ r : ℂ) *
            (1 - (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ‖ξ‖)) : ℂ))) ∧
      (∀ r ξ, 3 ≤ ‖ξ‖ → C (r, ξ) = 0) := by
  let β : ContDiffBump (3 / 2 : ℝ) :=
    { rIn := 1 / 2, rOut := 3 / 4, rIn_pos := by norm_num,
      rIn_lt_rOut := by norm_num }
  let C : ℝ × Space n → ℂ := fun p => (β p.1 * steinRemainder α p : ℝ)
  have hβ0 {r : ℝ} (hr : r ≤ 1 / 2) : r ∉ tsupport (β : ℝ → ℝ) := by
    rw [β.tsupport_eq]
    intro h
    have ht : |r - 3 / 2| ≤ 3 / 4 := by
      simpa only [mem_closedBall, Real.dist_eq, β] using h
    have := (abs_le.mp ht).1
    linarith
  have hCn {r : ℝ} {ξ : Space n} (hn : C (r, ξ) ≠ 0) :
      |r - 3 / 2| < 3 / 4 ∧ ‖ξ‖ < r := by
    have hb : β r ≠ 0 := by intro h; exact hn (by simp [C, h])
    have hg : ‖ξ‖ < r := by
      by_contra h
      exact hn (by simp [C, steinRemainder, h])
    refine ⟨?_, hg⟩
    have hs : r ∈ Function.support β := hb
    simpa only [β.support_eq, mem_ball, Real.dist_eq, β] using hs
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hr : 1 / 2 < p.1
    · exact Complex.ofRealCLM.contDiff.comp_contDiffAt p
        (((β.contDiff.comp contDiff_fst).contDiffAt).mul (contDiffAt_steinRemainder α hr))
    · apply (show ContDiffAt ℝ ∞ (fun _ : ℝ × Space n => (0 : ℂ)) p from
        contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp (hβ0 (le_of_not_gt hr))).comp_tendsto
        continuousAt_fst] with q hq
      change β q.1 = 0 at hq
      simp [C, hq]
  · apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (3 / 2 : ℝ) (3 / 4)).prod
        (isCompact_closedBall (0 : Space n) 3))
    rintro ⟨r, ξ⟩ hn
    have hs := hCn hn
    refine ⟨?_, ?_⟩
    · simpa only [mem_closedBall, Real.dist_eq] using hs.1.le
    · simp only [mem_closedBall, dist_zero_right]
      have := (abs_lt.mp hs.1).2
      linarith
  · intro r ξ hr1 hr2
    have hb : β r = 1 := β.one_of_mem_closedBall (by
      simp only [mem_closedBall, Real.dist_eq, β]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    by_cases hg : ‖ξ‖ < r
    · simp only [C, hb, one_mul, steinRemainder, hg, ite_true, if_true,
        OAI.Analysis.Fourier.SquareFunction.radiusMultiplier]
      push_cast
      ring
    · simp [C, steinRemainder, OAI.Analysis.Fourier.SquareFunction.radiusMultiplier, hg]
  · intro r ξ hξ
    by_contra hn
    have hs := hCn hn
    have := (abs_lt.mp hs.1).2
    linarith

end OAI.Analysis.Fourier.WavePackets
end
end

section
section
open OAI.Analysis.Fourier.Wave

/-! The Stein square-function estimate, deduced from Euclidean local smoothing.
The operator here is the actual radius derivative Fourier integral, not a
surrogate square function or an assumed multiplier estimate. -/

namespace OAI.Analysis.Fourier.SquareFunction

open _root_.MeasureTheory Set
open scoped ENNReal ContDiff

theorem localSmoothing_steinSquareFunction_gt_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p α : ℝ} (hp : 2 < p)
    (hα : 1 / 2 + OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  let : NeZero n := ⟨by omega⟩
  have hα0 : 1 / 2 < α := by
    have : 0 ≤ OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := le_max_left _ _
    linarith
  obtain ⟨B, hB, hcB, hzB, heB, hsB⟩ := OAI.Analysis.Fourier.WavePackets.exists_stein_amplitude n α
  obtain ⟨C, hC, hcC, heC, hsC⟩ := OAI.Analysis.Fourier.WavePackets.exists_stein_remainder n α
  let A : ℝ × Space n → ℂ := fun z => (‖z.2‖ ^ 2 : ℝ) * C z
  have hA : ContDiff ℝ ∞ A :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_snd.norm_sq ℝ)).mul hC
  have hcA : HasCompactSupport A := hcC.mul_left
  have heA (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) (ξ : Space n) :
      A (r, ξ) = (radiusMultiplier α ‖ξ‖ r : ℂ) *
        (1 - (OAI.Analysis.Fourier.BochnerRiesz.radialPartitionCutoff (4 * (r - ‖ξ‖)) : ℂ)) :=
    heC r ξ hr.1 hr.2
  obtain ⟨E, hE, hEb⟩ := localSmoothing_boundaryShellEnvelope hls hn hB hcB hzB
    (fun r ξ h => ⟨(hsB r ξ h).2.1.le, (hsB r ξ h).2.2.le⟩) hp hα 2
  obtain ⟨D, hD, hDb⟩ := dyadicRemainderSquare_bound hA hcA hα0 hp
    (fun r hr ξ => by rw [heA r hr ξ]; exact norm_remainder_symbol_le α ‖ξ‖ r)
  have hED : E + D ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hE, hD⟩
  have hconstant : E + D ≤ ENNReal.ofReal ((E + D).toReal + 1) := by
    calc
      _ = ENNReal.ofReal (E + D).toReal := (ENNReal.ofReal_toReal hED).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(E + D).toReal + 1, by positivity, fun f => ?_⟩
  have hpoint (x : Space n) : OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f x ≤
      boundaryShellEnvelope B hB.continuous α 2 f x + dyadicSmoothRadiusSquare A hA.continuous f x := by
    apply (steinSquareFunction_le_boundary_add_remainder hA.continuous hcA hα0 heA f x).trans
    exact add_le_add (dyadicBoundarySquare_le_envelope hB.continuous hcB hα0
      (fun r hr ξ => heB r ξ hr.1 hr.2) f x) le_rfl
  have hb : eLpNorm (OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f) (ENNReal.ofReal p) volume ≤
      (E + D) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ eLpNorm (fun x => boundaryShellEnvelope B hB.continuous α 2 f x +
          dyadicSmoothRadiusSquare A hA.continuous f x) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_enorm
          (fun x => by simpa only [enorm_eq_self] using hpoint x)
      _ ≤ eLpNorm (boundaryShellEnvelope B hB.continuous α 2 f) (ENNReal.ofReal p) volume +
          eLpNorm (dyadicSmoothRadiusSquare A hA.continuous f) (ENNReal.ofReal p) volume :=
        eLpNorm_add_le (hf := (show Measurable (boundaryShellEnvelope B hB.continuous α 2 f) from
          Measurable.ennreal_tsum fun _ => (measurable_dyadicAmplitudeShellSquare hB.continuous hcB
            _ _ f).const_mul _).aestronglyMeasurable)
          (hg := (show Measurable (dyadicSmoothRadiusSquare A hA.continuous f) by
            let : MeasurableSpace RadiusHilbert := borel RadiusHilbert
            let : BorelSpace RadiusHilbert := ⟨rfl⟩
            unfold dyadicSmoothRadiusSquare countableSquareNorm
            exact (Measurable.tsum fun k => (continuous_convolve_dilated_smoothRadiusKernel A
              hA.continuous hcA (by positivity) f.integrable).measurable.enorm.pow_const _).pow_const _
            ).aestronglyMeasurable)
          (by simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith))
      _ ≤ E * eLpNorm f (ENNReal.ofReal p) volume + D * eLpNorm f (ENNReal.ofReal p) volume :=
        add_le_add (hEb f) (hDb f)
      _ = _ := (add_mul _ _ _).symm
  exact ⟨⟨(measurable_steinSquareFunction α f).aestronglyMeasurable,
    hb.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hED)
      (SchwartzMap.memLp f _ volume).eLpNorm_lt_top)⟩, hb.trans (mul_le_mul' hconstant le_rfl)⟩

theorem stein_threshold_eq (n : ℕ) (p : ℝ) :
    1 / 2 + OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = max (1 / 2) ((n : ℝ) * (1 / 2 - 1 / p)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [add_max]
  congr 1 <;> ring

/-- The complete strict Stein range, including the unconditional Plancherel
endpoint p=2. No auxiliary analytic estimate is assumed. -/
theorem localSmoothing_steinSquareConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.Analysis.Fourier.SquareFunction.SteinSquareConjecture := by
  intro n hn p α hp hα
  by_cases hp2 : p = 2
  · subst p
    let : NeZero n := ⟨by omega⟩
    have hα0 : 1 / 2 < α := lt_of_le_of_lt (le_max_left _ _) hα
    simpa only [ENNReal.ofReal_ofNat] using steinSquareFunction_L2 (n := n) hα0
  · exact localSmoothing_steinSquareFunction_gt_two hls hn (lt_of_le_of_ne hp (Ne.symm hp2))
      (by rwa [stein_threshold_eq])

end OAI.Analysis.Fourier.SquareFunction
end
end

section
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.Fourier.SquareFunction

def radiusPower (α ρ r : ℝ) : ℝ := (max (1 - (ρ / r) ^ 2) 0) ^ α

def radiusPowerDerivative (α ρ r : ℝ) : ℝ := r⁻¹ * radiusMultiplier α ρ r

theorem radiusPower_nonneg (α ρ r : ℝ) : 0 ≤ radiusPower α ρ r :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem radiusPower_le_one {α : ℝ} (hα : 0 ≤ α) (ρ r : ℝ) :
    radiusPower α ρ r ≤ 1 := by
  apply Real.rpow_le_one (le_max_right _ _) _ hα
  exact max_le (by nlinarith [sq_nonneg (ρ / r)]) zero_le_one

theorem radiusPower_continuousOn {α : ℝ} (hα : 0 < α) (ρ : ℝ) :
    ContinuousOn (radiusPower α ρ) (Ioi 0) := by
  intro r hr
  have hc : ContinuousAt (fun r : ℝ => max (1 - (ρ / r) ^ 2) 0) r :=
    (continuousAt_const.sub ((continuousAt_const.div continuousAt_id
      (ne_of_gt hr)).pow 2)).max continuousAt_const
  exact ((Real.continuous_rpow_const hα.le).continuousAt.comp hc).continuousWithinAt

theorem radiusPower_zero {α ρ r : ℝ} (hα : 0 < α) (hr : 0 < r) (hρr : r ≤ ρ) :
    radiusPower α ρ r = 0 := by
  have h : 1 ≤ ρ / r := (le_div_iff₀ hr).mpr (by simpa using hρr)
  have hb : 1 - (ρ / r) ^ 2 ≤ 0 := by nlinarith
  simp [radiusPower, max_eq_right hb, Real.zero_rpow hα.ne']

theorem radiusPower_hasDerivAt {α ρ r : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r) :
    HasDerivAt (radiusPower α ρ) (radiusPowerDerivative α ρ r) r := by
  have hr : 0 < r := lt_of_le_of_lt hρ hρr
  have hb : 0 < 1 - ρ ^ 2 / r ^ 2 := by
    have hh : ρ ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr (by nlinarith)
    linarith
  have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hd := ((hasDerivAt_const r (1 : ℝ)).sub
    ((hasDerivAt_const r (ρ ^ 2)).div hp (pow_ne_zero 2 hr.ne'))).rpow_const
      (p := α) (Or.inl hb.ne')
  simp only [Pi.sub_apply, Pi.div_apply] at hd
  have he : radiusPower α ρ =ᶠ[𝓝 r] (fun s : ℝ => (1 - ρ ^ 2 / s ^ 2) ^ α) := by
    have hc : ContinuousAt (fun s : ℝ => 1 - ρ ^ 2 / s ^ 2) r :=
      continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr.ne'))
    filter_upwards [hc.eventually (lt_mem_nhds hb)] with s hs
    simp only [radiusPower, div_pow, max_eq_left hs.le]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  all_goals try with_reducible_and_instances rfl
  simp only [radiusPowerDerivative, radiusMultiplier, ite_eq_left hρr]
  field_simp [hr.ne']
  ; ring

theorem radiusPowerDerivative_nonneg {α ρ r : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    0 ≤ radiusPowerDerivative α ρ r := by
  unfold radiusPowerDerivative radiusMultiplier
  split_ifs with h
  · have hb : 0 ≤ 1 - ρ ^ 2 / r ^ 2 := by
      have hh : ρ ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr (by nlinarith)
      linarith
    exact mul_nonneg (inv_nonneg.mpr hr.le) (mul_nonneg (by positivity) (Real.rpow_nonneg hb _))
  · simp

theorem radiusPower_intervalIntegral_above {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (ha : 0 < a) (hρa : ρ ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (radiusPowerDerivative α ρ) volume a b ∧
      (∫ r in a..b, radiusPowerDerivative α ρ r) = radiusPower α ρ b - radiusPower α ρ a := by
  have hc : ContinuousOn (radiusPower α ρ) (Icc a b) :=
    (radiusPower_continuousOn hα ρ).mono (fun x hx => lt_of_lt_of_le ha hx.1)
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (radiusPower α ρ) (radiusPowerDerivative α ρ x) x :=
    fun x hx => radiusPower_hasDerivAt hρ (lt_of_le_of_lt hρa hx.1)
  have hi : IntervalIntegrable (radiusPowerDerivative α ρ) volume a b := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le hab] using hc
    · simpa only [min_eq_left hab, max_eq_right hab] using hd
    · intro x hx
      exact radiusPowerDerivative_nonneg hα.le hρ (lt_of_lt_of_le ha (by simpa only [min_eq_left hab] using hx.1.le))
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi⟩

theorem radiusPower_intervalIntegral_below {α ρ a b : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) (hbρ : b ≤ ρ) :
    IntervalIntegrable (radiusPowerDerivative α ρ) volume a b ∧
      (∫ r in a..b, radiusPowerDerivative α ρ r) = radiusPower α ρ b - radiusPower α ρ a := by
  have he : EqOn (radiusPowerDerivative α ρ) (fun _ => (0 : ℝ)) (uIcc a b) := by
    intro x hx
    have hx' : x ∈ Icc a b := by simpa only [uIcc_of_le hab] using hx
    simp only [radiusPowerDerivative, radiusMultiplier, ite_eq_right (not_lt.mpr (hx'.2.trans hbρ)), mul_zero]
  have hi : IntervalIntegrable (radiusPowerDerivative α ρ) volume a b :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a b).congr_uIoo
      (fun x hx => (he (Ioo_subset_Icc_self hx)).symm)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_zero,
    radiusPower_zero hα (lt_of_lt_of_le ha hab) hbρ, radiusPower_zero hα ha (hab.trans hbρ)]
  simp

/-- FTC remains valid across the singular moving boundary for every positive
Bochner--Riesz exponent. Nonnegativity supplies integrability at that boundary. -/
theorem radiusPower_intervalIntegral {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (radiusPowerDerivative α ρ) volume a b ∧
      (∫ r in a..b, radiusPowerDerivative α ρ r) = radiusPower α ρ b - radiusPower α ρ a := by
  by_cases hρa : ρ ≤ a
  · exact radiusPower_intervalIntegral_above hα hρ ha hρa hab
  by_cases hbρ : b ≤ ρ
  · exact radiusPower_intervalIntegral_below hα ha hab hbρ
  have haρ : a < ρ := lt_of_not_ge hρa
  have hρb : ρ < b := lt_of_not_ge hbρ
  obtain ⟨hi₁, he₁⟩ := radiusPower_intervalIntegral_below hα ha haρ.le le_rfl
  obtain ⟨hi₂, he₂⟩ := radiusPower_intervalIntegral_above hα hρ (ha.trans haρ) le_rfl hρb.le
  refine ⟨hi₁.trans hi₂, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, he₁, he₂]
  ring

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.Fourier.SquareFunction

def radiusPowerIntegral {n : ℕ} (α : ℝ) (g : Space n → ℂ) (r : ℝ) : ℂ :=
  ∫ ξ, radiusPower α ‖ξ‖ r • g ξ

def radiusPowerIntegralDerivative {n : ℕ} (α : ℝ) (g : Space n → ℂ) (r : ℝ) : ℂ :=
  ∫ ξ, radiusPowerDerivative α ‖ξ‖ r • g ξ

theorem measurable_radiusPowerDerivative (α : ℝ) :
    Measurable (fun p : ℝ × ℝ => radiusPowerDerivative α p.1 p.2) :=
  measurable_snd.inv.mul (measurable_radiusMultiplier α)

theorem integrable_radiusPower_mul {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {g : Space n → ℂ} (hg : Integrable g) (r : ℝ) :
    Integrable (fun ξ => radiusPower α ‖ξ‖ r • g ξ) := by
  refine hg.norm.mono' ?_ ?_
  · have hm : Measurable (fun ξ : Space n => radiusPower α ‖ξ‖ r) := by
      unfold radiusPower
      fun_prop
    exact hm.aestronglyMeasurable.smul hg.aestronglyMeasurable
  · filter_upwards [] with ξ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radiusPower_nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (radiusPower_le_one hα _ _)

theorem radiusPowerDerivative_integral_norm {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (ha : 0 < a) (hab : a ≤ b) (z : ℂ) :
    (∫ r in Ioc a b, ‖radiusPowerDerivative α ρ r • z‖) =
      (radiusPower α ρ b - radiusPower α ρ a) * ‖z‖ := by
  have he : (∫ r in Ioc a b, ‖radiusPowerDerivative α ρ r • z‖) =
      ∫ r in Ioc a b, radiusPowerDerivative α ρ r * ‖z‖ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (radiusPowerDerivative_nonneg hα.le hρ (ha.trans hr.1))]
  rw [he, integral_mul_const, ← intervalIntegral.integral_of_le hab,
    (radiusPower_intervalIntegral hα hρ ha hab).2]

theorem integrable_radiusPowerDerivative_prod {n : ℕ} {α a b : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b)
    {g : Space n → ℂ} (hg : Integrable g) :
    Integrable (fun p : Space n × ℝ => radiusPowerDerivative α ‖p.1‖ p.2 • g p.1)
      (volume.prod (volume.restrict (Ioc a b))) := by
  have hm : AEStronglyMeasurable
      (fun p : Space n × ℝ => radiusPowerDerivative α ‖p.1‖ p.2 • g p.1)
      (volume.prod (volume.restrict (Ioc a b))) := by
    exact ((measurable_radiusPowerDerivative α).comp
      (continuous_fst.norm.measurable.prodMk measurable_snd)).aestronglyMeasurable.smul
      hg.aestronglyMeasurable.comp_fst
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [] with ξ
    exact ((radiusPower_intervalIntegral hα (norm_nonneg ξ) ha hab).1.1).smul_const (g ξ)
  · refine hg.norm.mono' ?_ ?_
    · exact hm.norm.integral_prod_right'
    · filter_upwards [] with ξ
      rw [radiusPowerDerivative_integral_norm hα (norm_nonneg ξ) ha hab]
      have hnonneg : 0 ≤ ∫ r in Ioc a b, ‖radiusPowerDerivative α ‖ξ‖ r • g ξ‖ :=
        integral_nonneg (fun _ => norm_nonneg _)
      rw [radiusPowerDerivative_integral_norm hα (norm_nonneg ξ) ha hab] at hnonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      apply mul_le_of_le_one_left (norm_nonneg _)
      linarith [radiusPower_le_one hα.le ‖ξ‖ b, radiusPower_nonneg α ‖ξ‖ a]

theorem radiusPowerIntegral_sub {n : ℕ} {α a b : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b)
    {g : Space n → ℂ} (hg : Integrable g) :
    radiusPowerIntegral α g b - radiusPowerIntegral α g a =
      ∫ r in a..b, radiusPowerIntegralDerivative α g r := by
  rw [radiusPowerIntegral, radiusPowerIntegral,
    ← integral_sub (integrable_radiusPower_mul hα.le hg b) (integrable_radiusPower_mul hα.le hg a)]
  have he : (fun ξ : Space n => radiusPower α ‖ξ‖ b • g ξ - radiusPower α ‖ξ‖ a • g ξ) =
      fun ξ => ∫ r in Ioc a b, radiusPowerDerivative α ‖ξ‖ r • g ξ := by
    funext ξ
    rw [integral_smul_const, ← intervalIntegral.integral_of_le hab,
      (radiusPower_intervalIntegral hα (norm_nonneg ξ) ha hab).2, sub_smul]
  rw [he, integral_integral_swap (integrable_radiusPowerDerivative_prod hα ha hab hg),
    ← intervalIntegral.integral_of_le hab]
  rfl

theorem hasDerivAt_radiusPowerIntegral_of_continuousDerivative {n : ℕ} {α r : ℝ}
    (hα : 0 < α) (hr : 0 < r) {g : Space n → ℂ} (hg : Integrable g)
    (hc : ContinuousOn (radiusPowerIntegralDerivative α g) (Ioi 0)) :
    HasDerivAt (radiusPowerIntegral α g) (radiusPowerIntegralDerivative α g r) r := by
  let a : ℝ := r / 2
  have ha : 0 < a := by dsimp [a] <;> positivity
  have har : a < r := by dsimp [a] <;> linarith
  have hi : IntervalIntegrable (radiusPowerIntegralDerivative α g) volume a r := by
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    intro s hs
    have hs' : s ∈ Icc a r := by simpa only [uIcc_of_le har.le] using hs
    exact lt_of_lt_of_le ha hs'.1
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc r hr)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hr))).hasDerivAt
  have he : radiusPowerIntegral α g =ᶠ[𝓝 r]
      (fun s => radiusPowerIntegral α g a + ∫ t in a..s, radiusPowerIntegralDerivative α g t) := by
    filter_upwards [lt_mem_nhds har] with s hs
    exact (sub_eq_iff_eq_add.mp (radiusPowerIntegral_sub hα ha hs.le hg)).trans (add_comm _ _)
  exact (hd.const_add (radiusPowerIntegral α g a)).congr_of_eventuallyEq he

end OAI.Analysis.Fourier.SquareFunction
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

instance sphereMeasure_isFinite (n : ℕ) : IsFiniteMeasure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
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

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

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

end OAI.Analysis.Fourier.Radial
end
end
end

section
section
/-! Elementary conversion of normalized radial asymptotics to global decay. -/

noncomputable section
namespace OAI.Analysis.Fourier.Radial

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

end OAI.Analysis.Fourier.Restriction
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
/-! The complete Bochner--Riesz consequence, including p=1 and p=∞. -/

open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial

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

end OAI.Analysis.Fourier.Restriction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.Fourier.SquareFunction

def bochnerRieszFrequencyIntegrand {n : ℕ} (f : Space n → ℂ) (x ξ : Space n) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ

theorem continuous_bochnerRieszFrequencyIntegrand {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Continuous (bochnerRieszFrequencyIntegrand f x) := by
  have hF := OAI.Analysis.Fourier.Restriction.continuous_angularFourier f.integrable
  unfold bochnerRieszFrequencyIntegrand
  fun_prop

theorem norm_bochnerRieszFrequencyIntegrand {n : ℕ}
    (f : Space n → ℂ) (x ξ : Space n) :
    ‖bochnerRieszFrequencyIntegrand f x ξ‖ = ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ‖ := by
  simp [bochnerRieszFrequencyIntegrand, Complex.norm_exp]

theorem integrable_bochnerRieszFrequencyIntegrand {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (bochnerRieszFrequencyIntegrand f x) :=
  (OAI.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f).norm.mono'
    (continuous_bochnerRieszFrequencyIntegrand f x).aestronglyMeasurable
    (Eventually.of_forall (fun ξ => le_of_eq (norm_bochnerRieszFrequencyIntegrand f x ξ)))

theorem bochnerRiesz_eq_radiusPowerIntegral {n : ℕ} (α r : ℝ)
    (f : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz α r f x = (((2 * Real.pi)^n)⁻¹ : ℝ) •
      OAI.Analysis.Fourier.SquareFunction.radiusPowerIntegral α (bochnerRieszFrequencyIntegrand f x) r := by
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz OAI.Analysis.Fourier.LocalSmoothing.angularInverse OAI.Analysis.Fourier.SquareFunction.radiusPowerIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, OAI.Analysis.Fourier.SquareFunction.radiusPower, bochnerRieszFrequencyIntegrand,
    Complex.real_smul]
  ring

theorem radiusDerivative_eq_radiusPowerIntegralDerivative {n : ℕ}
    (α r : ℝ) (f : Space n → ℂ) (x : Space n) :
    r⁻¹ • OAI.Analysis.Fourier.SquareFunction.radiusDerivative α r f x = (((2 * Real.pi)^n)⁻¹ : ℝ) •
      OAI.Analysis.Fourier.SquareFunction.radiusPowerIntegralDerivative α (bochnerRieszFrequencyIntegrand f x) r := by
  unfold OAI.Analysis.Fourier.SquareFunction.radiusDerivative OAI.Analysis.Fourier.LocalSmoothing.angularInverse OAI.Analysis.Fourier.SquareFunction.radiusPowerIntegralDerivative
  rw [smul_comm (r⁻¹), ← integral_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [OAI.Analysis.Fourier.SquareFunction.radiusPowerDerivative, OAI.Analysis.Fourier.SquareFunction.radiusDerivativeSymbol, OAI.Analysis.Fourier.SquareFunction.radiusMultiplier,
    bochnerRieszFrequencyIntegrand, Complex.real_smul, Complex.ofReal_mul]
  ring

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology

namespace OAI.Analysis.Fourier.SquareFunction

theorem radius_derivative_integral_dilation {n : ℕ} (α : ℝ)
    (g : Space n → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ ξ, (r⁻¹ * radiusMultiplier α ‖ξ‖ r) • g ξ) =
      (r^n * r⁻¹) • ∫ ξ, radiusMultiplier α ‖ξ‖ 1 • g (r • ξ) := by
  let F : Space n → ℂ := fun ξ => (r⁻¹ * radiusMultiplier α ‖ξ‖ r) • g ξ
  have hchange : (∫ ξ, F (r • ξ)) = (r^n)⁻¹ • ∫ ξ, F ξ := by
    simpa only [Space,finrank_euclideanSpace_fin] using
      Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n)) F r (hR:=hr.le)
  have hkernel (ξ : Space n) : radiusMultiplier α ‖r • ξ‖ r =
      radiusMultiplier α ‖ξ‖ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simpa only [mul_one] using radiusMultiplier_scale hr α ‖ξ‖ 1
  calc
    (∫ ξ, F ξ) = r^n • ∫ ξ, F (r • ξ) := by
      rw [hchange,smul_smul,mul_inv_cancel₀ (pow_ne_zero n hr.ne'),one_smul]
    _ = r^n • (r⁻¹ • ∫ ξ, radiusMultiplier α ‖ξ‖ 1 • g (r • ξ)) := by
      congr 1
      simp only [F,hkernel,mul_smul,integral_smul]
    _ = _ := smul_smul _ _ _

theorem continuous_integral_fixed_weight_dilate {n : ℕ}
    {w : Space n → ℝ} (hw : Integrable w) {g : Space n → ℂ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ ξ, ‖g ξ‖ ≤ M) :
    Continuous (fun r : ℝ => ∫ ξ, w ξ • g (r • ξ)) := by
  apply continuous_of_dominated
    (bound := fun ξ => ‖w ξ‖ * M)
  · intro r
    have hg' : Continuous (fun ξ : Space n => g (r • ξ)) := hg.comp (by fun_prop)
    exact hw.aestronglyMeasurable.smul hg'.aestronglyMeasurable
  · intro r
    filter_upwards [] with ξ
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · exact hw.norm.mul_const M
  · filter_upwards [] with ξ
    have hg' : Continuous (fun r : ℝ => g (r • ξ)) := hg.comp (by fun_prop)
    exact (continuous_const (y:=w ξ) : Continuous (fun _ : ℝ => w ξ)).smul hg'

theorem continuousOn_radius_derivative_integral_of_unit_integrable {n : ℕ}
    (α : ℝ) (hw : Integrable (fun ξ : Space n => radiusMultiplier α ‖ξ‖ 1))
    {g : Space n → ℂ} (hg : Continuous g) {M : ℝ} (hM : ∀ ξ, ‖g ξ‖ ≤ M) :
    ContinuousOn (fun r => ∫ ξ, (r⁻¹ * radiusMultiplier α ‖ξ‖ r) • g ξ) (Ioi 0) := by
  have hc := continuous_integral_fixed_weight_dilate hw hg hM
  have hf : ContinuousOn (fun r : ℝ => (r^n * r⁻¹) •
      ∫ ξ, radiusMultiplier α ‖ξ‖ 1 • g (r • ξ)) (Ioi 0) :=
    (continuousOn_id.pow n |>.mul (continuousOn_id.inv₀ fun r hr => ne_of_gt hr)).smul hc.continuousOn
  apply hf.congr
  intro r hr
  exact radius_derivative_integral_dilation α g hr

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory FourierTransform Set Metric
open scoped ContDiff ENNReal

namespace OAI.Analysis.Fourier.SquareFunction

/-- The singular differentiated radial multiplier is integrable at unit
radius. A compact smooth Fourier cutoff extracts one good radius from
the square-function integrability theorem, and dilation removes that
radius. No pointwise domination across a moving singular sphere is used. -/
theorem integrable_radiusMultiplier_unit {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1/2 < α) :
    Integrable (fun ξ : Space n => radiusMultiplier α ‖ξ‖ 1) := by
  let b : ContDiffBump (0 : Space n) := ⟨2,3,by norm_num,by norm_num⟩
  let g : Space n → ℂ := fun ξ => (b ξ : ℂ)
  have hgd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 3)
    intro ξ hξ
    have hnorm : 3 < ‖ξ‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hξ
    have hb : b ξ = 0 := b.zero_of_le_dist (by simpa using hnorm.le)
    simp only [g,hb,Complex.ofReal_zero]
  let G : SchwartzMap (Space n) ℂ := hgc.toSchwartzMap hgd
  let f : SchwartzMap (Space n) ℂ := 𝓕⁻ G
  have hF (ξ : Space n) : (𝓕 f) ξ = (b ξ : ℂ) := by
    dsimp only [f]
    rw [fourier_fourierInv_eq]
    rfl
  have hae := ae_integrable_radius_symbol_schwartz hα f
  have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun r hr => by exact lt_trans zero_lt_one hr.1
  have hpos : volume (Ioo (1 : ℝ) 2) ≠ 0 := by simp
  obtain ⟨r,hr,hri⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae_restrict_of_subset hsub hae)
  have hrpos : 0 < r := lt_trans zero_lt_one hr.1
  have hc : Integrable (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ)) := by
    apply hri.congr
    filter_upwards [] with ξ
    rw [hF]
    by_cases hξ : ‖ξ‖ < r
    · have hb : b ξ = 1 := b.one_of_mem_closedBall (by
        simpa only [mem_closedBall,dist_zero_right] using (hξ.trans hr.2).le)
      simp only [hb,Complex.ofReal_one,mul_one]
    · simp only [radiusMultiplier,ite_eq_right hξ,Complex.ofReal_zero,zero_mul]
  have hi : Integrable (fun ξ : Space n => radiusMultiplier α ‖ξ‖ r) := by
    simpa only [RCLike.re_to_complex,Complex.ofReal_re] using hc.re
  have hs := hi.comp_smul hrpos.ne'
  convert hs using 1
  all_goals try with_reducible_and_instances rfl
  funext ξ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrpos]
  simpa only [mul_one] using (radiusMultiplier_scale hrpos α ‖ξ‖ 1).symm

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

noncomputable section
open Set _root_.MeasureTheory

namespace OAI.Analysis.Fourier.SquareFunction

/-- Continuity at every positive radius, including radii whose multiplier
has an integrable sphere singularity. Scaling reduces the assertion to a
single fixed integrable weight and dominated convergence. -/
theorem continuousOn_radius_derivative_integral {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) {g : Space n → ℂ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ ξ, ‖g ξ‖ ≤ M) :
    ContinuousOn (fun r => ∫ ξ, (r⁻¹ * radiusMultiplier α ‖ξ‖ r) • g ξ) (Ioi 0) :=
  continuousOn_radius_derivative_integral_of_unit_integrable α
    (integrable_radiusMultiplier_unit hα) hg hM

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open OAI.Analysis.Fourier.Wave

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.Fourier.SquareFunction

/-- The derivative in the defining radius of the actual Bochner--Riesz
Fourier integral. This includes the integrable singularity at the moving
frequency sphere when the exponent is less than one. -/
theorem hasDerivAt_bochnerRiesz_radius {n : ℕ} [NeZero n] {α r : ℝ}
    (hα : 1 / 2 < α) (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    HasDerivAt (fun s => OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz α s f x) (r⁻¹ • OAI.Analysis.Fourier.SquareFunction.radiusDerivative α r f x) r := by
  let g : Space n → ℂ := bochnerRieszFrequencyIntegrand f x
  have hg : Integrable g := integrable_bochnerRieszFrequencyIntegrand f x
  have hgc : Continuous g := continuous_bochnerRieszFrequencyIntegrand f x
  have hb : ∀ ξ, ‖g ξ‖ ≤ ∫ y, ‖f y‖ := by
    intro ξ
    rw [show g ξ = bochnerRieszFrequencyIntegrand f x ξ from rfl,
      norm_bochnerRieszFrequencyIntegrand]
    exact OAI.Analysis.Fourier.Restriction.norm_angularFourier_le_integral_norm f ξ
  have hc : ContinuousOn (OAI.Analysis.Fourier.SquareFunction.radiusPowerIntegralDerivative α g) (Ioi 0) := by
    simpa only [OAI.Analysis.Fourier.SquareFunction.radiusPowerIntegralDerivative, OAI.Analysis.Fourier.SquareFunction.radiusPowerDerivative] using!
      OAI.Analysis.Fourier.SquareFunction.continuousOn_radius_derivative_integral hα hgc hb
  have hd := OAI.Analysis.Fourier.SquareFunction.hasDerivAt_radiusPowerIntegral_of_continuousDerivative
    (show 0 < α by linarith) hr hg hc
  rw [radiusDerivative_eq_radiusPowerIntegralDerivative]
  convert hd.const_smul ((((2 * Real.pi)^n)⁻¹ : ℝ)) using 1
  all_goals try with_reducible_and_instances rfl
  funext s
  exact bochnerRiesz_eq_radiusPowerIntegral α s f x

end OAI.Analysis.Fourier.SquareFunction
end
end
end

section
section
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace OAI.Analysis.Fourier.LocalSmoothing.Comparator

open OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications

theorem stein_square_oai :
    ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 ≤ p →
      max (1 / 2) ((n : ℝ) * (1 / 2 - 1 / p)) < α →
      ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (Stein.literalSteinSquareFunction α f) (ENNReal.ofReal p) volume ∧
        eLpNorm (Stein.literalSteinSquareFunction α f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing :=
    fun n hn p ε hp h =>
      OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing n hn p ε hp h
  intro n hn p α hp hα
  have : NeZero n := ⟨by omega⟩
  have hα' : 1 / 2 < α := (le_max_left _ _).trans_lt hα
  obtain ⟨C, hC, h⟩ :=
    OAI.Analysis.Fourier.SquareFunction.localSmoothing_steinSquareConjecture hls n hn p α hp hα
  have e : ∀ f : SchwartzMap (Space n) ℂ, Stein.literalSteinSquareFunction α f =
      OAI.Analysis.Fourier.SquareFunction.steinSquareFunction α f := by
    intro f
    funext x
    unfold Stein.literalSteinSquareFunction OAI.Analysis.Fourier.SquareFunction.steinSquareFunction
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    have hd := (OAI.Analysis.Fourier.SquareFunction.hasDerivAt_bochnerRiesz_radius hα' hr f x).deriv
    change ‖r • deriv (fun s => OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz α s f x) r‖ₑ ^ 2 /
      ENNReal.ofReal r = _
    rw [hd, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
  refine ⟨C, hC, fun f => ?_⟩
  rw [e f]
  exact h f

end OAI.Analysis.Fourier.LocalSmoothing.Comparator
end
end

theorem solution : type_of% @OAI.Analysis.Fourier.LocalSmoothing.Comparator.stein_square_oai := @OAI.Analysis.Fourier.LocalSmoothing.Comparator.stein_square_oai
