-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_16_tilt_param
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:34.059227+00:00
-- url     : https://prove2.me/submissions/5c2bcc02-6568-40f2-a1ad-3fb2796f0cdf

import Mathlib
import Definitions.hex_aa.hex_36.Def_STOC2027BoolCSP_Approximation_Gaussian
import Definitions.hex_70.hex_4c.Def_STOC2027BoolCSP_Approximation_WSC_Tilt

open MeasureTheory ProbabilityTheory STOC2027BoolCSP.Approximation

private theorem normalCDF_eq_cdf' (x : ℝ) :
    WeakSimplex.normalCDF x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, measureReal_def, ← WeakSimplex.normalCDF_eq_measure_Iic,
    ENNReal.toReal_ofReal (WeakSimplex.normalCDF_pos x).le]

private theorem r_eq (z : ℝ) : phi z / cdf (gaussianReal 0 1) z = WeakSimplex.r z := by
  rw [← normalCDF_eq_cdf']; rfl

private theorem H_eq (z : ℝ) :
    z + phi z / cdf (gaussianReal 0 1) z = WeakSimplex.H z := by
  rw [r_eq]; rfl

/-- Lebesgue integrals against `ϕ` on a half-line are Gaussian integrals of the truncation. -/
private theorem setIntegral_mul_phi (g : ℝ → ℝ) (b : ℝ) :
    ∫ x in Set.Iic b, g x * phi x = ∫ x, (Set.Iic b).indicator g x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Iic]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Iic b
  · simp [hx, phi, mul_comm]
  · simp [hx]

private theorem centering_eq (a b : ℝ) :
    centering a b = ∫ x, x * WeakSimplex.tiltedHalfLine a b x ∂gaussianReal 0 1 := by
  unfold centering
  rw [setIntegral_mul_phi (fun x => x * Real.exp (a * x)) b]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Iic b <;> simp [WeakSimplex.tiltedHalfLine, hx]

private theorem integrable_mul_tilted {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Integrable (fun x => x * WeakSimplex.tiltedHalfLine a b x) (gaussianReal 0 1) := by
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  refine Integrable.mono' (hid.norm.const_mul (Real.exp (a * b)))
    (measurable_id.mul (WeakSimplex.measurable_tiltedHalfLine a b)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (WeakSimplex.tiltedHalfLine_nonneg a b x), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
  by_cases hx : x ∈ Set.Iic b
  · rw [WeakSimplex.tiltedHalfLine, Set.indicator_of_mem hx]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha)
  · simp [WeakSimplex.tiltedHalfLine, hx, Real.exp_nonneg]

private theorem centering_strictMono {a₁ a₂ : ℝ} (h1 : 0 ≤ a₁) (h12 : a₁ < a₂) (b : ℝ) :
    centering a₁ b < centering a₂ b := by
  rw [centering_eq, centering_eq, ← sub_pos,
    ← integral_sub (integrable_mul_tilted (h1.trans h12.le) b) (integrable_mul_tilted h1 b)]
  set g : ℝ → ℝ := fun x => x * WeakSimplex.tiltedHalfLine a₂ b x -
    x * WeakSimplex.tiltedHalfLine a₁ b x with hg
  have hnn : ∀ x, 0 ≤ g x := by
    intro x
    simp only [hg, WeakSimplex.tiltedHalfLine]
    by_cases hx : x ∈ Set.Iic b
    · simp only [Set.indicator_of_mem hx]
      rcases le_or_gt 0 x with h0 | h0
      · have : Real.exp (a₁ * x) ≤ Real.exp (a₂ * x) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h12.le h0)
        nlinarith
      · have : Real.exp (a₂ * x) ≤ Real.exp (a₁ * x) :=
          Real.exp_le_exp.mpr (by nlinarith)
        nlinarith
    · simp [Set.indicator_of_notMem hx]
  have hpos : ∀ x, x < min b 0 → 0 < g x := by
    intro x hx
    have hxb : x ∈ Set.Iic b := le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
    have hx0 : x < 0 := lt_of_lt_of_le hx (min_le_right _ _)
    simp only [hg, WeakSimplex.tiltedHalfLine, Set.indicator_of_mem hxb]
    have : Real.exp (a₂ * x) < Real.exp (a₁ * x) := Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  have hint : Integrable g (gaussianReal 0 1) :=
    (integrable_mul_tilted (h1.trans h12.le) b).sub (integrable_mul_tilted h1 b)
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  haveI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hsub : Set.Iio (min b 0) ⊆ Function.support g := fun x hx => (hpos x hx).ne'
  exact (isOpen_Iio.measure_pos _ Set.nonempty_Iio).trans_le (measure_mono hsub)

private theorem centering_zero (z : ℝ) : centering (WeakSimplex.r z) (WeakSimplex.H z) = 0 := by
  rw [centering_eq]
  exact WeakSimplex.integral_mul_centeredTiltedHalfLine z

private theorem tilt_H (z : ℝ) : tilt (WeakSimplex.H z) = WeakSimplex.r z := by
  have hex : ∃ a : ℝ, 0 < a ∧ centering a (WeakSimplex.H z) = 0 :=
    ⟨WeakSimplex.r z, WeakSimplex.r_pos z, centering_zero z⟩
  obtain ⟨hpos, hc⟩ := Classical.epsilon_spec hex
  change 0 < tilt (WeakSimplex.H z) at hpos
  change centering (tilt (WeakSimplex.H z)) (WeakSimplex.H z) = 0 at hc
  have h0 := centering_zero z
  rcases lt_trichotomy (tilt (WeakSimplex.H z)) (WeakSimplex.r z) with h | h | h
  · have := centering_strictMono hpos.le h (WeakSimplex.H z); linarith
  · exact h
  · have := centering_strictMono (WeakSimplex.r_pos z).le h (WeakSimplex.H z); linarith

theorem solution (z : ℝ) :
    tilt (z + phi z / cdf (gaussianReal 0 1) z) = phi z / cdf (gaussianReal 0 1) z ∧
    Fpot (z + phi z / cdf (gaussianReal 0 1) z) =
      (phi z / cdf (gaussianReal 0 1) z) ^ 2 / 2 + Real.log (cdf (gaussianReal 0 1) z) := by
  rw [H_eq, r_eq]
  refine ⟨tilt_H z, ?_⟩
  unfold Fpot
  rw [tilt_H z, setIntegral_mul_phi (fun x => Real.exp (WeakSimplex.r z * x))]
  have : (Set.Iic (WeakSimplex.H z)).indicator (fun x => Real.exp (WeakSimplex.r z * x)) =
      WeakSimplex.centeredTiltedHalfLine z := rfl
  rw [this, WeakSimplex.integral_centeredTiltedHalfLine,
    Real.log_mul (Real.exp_pos _).ne' (WeakSimplex.normalCDF_pos z).ne', Real.log_exp,
    normalCDF_eq_cdf']
