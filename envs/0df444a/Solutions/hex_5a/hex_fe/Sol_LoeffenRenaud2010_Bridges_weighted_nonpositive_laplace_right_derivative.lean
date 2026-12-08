-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.weighted_nonpositive_laplace_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:48:55.024782+00:00
-- url     : https://prove2.me/submissions/af013f4f-c7f0-43e6-b570-8f72e1f2c9e2

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Y w : Ω → ℝ)
    (hY : Measurable Y) (hw : Measurable w)
    (hYnonpos : ∀ᵐ a ∂P, Y a ≤ 0)
    (hwunit : ∀ᵐ a ∂P, w a ∈ Icc 0 1)
    (hwY : Integrable (fun a => w a * Y a) P) :
    HasDerivWithinAt (fun θ : ℝ => ∫ a, w a * Real.exp (θ * Y a) ∂P)
      (∫ a, w a * Y a ∂P) (Ici 0) 0 := by
  let L : ℝ → Ω → ℝ := fun θ a => w a * Real.exp (θ * Y a)
  have hLm (θ : ℝ) : Measurable (L θ) := hw.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul hY))
  have hLi (θ : ℝ) (hθ : 0 ≤ θ) : Integrable (L θ) P := by
    refine (integrable_const (1 : ℝ)).mono' (hLm θ).aestronglyMeasurable ?_
    filter_upwards [hYnonpos, hwunit] with a hy ha
    have hex : Real.exp (θ * Y a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.1 (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right ha.1 hex |>.trans ha.2
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hFilter : 𝓝[Ici (0 : ℝ) \ {0}] 0 = 𝓝[>] (0 : ℝ) := by
    congr 1
    ext x
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hFilter]
  let R : ℝ → Ω → ℝ := fun θ a => (L θ a - L 0 a) / θ
  have hθF : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  have hLimit : Tendsto (fun θ => ∫ a, R θ a ∂P) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ a, w a * Y a ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun a => ‖w a * Y a‖)
    · exact Eventually.of_forall fun θ => ((hLm θ).sub (hLm 0) |>.div_const θ).aestronglyMeasurable
    · filter_upwards [hθF] with θ hθ
      filter_upwards [hYnonpos, hwunit] with a hy ha
      have hex : Real.exp (θ * Y a) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ.le hy)
      have hlow : θ * Y a + 1 ≤ Real.exp (θ * Y a) := Real.add_one_le_exp _
      have hRn : R θ a ≤ 0 := by
        dsimp [R,L]
        simp only [zero_mul, Real.exp_zero, mul_one]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (mul_le_of_le_one_right ha.1 hex)) hθ.le
      have hbound : w a * Y a ≤ R θ a := by
        dsimp [R,L]
        simp only [zero_mul, Real.exp_zero, mul_one]
        apply (le_div_iff₀ hθ).2
        nlinarith [mul_le_mul_of_nonneg_left hlow ha.1]
      simpa only [Real.norm_eq_abs, abs_of_nonpos hRn,
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.1 hy)] using neg_le_neg hbound
    · exact hwY.norm
    · refine Eventually.of_forall fun a => ?_
      have hd : HasDerivAt (fun θ : ℝ => L θ a) (w a * Y a) 0 := by
        simpa [L] using (((hasDerivAt_id (0 : ℝ)).mul_const (Y a)).exp).const_mul (w a)
      simpa only [R, div_eq_mul_inv, smul_eq_mul, zero_add, mul_comm] using hd.tendsto_slope_zero_right
  refine hLimit.congr' ?_
  filter_upwards [hθF] with θ hθ
  simp only [slope_def_field, sub_zero]
  dsimp [R]
  rw [integral_div, integral_sub (hLi θ hθ.le) (hLi 0 le_rfl)]
