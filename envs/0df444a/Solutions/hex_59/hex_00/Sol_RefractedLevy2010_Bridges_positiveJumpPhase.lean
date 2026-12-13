-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveJumpPhase
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:20:21.764646+00:00
-- url     : https://prove2.me/submissions/2fe3f000-aa30-468e-b403-c88fcf9b9122

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem solution (ν : Measure ℝ) (a : ℝ) (ha : 0 < a)
    (hinf : (∫⁻ y, ENNReal.ofReal |y| ∂ν) = ⊤)
    (hInt : ∀ t > 0, Integrable (fun y : ℝ => a*|y| - t*Real.sin (a*|y|/t)) ν) :
    Tendsto (fun t : ℝ => ∫ y, a*|y| - t*Real.sin (a*|y|/t) ∂ν)
      (𝓝[>] 0) atTop := by
  let f (t y : ℝ) := a*|y| - t*Real.sin (a*|y|/t)
  have hmeas (t : ℝ) : Measurable (f t) :=
    (measurable_const.mul measurable_id.abs).sub
      (measurable_const.mul (((measurable_const.mul measurable_id.abs).div_const t).sin))
  have hnon (t : ℝ) (ht : 0 < t) (y : ℝ) : 0 ≤ f t y := by
    dsimp [f]
    have hq : 0 ≤ a*|y|/t := by positivity
    have H := mul_le_mul_of_nonneg_left (Real.sin_le hq) ht.le
    rw [mul_div_cancel₀ _ ht.ne'] at H
    exact sub_nonneg.mpr H
  have htop : (∫⁻ y, ENNReal.ofReal (a*|y|) ∂ν) = ⊤ := by
    simp_rw [ENNReal.ofReal_mul ha.le]
    rw [lintegral_const_mul _ (show Measurable (fun y : ℝ => ENNReal.ofReal |y|) from measurable_id.abs.ennreal_ofReal),hinf]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'
  have hp (y : ℝ) : Tendsto (fun t : ℝ => ENNReal.ofReal (f t y)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (a*|y|))) := by
    have hsin : Tendsto (fun t : ℝ => t*Real.sin (a*|y|/t)) (𝓝[>] 0) (𝓝 0) := by
      have H : Tendsto (fun t : ℝ => |t|) (𝓝[>] 0) (𝓝 0) := by
        simpa only [abs_zero,id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto
          (fun t : ℝ => t) (𝓝 0) (𝓝 0))).abs
      apply squeeze_zero_norm' _ H
      exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by simpa only [sub_zero] using hsin.const_sub (a*|y|))
  have HL := lintegral_liminf_le (u := 𝓝[>] (0 : ℝ))
    (μ := ν) (f := fun t y => ENNReal.ofReal (f t y)) (fun t => (hmeas t).ennreal_ofReal)
  simp_rw [fun y => (hp y).liminf_eq, htop] at HL
  refine tendsto_atTop.mpr fun R => ?_
  have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ENNReal.ofReal R <
      ∫⁻ y, ENNReal.ofReal (f t y) ∂ν :=
    eventually_lt_of_lt_liminf (ENNReal.ofReal_lt_top.trans_le HL)
  filter_upwards [H,self_mem_nhdsWithin] with t ht ht0
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt t ht0) (Eventually.of_forall (hnon t ht0))] at ht
  by_contra hn
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge hn)))) ht
