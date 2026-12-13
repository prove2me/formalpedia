-- Prove2me | solution 1 for KLP2012.Bridges.pureJumpSubquadraticExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:44:07.623672+00:00
-- url     : https://prove2.me/submissions/8f7a35da-182f-4985-b52e-0f5fcd19f32c

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hσ : X.σ=0) (q : ℝ) :
    Tendsto (fun θ : ℝ=>(X.ψ θ-q)/θ^2) atTop (𝓝 0) := by
  let ν := X.ν.restrict (Iio 0)
  let A (y : ℝ) := (Ioo (-1:ℝ) 1).indicator (fun _=> (1:ℝ)) y
  let B (θ y : ℝ) := Real.exp (θ*y)-1-θ*y*A y
  let F (θ y : ℝ) := B θ y/θ^2
  let G (y : ℝ) := min 1 (y^2)
  have hGm : Measurable G := measurable_const.min (measurable_id.pow_const 2)
  have hG : Integrable G ν := by
    have hi : Integrable G X.ν := by
      refine ⟨hGm.aestronglyMeasurable,?_⟩
      change (∫⁻ y,‖G y‖ₑ ∂X.ν)<∞
      have hGn (y : ℝ) : 0≤G y := le_min zero_le_one (sq_nonneg _)
      simpa only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hGn _),G] using X.ν_integrable
    exact hi.restrict
  have hθ : ∀ᶠ θ : ℝ in atTop,1≤θ := eventually_ge_atTop 1
  have hInv : Tendsto (fun θ : ℝ=>θ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hInv₂ : Tendsto (fun θ : ℝ=>(θ^2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,zero_pow (by decide : (2:ℕ)≠0)] using hInv.pow 2
  have hB (θ : ℝ) (ht : 1≤θ) (y : ℝ) (hy : y<0) : |F θ y|≤G y := by
    have ht0 : 0<θ := zero_lt_one.trans_le ht
    have hty : θ*y≤0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hy.le
    have hden : 0<θ^2 := sq_pos_of_pos ht0
    rw [show |F θ y|=|B θ y|/θ^2 by simp [F,abs_div,abs_of_pos hden],div_le_iff₀ hden]
    by_cases hs : -1<y
    · have hA : A y=1 := indicator_of_mem (show y∈Ioo (-1:ℝ) 1 from ⟨hs,hy.trans zero_lt_one⟩) _
      have hg' : G y=y^2 := by dsimp [G]; exact min_eq_right (by nlinarith)
      rw [show B θ y=Real.exp (θ*y)-1-θ*y by simp [B,hA],hg']
      have hBound : |Real.exp (θ*y)-1-θ*y|≤(θ*y)^2 := by
        by_cases H : |θ*y|≤1
        · exact Real.abs_exp_sub_one_sub_id_le H
        · have hxx : θ*y≤ -1 := by rw [abs_of_nonpos hty] at H; linarith
          have Har : 0≤Real.exp (θ*y)-1-θ*y := by linarith [Real.add_one_le_exp (θ*y)]
          rw [abs_of_nonneg Har]
          have hEx := Real.exp_le_one_iff.mpr hty
          nlinarith [mul_nonneg (show 0≤ -θ*y by linarith) (show 0≤ -θ*y-1 by nlinarith)]
      rwa [mul_pow,mul_comm (θ^2)] at hBound
    · have hA : A y=0 := indicator_of_notMem (fun h : y∈Ioo (-1:ℝ) 1=>hs h.1) _
      have hg' : G y=1 := by dsimp [G]; exact min_eq_left (by nlinarith [le_of_not_gt hs])
      rw [show B θ y=Real.exp (θ*y)-1 by simp [B,hA],hg',one_mul]
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hty))]
      nlinarith [Real.exp_pos (θ*y)]
  have hAz : Measurable A := measurable_const.indicator measurableSet_Ioo
  have hFm (θ : ℝ) : Measurable (F θ) := by
    dsimp only [F,B]
    exact (((measurable_id.const_mul θ).exp.sub_const 1).sub
      ((measurable_id.const_mul θ).mul hAz)).div_const _
  have hLim (y : ℝ) (hy : y<0) : Tendsto (fun θ=>F θ y) atTop (𝓝 0) := by
    have he : Tendsto (fun θ=>Real.exp (θ*y)) atTop (𝓝 0) := by
      simpa only [mul_comm y,Function.comp_def,id_eq] using Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg hy).2 tendsto_id)
    have hp := (he.sub_const 1).mul hInv₂
    have hL := (hInv.const_mul (y*A y))
    refine ((hp.sub hL).congr' ?_).trans_eq ?_
    · filter_upwards [hθ] with θ ht
      have ht0 : θ≠0 := (zero_lt_one.trans_le ht).ne'
      dsimp only [F,B]
      field_simp [ht0]
    · ring
  have H : Tendsto (fun θ=>∫ y,F θ y ∂ν) atTop (𝓝 0) := by
    have H := tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall fun θ=>(hFm θ).aestronglyMeasurable)
      (hθ.mono fun θ ht=>by
        filter_upwards [ae_restrict_mem measurableSet_Iio (μ := X.ν)] with y hy
        rw [Real.norm_eq_abs]
        exact hB θ ht y hy)
      hG (by
        filter_upwards [ae_restrict_mem measurableSet_Iio (μ := X.ν)] with y hy
        exact hLim y hy)
    simpa only [integral_zero] using H
  have Hlin := (hInv.const_mul X.c).sub (hInv₂.const_mul q)
  have HT := Hlin.add H
  simp only [mul_zero,sub_zero,add_zero] at HT
  refine HT.congr' ?_
  filter_upwards [hθ] with θ ht
  have ht0 : θ≠0 := (zero_lt_one.trans_le ht).ne'
  change X.c*θ⁻¹-q*(θ^2)⁻¹+(∫ y,F θ y ∂ν)=_
  simp only [F,integral_div,SpectrallyNegativeLevy.ψ,laplaceExponent,hσ,zero_pow (by decide : (2:ℕ)≠0),
    zero_mul,zero_div,add_zero]
  change X.c*θ⁻¹-q*(θ^2)⁻¹+(∫ y,B θ y ∂ν)/θ^2=(X.c*θ+(∫ y,B θ y ∂ν)-q)/θ^2
  field_simp [ht0]
  ring
