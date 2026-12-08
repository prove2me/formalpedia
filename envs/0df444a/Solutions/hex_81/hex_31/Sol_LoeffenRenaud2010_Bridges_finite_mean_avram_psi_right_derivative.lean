-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_mean_avram_psi_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:51:13.983892+00:00
-- url     : https://prove2.me/submissions/b5be2207-3845-4b4a-a58a-dfef8d732168

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set AvramDividend.Classical
open scoped Topology ENNReal NNReal
set_option autoImplicit false

private theorem compensatedNegativeLaplaceRightDerivative (ν : Measure ℝ)
    (hs : IntegrableOn (fun y : ℝ => y^2) (Ioo (-1 : ℝ) 0) ν)
    (hl : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) ν) :
    HasDerivWithinAt (fun θ : ℝ => ∫ y in Iio (0 : ℝ),
      Real.exp (θ*y) - 1 - θ*y * (Ioo (-1 : ℝ) 1).indicator 1 y ∂ν)
      (∫ y in Iic (-1 : ℝ), y ∂ν) (Ici 0) 0 := by
  let μ := ν.restrict (Iio (0 : ℝ))
  let C : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator 1
  let F : ℝ → ℝ → ℝ := fun θ y => Real.exp (θ*y) - 1 - θ*y * C y
  let R : ℝ → ℝ → ℝ := fun θ y => F θ y / θ
  let D : ℝ → ℝ := (Iic (-1 : ℝ)).indicator (fun y => y)
  let B : ℝ → ℝ := fun y => (Ioo (-1 : ℝ) 0).indicator (fun r => r^2) y +
    (Iic (-1 : ℝ)).indicator (fun r => -r) y
  have hC : Measurable C := measurable_const.indicator measurableSet_Ioo
  have hRm θ : Measurable (R θ) := by
    exact (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub
      measurable_const).sub ((measurable_const.mul measurable_id).mul hC)).div_const θ
  have hBi : Integrable B μ :=
    ((hs.integrable_indicator measurableSet_Ioo).add
      (hl.neg.integrable_indicator measurableSet_Iic)).mono_measure Measure.restrict_le_self
  have hlimD : (∫ y, D y ∂μ) = ∫ y in Iic (-1 : ℝ), y ∂ν := by
    change (∫ y in Iio (0 : ℝ), (Iic (-1 : ℝ)).indicator (fun y => y) y ∂ν) = _
    rw [setIntegral_indicator measurableSet_Iic, inter_eq_right.mpr]
    intro y hy
    exact lt_of_le_of_lt (show y ≤ (-1 : ℝ) from hy) (by norm_num)
  rw [← hlimD, hasDerivWithinAt_iff_tendsto_slope]
  have hFilter : 𝓝[Ici (0 : ℝ) \ {0}] 0 = 𝓝[>] (0 : ℝ) := by
    congr 1
    ext x
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hFilter]
  have hθF : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  have hθ1 : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), θ ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  have hLimit : Tendsto (fun θ => ∫ y, R θ y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, D y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun θ => (hRm θ).aestronglyMeasurable
    · filter_upwards [hθF, hθ1] with θ hθ hθ'
      filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iio (a := (0 : ℝ)))] with y hy
      change y < 0 at hy
      by_cases h : y ≤ -1
      · have hnot : y ∉ Ioo (-1 : ℝ) 1 := fun k => (not_lt_of_ge h) k.1
        have hnot' : y ∉ Ioo (-1 : ℝ) 0 := fun k => (not_lt_of_ge h) k.1
        rw [show B y = -y by simp [B,hnot',h], show R θ y = (Real.exp (θ*y)-1)/θ by simp [R,F,C,hnot]]
        have hex : Real.exp (θ*y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ.le hy.le)
        rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hex) hθ.le),
          ← neg_div, div_le_iff₀ hθ]
        linarith [Real.add_one_le_exp (θ*y)]
      · have hy' : -1 < y := lt_of_not_ge h
        have hm : y ∈ Ioo (-1 : ℝ) 1 := ⟨hy', hy.trans (by norm_num)⟩
        have hm' : y ∈ Ioo (-1 : ℝ) 0 := ⟨hy', hy⟩
        rw [show B y = y^2 by simp [B,hm',h], show R θ y = (Real.exp (θ*y)-1-θ*y)/θ by simp [R,F,C,hm]]
        have hθy : ‖θ*y‖ ≤ 1 := by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hθ.le,
            abs_of_nonpos hy.le]
          exact (mul_le_of_le_one_left (by linarith) hθ').trans (by linarith)
        rw [norm_div, Real.norm_eq_abs θ, abs_of_pos hθ, div_le_iff₀ hθ]
        calc
          _ ≤ ‖θ*y‖ ^ 2 := Real.norm_exp_sub_one_sub_id_le hθy
          _ = θ^2*y^2 := by rw [Real.norm_eq_abs, sq_abs]; ring
          _ ≤ y^2*θ := by nlinarith [mul_nonneg (sq_nonneg y) (mul_nonneg hθ.le (sub_nonneg.mpr hθ'))]
    · exact hBi
    · filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iio (a := (0 : ℝ)))] with y hy
      change y < 0 at hy
      have hd : HasDerivAt (fun θ : ℝ => F θ y) (y - y * C y) 0 := by
        simpa [F,Pi.sub_apply] using ((((hasDerivAt_id (0 : ℝ)).mul_const y).exp).sub_const
          (1 : ℝ)).fun_sub (((hasDerivAt_id (0 : ℝ)).mul_const y).mul_const (C y))
      have hF0 : F 0 y = 0 := by simp [F]
      have hDY : y - y * C y = D y := by
        by_cases h : y ≤ -1
        · have hnot : y ∉ Ioo (-1 : ℝ) 1 := fun k => (not_lt_of_ge h) k.1
          simp [C,D,h,hnot]
        · have hm : y ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_not_ge h, hy.trans (by norm_num)⟩
          simp [C,D,h,hm]
      simpa only [R, hF0, sub_zero, div_eq_mul_inv, smul_eq_mul, zero_add, mul_comm, hDY]
        using hd.tendsto_slope_zero_right
  refine hLimit.congr' ?_
  filter_upwards [hθF] with θ hθ
  have hzero : (∫ y, F 0 y ∂μ) = 0 := by simp [F]
  simp only [slope_def_field, sub_zero]
  dsimp [R]
  rw [integral_div]
  change ((∫ y, F θ y ∂μ) / θ) = ((∫ y, F θ y ∂μ) - (∫ y, F 0 y ∂μ)) / θ
  rw [hzero,sub_zero]


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    HasDerivWithinAt X.ψ (LoeffenRenaud2010.meanRate X) (Ici 0) 0 := by
  have hsmall : IntegrableOn (fun y : ℝ => y^2) (Ioo (-1 : ℝ) 0) X.ν := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable
      (Eventually.of_forall fun y => sq_nonneg y)).mp
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal (min 1 (y^2)) ∂X.ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 0))]
          with y hy
        rw [min_eq_right ((sq_lt_one_iff_abs_lt_one y).mpr (abs_lt.mpr ⟨hy.1, by linarith [hy.2]⟩)).le]
        exact le_rfl
      _ ≤ ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂X.ν :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ < ⊤ := X.ν_integrable
  have hlargeNeg : IntegrableOn (fun y : ℝ => -y) (Iic (-1 : ℝ)) X.ν := by
    apply (lintegral_ofReal_ne_top_iff_integrable measurable_id.neg.aestronglyMeasurable ?_).mp
    · exact hmean.ne
    · filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Iic (a := (-1 : ℝ)))] with y hy
      exact neg_nonneg.mpr (le_trans hy (by norm_num))
  have hlarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) X.ν := by
    have hn := hlargeNeg.neg
    change IntegrableOn (fun y : ℝ => -(-y)) (Iic (-1 : ℝ)) X.ν at hn
    simpa only [neg_neg] using hn
  have hJump := compensatedNegativeLaplaceRightDerivative X.ν hsmall hlarge
  have hLin : HasDerivAt (fun θ : ℝ => X.c*θ) X.c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul X.c
  have hGauss : HasDerivAt (fun θ : ℝ => X.σ^2*θ^2/2) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (X.σ^2)).div_const (2 : ℝ))
  have h := (hLin.hasDerivWithinAt.fun_add hGauss.hasDerivWithinAt).fun_add hJump
  unfold SpectrallyNegativeLevy.ψ LoeffenRenaud2010.meanRate
  change HasDerivWithinAt (fun θ : ℝ => X.c*θ + X.σ^2*θ^2/2 +
    ∫ y in Iio (0 : ℝ), Real.exp (θ*y) - 1 - θ*y * (Ioo (-1 : ℝ) 1).indicator 1 y ∂X.ν)
    (X.c + (∫ y in Iic (-1 : ℝ), y ∂X.ν)) (Ici 0) 0
  simpa only [add_zero] using h


