-- Prove2me | solution 1 for Noba2021.Bridges.cosineTonelliImpliesLargeMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:53:45.722025+00:00
-- url     : https://prove2.me/submissions/51af696c-b9b4-470a-b204-af1a4a2b1bf3

import Theorems.hex_6e.hex_18.Thm_Noba2021_Bridges_truncatedCosineMomentLower
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [SFinite μ]
    (h : (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) < ⊤) :
    (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂μ) < ⊤ := by
  let c : ℝ := (1-Real.cos (1/2))/2
  have hc : 0 < c := by
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by norm_num)
      (show (1/2:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      (show (0:ℝ) < 1/2 by norm_num)
    simp only [Real.cos_zero] at hh
    dsimp [c]
    linarith
  let f (t z : ℝ) := ENNReal.ofReal ((1-Real.cos (t*z))/t^2)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  let S := {z : ℝ | 1 ≤ |z|}
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_abs
  have hl : ENNReal.ofReal c * (∫⁻ z in S, ENNReal.ofReal |z| ∂μ) ≤
      ∫⁻ z in S, ∫⁻ t in Ioc (0:ℝ) 1, f t z ∂volume ∂μ := by
    rw [← lintegral_const_mul _ (show Measurable (fun z : ℝ => ENNReal.ofReal |z|) from ENNReal.measurable_ofReal.comp measurable_abs)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hSm] with z hz
    rw [← ENNReal.ofReal_mul hc.le]
    exact Noba2021.Bridges.truncatedCosineMomentLower z hz
  have hu : (∫⁻ z in S, ∫⁻ t in Ioc (0:ℝ) 1, f t z ∂volume ∂μ) ≤
      ∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ := by
    have hh : (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ) =
        ∫⁻ z, ∫⁻ t in Ioc (0:ℝ) 1, f t z ∂volume ∂μ :=
      lintegral_lintegral_swap (μ:= volume.restrict (Ioc 0 1)) (ν:=μ) hf.aemeasurable
    rw [hh]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  exact ENNReal.lt_top_of_mul_ne_top_right ((hl.trans hu).trans_lt h).ne
    (ENNReal.ofReal_pos.mpr hc).ne'
