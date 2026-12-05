-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.killed_density_exponential_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:45.128603+00:00
-- url     : https://prove2.me/submissions/ee68a55c-7c94-44d4-828b-39d05b702fc1

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (W : ℝ → ℝ) (θ r b : ℝ) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hWm : Monotone W) (hWn : 0 ≤ W)
    (hDn : ∀ y ∈ Icc (0 : ℝ) b, 0 ≤ killedIntervalDensity W b r y)
    (U : Measure ℝ) (hU : U = (volume.restrict (Icc (0 : ℝ) b)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W b r y))) :
    Integrable (fun y => Real.exp (θ*y)) U ∧
      (∫ y, Real.exp (θ*y) ∂U) = ∫ y in (0 : ℝ)..b, Real.exp (θ*y) * killedIntervalDensity W b r y := by
  let D := killedIntervalDensity W b r
  let ν := volume.restrict (Icc (0 : ℝ) b)
  let f := fun y : ℝ => Real.exp (θ*y)
  have hDm : Measurable D := by
    unfold D killedIntervalDensity
    exact ((measurable_const.mul (hWm.measurable.comp (measurable_const.sub measurable_id))).div
      measurable_const).sub (hWm.measurable.comp (measurable_const.sub measurable_id))
  have hf : Measurable f := Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hfin : (ν univ) < ⊤ := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  letI : IsFiniteMeasure ν := ⟨hfin⟩
  have hn : ∀ᵐ y ∂ν, 0 ≤ D y := (ae_restrict_mem measurableSet_Icc).mono hDn
  have ht : ∀ᵐ y ∂ν, (ENNReal.ofReal (D y)).toReal = D y := hn.mono fun _ h => ENNReal.toReal_ofReal h
  let B := W r * W b / W b * Real.exp (|θ| * b)
  have hI : Integrable (fun y => D y * f y) ν := by
    apply Integrable.of_bound (hDm.mul hf).aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hDb : D y ≤ W r * W b / W b := by
      unfold D killedIntervalDensity
      exact (sub_le_self _ (hWn _)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hWm (sub_le_self _ hy.1)) (hWn _)) (hWn _))
    have hy' : θ * y ≤ |θ| * b :=
      (mul_le_mul_of_nonneg_right (le_abs_self θ) hy.1).trans
        (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg θ))
    change ‖D y * f y‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hDn y hy) (Real.exp_nonneg _))]
    exact mul_le_mul hDb (Real.exp_le_exp.mpr hy') (Real.exp_nonneg _) (div_nonneg (mul_nonneg (hWn _) (hWn _)) (hWn _))
  have hIo : Integrable (fun y => (ENNReal.ofReal (D y)).toReal • f y) ν :=
    hI.congr (ht.mono fun y h => by
      change D y * f y = (ENNReal.ofReal (D y)).toReal • f y
      rw [h, smul_eq_mul])
  change Integrable f U ∧ _ 
  rw [hU]
  refine ⟨(integrable_withDensity_iff_integrable_smul' hDm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr hIo, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hDm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  have hEq := integral_congr_ae (ht.mono fun y h =>
    show (ENNReal.ofReal (D y)).toReal • f y = f y * D y by rw [h, smul_eq_mul, mul_comm])
  change (∫ y, (ENNReal.ofReal (D y)).toReal • f y ∂ν) = _
  rw [hEq, intervalIntegral.integral_of_le (hr.trans hrb)]
  exact integral_Icc_eq_integral_Ioc
