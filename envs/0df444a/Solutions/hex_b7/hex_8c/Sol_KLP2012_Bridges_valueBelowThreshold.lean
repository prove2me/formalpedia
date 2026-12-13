-- Prove2me | solution 1 for KLP2012.Bridges.valueBelowThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:16:36.522516+00:00
-- url     : https://prove2.me/submissions/77098ff8-02cf-4850-9767-a9a5e0d340e4

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section

theorem solution (W V : ℝ → ℝ) (q δ φ b x : ℝ) (hV : ∀ y<0,V y=0)
    (hx : x≤b) : refractionValue V W q δ φ b x=W x/hFunction V W q δ φ b := by
  have e₁ : (∫ y in (0:ℝ)..(x-b),V y)=0 := by
    rw [intervalIntegral.integral_of_ge (sub_nonpos.mpr hx),neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ)),
      ae_restrict_of_ae (s := Ioc (x-b) 0) ((volume : Measure ℝ).ae_ne (0:ℝ))] with y hy hy'
    exact hV y (lt_of_le_of_ne hy.2 hy')
  have e₂ : (∫ y in b..x,V (x-y)*deriv W y)=0 := by
    rw [intervalIntegral.integral_of_ge hx,neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with y hy
    rw [hV _ (sub_neg.mpr hy.1),zero_mul]
    rfl
  simp only [refractionValue,e₁,e₂,mul_zero,add_zero,zero_add]
